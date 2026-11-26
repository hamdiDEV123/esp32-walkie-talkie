#include <Arduino.h>
#include <WiFi.h>
#include <esp_wifi.h>
#include <esp_now.h>
#include <esp_mac.h>
#include <ESP_I2S.h>
#include <Wire.h>
#include <Adafruit_GFX.h>
#include <Adafruit_SSD1306.h>
#include <freertos/FreeRTOS.h>
#include <freertos/queue.h>
#include <math.h>
#include <string.h>

// ESP32 Dev Module; Espressif Arduino core 3.3.12; MAC fix revision 2.
// Install this same version on both boards for wireless audio.
// Speaker starts MUTED. GPIO13 = hold to transmit. GPIO23 = mute toggle.
// Chart always measures the LOCAL microphone; no button is required.
// GPIO16/17, RGB, vibration and battery ADC are not configured.
// Touch response and TX callback success do not prove acoustic mic operation.

constexpr int OLED_SDA = 26;
constexpr int OLED_SCL = 25;
constexpr int AUDIO_BCLK = 18;
constexpr int AUDIO_WS = 19;
constexpr int MIC_DATA = 21;
constexpr int AMP_DATA = 5;
constexpr uint8_t PTT_PIN = 13;
constexpr uint8_t MUTE_PIN = 23;
constexpr uint8_t RADIO_CHANNEL = 1;
constexpr uint32_t SAMPLE_RATE = 16000;
constexpr int FRAMES = 100;
constexpr int GRAPH_POINTS = 120;
constexpr int RX_QUEUE_LENGTH = 16;
constexpr uint32_t PACKET_MAGIC = 0x484D4431;
constexpr uint8_t PACKET_VERSION = 1;

// A conservative initial digital output level, not a speaker power rating.
constexpr float PLAYBACK_GAIN = 0.10f;
constexpr int32_t PLAYBACK_LIMIT = 1200;

struct __attribute__((packed)) AudioPacket {
  uint32_t magic;
  uint8_t version;
  uint8_t count;
  uint16_t reserved;
  uint32_t sequence;
  int16_t pcm[FRAMES];
};
static_assert(sizeof(AudioPacket) <= 250, "ESP-NOW packet too large");

struct Button {
  uint8_t pin;
  int raw = HIGH;
  int stable = HIGH;
  uint32_t changedAt = 0;

  explicit Button(uint8_t gpio) : pin(gpio) {}
  void begin() {
    pinMode(pin, INPUT_PULLUP);
    raw = stable = digitalRead(pin);
    changedAt = millis();
  }
  bool update(uint32_t now) {
    int value = digitalRead(pin);
    if (value != raw) {
      raw = value;
      changedAt = now;
    }
    if (raw != stable && now - changedAt >= 30) {
      stable = raw;
      return true;
    }
    return false;
  }
  bool pressed() const { return stable == LOW; }
};

Adafruit_SSD1306 display(128, 32, &Wire, -1);
I2SClass audio;
Button pttButton(PTT_PIN);
Button muteButton(MUTE_PIN);
QueueHandle_t receiveQueue = nullptr;

uint8_t broadcastMac[6] = {255, 255, 255, 255, 255, 255};
String myMac;
bool displayReady = false;
bool audioReady = false;
bool networkReady = false;
bool transmitting = false;
bool speakerEnabled = false;
int transmitSlot = 0;

portMUX_TYPE sendMux = portMUX_INITIALIZER_UNLOCKED;
bool sendBusy = false;
uint32_t sentCallbacksOK = 0;
uint32_t sentCallbacksFailed = 0;
uint32_t receivedPackets = 0;
uint32_t receiveDrops = 0;
uint32_t sendImmediateErrors = 0;
uint32_t sendBusyDrops = 0;
uint32_t sequenceNumber = 0;
uint32_t lastDisplay = 0;
uint32_t lastStatus = 0;

int32_t microphoneFrames[FRAMES * 2];
int32_t playbackFrames[FRAMES * 2] = {};
float graphL[GRAPH_POINTS] = {};
float graphR[GRAPH_POINTS] = {};
double sumL = 0, sumR = 0, squaresL = 0, squaresR = 0;
uint32_t measuredFrames = 0;
float levelL = 0, levelR = 0;
bool nonzeroSinceDisplay = false;
bool allZeroData = true;
AudioPacket transmitPacket = {};
AudioPacket receivePacket = {};

constexpr bool usableMac(const uint8_t *address) {
  uint8_t combined = 0;
  for (int i = 0; i < 6; i++) combined |= address[i];
  return combined != 0 && (address[0] & 1) == 0;
}

// Regression checks: never accept an all-zero or multicast station address.
constexpr uint8_t ZERO_MAC[6] = {};
constexpr uint8_t MULTICAST_MAC[6] = {1, 2, 3, 4, 5, 6};
constexpr uint8_t VALID_LOCAL_MAC[6] = {2, 0, 0, 0, 0, 1};
static_assert(!usableMac(ZERO_MAC), "All-zero MAC must be rejected");
static_assert(!usableMac(MULTICAST_MAC), "Multicast MAC must be rejected");
static_assert(usableMac(VALID_LOCAL_MAC), "Locally administered unicast MAC is valid");

bool readDisplayMac(bool driverStarted) {
  uint8_t address[6] = {};
  esp_err_t result = ESP_FAIL;
  bool fromDriver = false;

  if (driverStarted) {
    for (int attempt = 0; attempt < 10; attempt++) {
      memset(address, 0, sizeof(address));
      result = esp_wifi_get_mac(WIFI_IF_STA, address);
      if (result == ESP_OK && usableMac(address)) {
        fromDriver = true;
        break;
      }
      delay(20);
    }
  }

  if (!fromDriver) {
    // Read the configured/base-derived STA address without relying on netif.
    // This only READS the address; no MAC/eFuse programming is performed.
    memset(address, 0, sizeof(address));
    result = esp_read_mac(address, ESP_MAC_WIFI_STA);
    if (result != ESP_OK || !usableMac(address)) {
      myMac = "MAC READ ERROR";
      Serial.printf("MAC read failed: %s (%ld)\n", esp_err_to_name(result), (long)result);
      return false;
    }
  }

  char formatted[18];
  snprintf(formatted, sizeof(formatted), "%02X:%02X:%02X:%02X:%02X:%02X",
           address[0], address[1], address[2], address[3], address[4], address[5]);
  myMac = formatted;
  Serial.printf("MAC: %s | source: %s\n", myMac.c_str(),
                fromDriver ? "active Wi-Fi STA" : "base-derived STA (fallback)");
  return true;
}

void showMessage(const char *message) {
  Serial.println(message);
  if (!displayReady) return;
  display.clearDisplay();
  display.setCursor(0, 0);
  display.println(message);
  display.display();
}

void onReceive(const esp_now_recv_info_t *info, const uint8_t *data, int length) {
  (void)info;
  if (receiveQueue == nullptr || data == nullptr ||
      length != sizeof(AudioPacket)) return;

  AudioPacket packet;
  memcpy(&packet, data, sizeof(packet));
  if (packet.magic != PACKET_MAGIC || packet.version != PACKET_VERSION ||
      packet.count != FRAMES || packet.reserved != 0) return;

  bool queued = xQueueSend(receiveQueue, &packet, 0) == pdTRUE;
  portENTER_CRITICAL(&sendMux);
  if (queued) receivedPackets++;
  else receiveDrops++;
  portEXIT_CRITICAL(&sendMux);
  // No I2S writes, screen updates or blocking work in Wi-Fi callbacks.
}

void onSent(const esp_now_send_info_t *info, esp_now_send_status_t status) {
  (void)info;
  portENTER_CRITICAL(&sendMux);
  if (status == ESP_NOW_SEND_SUCCESS) sentCallbacksOK++;
  else sentCallbacksFailed++;
  sendBusy = false;
  portEXIT_CRITICAL(&sendMux);
}

bool startNetwork() {
  if (!WiFi.mode(WIFI_STA) || !WiFi.STA.begin(false)) {
    Serial.println("NET OFF: Wi-Fi STA failed to start");
    return false;
  }
  WiFi.setSleep(false);
  if (!readDisplayMac(true)) return false;
  esp_err_t result = esp_wifi_set_channel(RADIO_CHANNEL, WIFI_SECOND_CHAN_NONE);
  if (result != ESP_OK) {
    Serial.printf("NET OFF: setting channel failed: %s\n", esp_err_to_name(result));
    return false;
  }
  Serial.printf("Radio channel: %u\n", RADIO_CHANNEL);

  result = esp_now_init();
  if (result != ESP_OK) {
    Serial.printf("NET OFF: ESP-NOW init failed: %s\n", esp_err_to_name(result));
    return false;
  }
  esp_now_peer_info_t peer = {};
  memcpy(peer.peer_addr, broadcastMac, sizeof(broadcastMac));
  peer.channel = RADIO_CHANNEL;
  peer.ifidx = WIFI_IF_STA;
  peer.encrypt = false;
  if (esp_now_add_peer(&peer) != ESP_OK ||
      esp_now_register_recv_cb(onReceive) != ESP_OK ||
      esp_now_register_send_cb(onSent) != ESP_OK) {
    Serial.println("NET OFF: ESP-NOW peer/callback setup failed");
    esp_now_deinit();
    return false;
  }
  return true;
}

void toggleSpeaker() {
  speakerEnabled = !speakerEnabled;
  while (xQueueReceive(receiveQueue, &receivePacket, 0) == pdTRUE) {}
  Serial.println(speakerEnabled ? "RECEIVED AUDIO: ON (low level)"
                                : "RECEIVED AUDIO: MUTED");
}

void printHelp() {
  Serial.println("PTT GPIO13: hold to transmit, release to receive.");
  Serial.println("Middle GPIO23: toggle received audio; starts MUTED.");
  Serial.println("Serial m: toggle mute | l: TX left slot | r: TX right slot");
  Serial.println("Screen row 1: own MAC; row 2: T/R, local L/R levels, M/S.");
  Serial.println("Chart: local mic; L solid, R dotted; relative scale, not dB.");
  Serial.println("ZERO DATA = all raw microphone words were zero this interval.");
  Serial.println("NET OFF = radio init failed; AUDIO ERR = audio transfer failed.");
  Serial.println("Broadcast TX callback OK does NOT confirm remote reception.");
  Serial.println("Use the same firmware on both boards. Test speech without touch.");
}

void pollControls() {
  uint32_t now = millis();
  pttButton.update(now);
  if (muteButton.update(now) && muteButton.pressed()) toggleSpeaker();

  bool nextTransmit = pttButton.pressed();
  if (nextTransmit != transmitting) {
    transmitting = nextTransmit;
    while (xQueueReceive(receiveQueue, &receivePacket, 0) == pdTRUE) {}
    Serial.println(transmitting ? "TRANSMIT START" : "TRANSMIT STOP");
  }

  while (Serial.available()) {
    char command = Serial.read();
    if (command == 'm' || command == 'M') toggleSpeaker();
    if (command == 'h' || command == 'H') printHelp();
    if (command == 'l' || command == 'L') {
      transmitSlot = 0;
      Serial.println("TX microphone slot: LEFT");
    }
    if (command == 'r' || command == 'R') {
      transmitSlot = 1;
      Serial.println("TX microphone slot: RIGHT");
    }
  }
}

void measureMicrophone() {
  for (int i = 0; i < FRAMES; i++) {
    int32_t rawL = microphoneFrames[2 * i];
    int32_t rawR = microphoneFrames[2 * i + 1];
    if (rawL != 0 || rawR != 0) nonzeroSinceDisplay = true;
    double left = rawL / 65536.0;
    double right = rawR / 65536.0;
    sumL += left;
    sumR += right;
    squaresL += left * left;
    squaresR += right * right;
  }
  measuredFrames += FRAMES;
}

void sendMicrophone() {
  if (!transmitting || !networkReady) return;
  portENTER_CRITICAL(&sendMux);
  bool busy = sendBusy;
  if (!busy) sendBusy = true;
  portEXIT_CRITICAL(&sendMux);
  if (busy) {
    sendBusyDrops++;
    return;
  }

  transmitPacket.magic = PACKET_MAGIC;
  transmitPacket.version = PACKET_VERSION;
  transmitPacket.count = FRAMES;
  transmitPacket.reserved = 0;
  transmitPacket.sequence = sequenceNumber++;
  // No microphone boost. Preserve original 16-bit-scale PCM.
  for (int i = 0; i < FRAMES; i++) {
    transmitPacket.pcm[i] = (int16_t)(microphoneFrames[2 * i + transmitSlot] >> 16);
  }

  esp_err_t result = esp_now_send(broadcastMac,
    reinterpret_cast<const uint8_t *>(&transmitPacket), sizeof(transmitPacket));
  if (result != ESP_OK) {
    sendImmediateErrors++;
    portENTER_CRITICAL(&sendMux);
    sendBusy = false;
    portEXIT_CRITICAL(&sendMux);
  }
}

bool writePlayback() {
  memset(playbackFrames, 0, sizeof(playbackFrames));

  // Discard excess latency if the receiver falls behind.
  while (uxQueueMessagesWaiting(receiveQueue) > 8) {
    if (xQueueReceive(receiveQueue, &receivePacket, 0) != pdTRUE) break;
  }

  bool havePacket = xQueueReceive(receiveQueue, &receivePacket, 0) == pdTRUE;
  if (!transmitting && speakerEnabled && havePacket) {
    for (int i = 0; i < FRAMES; i++) {
      int32_t sample = (int32_t)(receivePacket.pcm[i] * PLAYBACK_GAIN);
      sample = constrain(sample, -PLAYBACK_LIMIT, PLAYBACK_LIMIT);
      // Multiply rather than left-shifting a negative signed number.
      int32_t value = sample * 65536;
      playbackFrames[2 * i] = value;
      playbackFrames[2 * i + 1] = value;
    }
  }
  // Continuous zero-valued samples while muted, transmitting, or no packet.
  // Software silence is not physical power isolation of the amplifier.
  return audio.write(playbackFrames, sizeof(playbackFrames)) == sizeof(playbackFrames);
}

void updateChart() {
  if (millis() - lastDisplay < 200 || measuredFrames == 0) return;
  lastDisplay = millis();
  double averageL = sumL / measuredFrames;
  double averageR = sumR / measuredFrames;
  levelL = sqrt(fmax(0.0, squaresL / measuredFrames - averageL * averageL));
  levelR = sqrt(fmax(0.0, squaresR / measuredFrames - averageR * averageR));
  allZeroData = !nonzeroSinceDisplay;
  sumL = sumR = squaresL = squaresR = 0;
  measuredFrames = 0;
  nonzeroSinceDisplay = false;

  for (int i = 0; i < GRAPH_POINTS - 1; i++) {
    graphL[i] = graphL[i + 1];
    graphR[i] = graphR[i + 1];
  }
  graphL[GRAPH_POINTS - 1] = levelL;
  graphR[GRAPH_POINTS - 1] = levelR;
  float scale = 20.0f;
  for (int i = 0; i < GRAPH_POINTS; i++) {
    scale = fmaxf(scale, fmaxf(graphL[i], graphR[i]));
  }

  display.clearDisplay();
  display.setCursor(0, 0);
  display.print(myMac);
  display.setCursor(108, 0);
  display.print("CH1");
  if ((lastDisplay / 200) % 2 == 0) display.drawPixel(126, 2, SSD1306_WHITE);
  display.setCursor(0, 8);
  if (!networkReady) {
    display.printf("NET! L:%.0f R:%.0f", levelL, levelR);
  } else if (allZeroData) {
    display.printf("%c ZERO DATA %c", transmitting ? 'T' : 'R', speakerEnabled ? 'S' : 'M');
  } else {
    display.printf("%c L:%.0f R:%.0f %c", transmitting ? 'T' : 'R',
                   levelL, levelR, speakerEnabled ? 'S' : 'M');
  }
  display.drawLine(2, 16, 2, 31, SSD1306_WHITE);
  display.drawLine(2, 31, 127, 31, SSD1306_WHITE);
  for (int i = 1; i < GRAPH_POINTS; i++) {
    int previousY = 30 - (int)(graphL[i - 1] / scale * 13);
    int leftY = 30 - (int)(graphL[i] / scale * 13);
    int rightY = 30 - (int)(graphR[i] / scale * 13);
    display.drawLine(4 + i, previousY, 5 + i, leftY, SSD1306_WHITE);
    if (i % 2 == 0) display.drawPixel(5 + i, rightY, SSD1306_WHITE);
  }
  display.display();
}

void printStatus() {
  if (millis() - lastStatus < 1000) return;
  lastStatus = millis();
  uint32_t txOK, txFail, rxCount, rxDrop;
  portENTER_CRITICAL(&sendMux);
  txOK = sentCallbacksOK;
  txFail = sentCallbacksFailed;
  rxCount = receivedPackets;
  rxDrop = receiveDrops;
  portEXIT_CRITICAL(&sendMux);
  Serial.printf(
    "MODE=%s | MIC L=%.2f R=%.2f | RAW=%s | SPK=%s | TX_SLOT=%c | "
    "RX=%lu DROP=%lu | TX_CB_OK=%lu FAIL=%lu BUSY_DROP=%lu SEND_ERR=%lu\n",
    transmitting ? "TX" : "RX", levelL, levelR,
    allZeroData ? "ALL_ZERO" : "NONZERO", speakerEnabled ? "ON" : "MUTED",
    transmitSlot == 0 ? 'L' : 'R', (unsigned long)rxCount,
    (unsigned long)rxDrop, (unsigned long)txOK, (unsigned long)txFail,
    (unsigned long)sendBusyDrops, (unsigned long)sendImmediateErrors);
}

void setup() {
  Serial.begin(115200);
  delay(700);
  Serial.println("WALKIE MAC CHART - MAC FIX REV 2");
  readDisplayMac(false);
  pttButton.begin();
  muteButton.begin();
  transmitting = pttButton.pressed();

  Wire.begin(OLED_SDA, OLED_SCL);
  Wire.beginTransmission(0x3C);
  if (Wire.endTransmission() != 0) {
    Serial.println("ERROR: OLED not responding at 0x3C on SDA26/SCL25");
    return;
  }
  if (!display.begin(SSD1306_SWITCHCAPVCC, 0x3C, false, false)) {
    Serial.println("ERROR: OLED initialization failed");
    return;
  }
  displayReady = true;
  display.setTextSize(1);
  display.setTextWrap(false);
  display.setTextColor(SSD1306_WHITE);
  showMessage("STARTING\nSPEAKER MUTED");

  receiveQueue = xQueueCreate(RX_QUEUE_LENGTH, sizeof(AudioPacket));
  if (receiveQueue == nullptr) {
    showMessage("ERROR: RX QUEUE");
    return;
  }

  networkReady = startNetwork();
  if (!networkReady) Serial.println("NET OFF: local mic chart still available");

  audio.setPins(AUDIO_BCLK, AUDIO_WS, AMP_DATA, MIC_DATA);
  audio.setTimeout(200);
  audioReady = audio.begin(I2S_MODE_STD, SAMPLE_RATE,
                           I2S_DATA_BIT_WIDTH_32BIT, I2S_SLOT_MODE_STEREO);
  if (!audioReady) {
    audio.end();
    showMessage("ERROR: I2S START");
    return;
  }
  // Initialize the TX data path with silence.
  if (!writePlayback()) {
    audioReady = false;
    audio.end();
    showMessage("ERROR: AUDIO WRITE");
    return;
  }
  printHelp();
}

void loop() {
  if (!audioReady) {
    delay(100);
    return;
  }

  pollControls();
  size_t bytesRead = audio.readBytes((char *)microphoneFrames, sizeof(microphoneFrames));
  if (bytesRead != sizeof(microphoneFrames)) {
    audioReady = false;
    audio.end();
    showMessage("ERROR: AUDIO READ");
    return;
  }
  measureMicrophone();
  sendMicrophone();
  if (!writePlayback()) {
    audioReady = false;
    audio.end();
    showMessage("ERROR: AUDIO WRITE");
    return;
  }
  updateChart();
  printStatus();
}
