// aot3titan - stage 4 + spawn test: bring a nearby Titan, let the camera follow it,
// and (event only) ask the game to create one more character of a chosen type.
//
//   F7  move the nearest animated Titan in front of you
//   F8  camera follows that Titan / back to your Scout
//   F6  write what the mod can see to the log (changes nothing)
//   event Local\aot3titan_spawn: create one character, type id from mod\spawn.txt
//
// Memory writes: the two jump displacements that route character updates through
// the mod, the one call that ticks the spawner each frame, one vtable slot for the
// camera, one Titan's position when F7 is pressed, and the new character when a
// spawn is requested. Nothing on disk except the log; the save is never touched.
#include <windows.h>
#include <intrin.h>
#include <algorithm>
#include <cmath>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
#include <d3d12.h>
#include <dxgi1_4.h>

#include "paths.inc"
#define kLogPath   DataPath(kLogName)
#define kSpawnPath DataPath("spawn.txt")

// Image-relative addresses (see NOTES.md).
static const uintptr_t kRvaUpdate       = 0x2943630;              // per-character update (rcx=character, xmm1=dt)
static const uintptr_t kRvaSites[2]     = { 0x294F66A, 0x294F6A7 };  // the only two jumps into it
static const uintptr_t kRvaComponentVt  = 0x3b1c728;              // at character+0x8D0
static const uintptr_t kRvaControllerVt = 0x3b20d88;
static const uintptr_t kRvaMotionVt     = 0x3b209b8;
static const uintptr_t kRvaCameraSlot   = 0x3beb5c0;  // vtable slot: "get this frame's camera"
static const uintptr_t kRvaCameraGet    = 0x31dd350;  // what that slot holds
static const uintptr_t kRvaPoolStep     = 0x294c930;  // a step of the character pool update that runs every frame in EVERY kind of mission, rcx = character pool
static const uintptr_t kRvaPoolCall     = 0x2952999;  // the call to it in the pool update FUN_142952380. (Not the wave spawner's call at 0x2952986: story missions skip that one)
static const uintptr_t kRvaGameState    = 0x3f675a0;  // pointer to the game state; +0x18E70A = which mode is running
static const uintptr_t kRvaAlloc        = 0x29513b0;  // pool, flag -> new character slot (or null)
static const uintptr_t kRvaSetType      = 0x295bc90;  // character, type id, 0, 0
static const uintptr_t kRvaFinish       = 0x2948670;  // character, 0xFFFF, 0, 0, position vec4*, facing vec4*

typedef void (*UpdateFn)(void* character, float dt);
typedef void (*PoolTickFn)(void* pool);
typedef uint8_t* (*AllocFn)(void* pool, char flag);
typedef void (*SetTypeFn)(void* character, uint16_t type, char a, char b);
typedef bool (*FinishFn)(void* character, uint16_t a, char b, char c, float* pos, float* face);
typedef void* (*CameraGetFn)(void* self, int index, float* out);

static CRITICAL_SECTION g_cs;
static HANDLE    g_log = INVALID_HANDLE_VALUE;
static uintptr_t g_base = 0;
static UpdateFn  g_original = nullptr;
static volatile LONG g_guardHits = 0;            // null reads skipped by the fault guard (see "fault guard" below)
static volatile LONG g_vehUnknown = 0;           // other access violations in the exe that the guard logged
static const uintptr_t kGuardRva = 0x29d68b7;    // exe+0x29d68b7: mov eax,[r8+0x80] with r8 == 0 (NOTES section 24)

static const int kSlots = 1024;
static void* volatile g_slots[kSlots];       // characters seen while collecting
static volatile LONG  g_collect = 0;
static void* volatile g_pending = nullptr;
// Characters to be removed: UpdateHook sets bit 63 of char+0x90 ("remove me") on them, the game's own post-update step (FUN_142940780) puts them into the pool's
// removal queue, the reaper (FUN_1429509f0) runs the destructor chain and frees the slot (NOTES section 13). The Titan vanishes at once, nothing is left behind.
static void* volatile g_despawn[8] = {};
// A Titan struck down by the form dies the game's own way (NOTES 55): FUN_142aedb90(controller) empties his health and runs the whole death. Writing 0 into the health alone, as the mod did before, leaves him
// walking about with no health at all. It is called from the character's own update.
static const uintptr_t kRvaDie = 0x2aedb90; typedef void (*DieFn)(void*); static void* volatile g_die[16] = {}; static volatile LONG g_dieN = 0, g_dieFaults = 0;
static bool Dying(uint8_t* ctl) { __try { uint8_t* h = *(uint8_t**)(ctl + 0x2e0); return (*(uint64_t*)(ctl + 0xb8) >> 50 & 1) || (h && h[0x72d]); } __except (EXCEPTION_EXECUTE_HANDLER) { return true; } }
static bool Slay(uint8_t* ch) {                              // true: he goes down now; false: already dying, asked for already, or one the game does not let die
    __try {
        uint8_t* ctl = *(uint8_t**)(ch + 0xb00); if (!ctl || Dying(ctl)) return false;
        uint8_t* rec = *(uint8_t**)(ctl + 0x2f0); if (!rec || (*(uint32_t*)(rec + 0xb8) & 0x100)) return false;
        for (void* volatile& d : g_die) if (d == ch) return false;
        for (void* volatile& d : g_die) if (!InterlockedCompareExchangePointer(&d, ch, nullptr)) return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    return false;
}
static void FallNow(uint8_t* ctl);
static void DieTick(uint8_t* ch) {
    for (void* volatile& d : g_die) if (d == ch && InterlockedCompareExchangePointer(&d, nullptr, ch) == ch) {
        __try { uint8_t* ctl = *(uint8_t**)(ch + 0xb00); 
            if (ctl && !Dying(ctl) && *(uint8_t**)(ctl + 0x2e0)) {
                uint8_t* g = *(uint8_t**)(ctl + 0x360); if (g && (*(uint32_t*)(ctl + 0x1f4) & 0x800)) for (int i = 0; i < 10; i++) if (*(g + 0x1ce8 + i * 0x2c) == 0) { *(float*)(g + 0x1cc0 + i * 0x2c) = 0.f; break; }
                static const uint8_t sig[14] = { 0x48, 0x81, 0xEC, 0x98, 0, 0, 0, 0x48, 0x8B, 0x81, 0xF0, 0x02, 0, 0 }; if (!memcmp((const void*)(g_base + kRvaDie), sig, 14)) ((DieFn)(g_base + kRvaDie))(ctl); InterlockedIncrement(&g_dieN); FallNow(ctl);
            }
        } __except (EXCEPTION_EXECUTE_HANDLER) { InterlockedIncrement(&g_dieFaults); }
    }
}
static void RequestDespawn(void* ch) {
    for (int i = 0; i < 8; i++) if (g_despawn[i] == ch) return;
    for (int i = 0; i < 8; i++) if (InterlockedCompareExchangePointer(&g_despawn[i], ch, nullptr) == nullptr) return;
}   // character to move on its next update
static float          g_target[3];

// A start time that is never 0 (0 = not running). Not "GetTickCount() | 1": that can lie 1 ms in the future, and the unsigned difference is then 4 billion - the wait counted as over at once.
static DWORD NowT() { const DWORD t = GetTickCount(); return t ? t : 1; }
static volatile LONG g_cmdLog = 0;                          // script "cmdlog 1": every change of the AI's command words is written down (tests only)
static void Log(const char* fmt, ...) {
    char line[1024];
    SYSTEMTIME st; GetLocalTime(&st);
    int n = _snprintf_s(line, sizeof(line), _TRUNCATE, "[%02d:%02d:%02d.%03d] ",
                        st.wHour, st.wMinute, st.wSecond, st.wMilliseconds);
    if (n < 0) n = 0;
    va_list ap; va_start(ap, fmt);
    int m = _vsnprintf_s(line + n, sizeof(line) - n - 2, _TRUNCATE, fmt, ap);
    va_end(ap);
    if (m < 0) m = (int)strlen(line + n);
    int total = n + m;
    line[total++] = '\r'; line[total++] = '\n';

    EnterCriticalSection(&g_cs);
    if (g_log != INVALID_HANDLE_VALUE) {
        DWORD written = 0;
        WriteFile(g_log, line, (DWORD)total, &written, nullptr);      // no FlushFileBuffers: it made the disk wait on every line (2.3 ms instead of 0.05), five times a second as a Titan, while the game streams its sound from the same disk (NOTES 57). What is written stays written even if the game crashes
    }
    LeaveCriticalSection(&g_cs);
}

// ---------------------------------------------------------------- game thread

static void Record(void* c) {
    size_t i = (size_t)((((uint64_t)c >> 4) * 0x9E3779B97F4A7C15ull) >> 54);
    for (int n = 0; n < kSlots; n++, i = (i + 1) % kSlots) {
        void* prev = InterlockedCompareExchangePointer(&g_slots[i], c, nullptr);
        if (!prev || prev == c) return;
    }
}

// The motion record at +0x20 is the authoritative position. It also holds older
// copies and body points up to +0xD0; shift them all together so the game does
// not treat the jump as a walk and stop the Titan at the first obstacle.
// The controller keeps a SECOND motion record (ctl+0x390, same class as the one at +0x2f8): its +0x20 is the position, +0x30 the velocity, +0x58/+0x5c/+0x74 copies of y.
// The game restores the first record from it, so a far move that only shifts the first one is undone within the frame.
static void ShiftRecordB(uint8_t* ctl, const float* d) {
    uint8_t* b = *(uint8_t**)(ctl + 0x390);
    if (!b || *(uintptr_t*)b != g_base + kRvaMotionVt) return;
    float* p = (float*)(b + 0x20);
    for (int i = 0; i < 3; i++) p[i] += d[i];
    *(float*)(b + 0x58) += d[1]; *(float*)(b + 0x5c) += d[1]; *(float*)(b + 0x74) += d[1];
}

static void ApplyMove(uint8_t* b) {
    __try {
        uint8_t* ctl = *(uint8_t**)(b + 0xb00);
        if (!ctl) return;
        uint8_t* rec = *(uint8_t**)(ctl + 0x2f8);
        if (!rec || *(uintptr_t*)rec != g_base + kRvaMotionVt) return;
        float* pos = (float*)(rec + 0x20);
        const float d[3] = { g_target[0] - pos[0], g_target[1] - pos[1], g_target[2] - pos[2] };
        for (int off = 0x20; off <= 0xd0; off += 0x10) {
            float* v = (float*)(rec + off);
            for (int i = 0; i < 3; i++) v[i] += d[i];
        }
        float* m = (float*)(rec + 0x250);                   // the world matrix translation (w = 1): the collision sweep starts there, so a far move must shift it too
        for (int i = 0; i < 3; i++) m[i] += d[i];
        ShiftRecordB(ctl, d);
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}

// ---- passive Erens and a protected Scout (NOTES section 39)
// A character keeps its AI target in char+0xB10 (main) / +0xB18 with the target's slot id in +0x1F8 / +0x1FA; FUN_14293DB50(char) is the game's own
// "forget the target" (it also takes this character off the target's attacker list). An Eren that has no target never starts the attack the AI wants.
static const uintptr_t kRvaClearTarget = 0x293db50;
static const uintptr_t kRvaSetTarget = 0x293dc70;            // FUN_14293dc70(self, target)
// Attack mode (NOTES section 42): while the attack key is held the driven Eren gets the nearest hostile Titan as his target, joins the Scouts' team (so the
// hit resolution counts the Titan as his enemy) and the AI does the walking and fighting; the driver's own movement overrides are skipped. Released -> target
// cleared, team restored, the driver walks him again.
static uint8_t* volatile g_atkTarget = nullptr;              // chosen by the worker thread
static volatile LONG g_atkHeld = 0;                          // attack key (or script command) active
static volatile LONG g_atkActive = 0;                        // the game thread has switched the Eren into attack mode
static int g_atkSavedTeam = -1;
static volatile LONG g_runOn = 0;                            // a blow is being played (set with g_run.on)
static uint8_t* volatile g_atkEren = nullptr;                // the driven Eren (set by DriveOn)
extern volatile LONG g_drive;
static uint8_t* volatile g_playerChar = nullptr;              // the Scout while driving (also set by DriveOn)
// Titan health, health bar, cooldown, keys (NOTES 61). TitanShift.ini fills them (SettingsLoad); script commands "hp", "armor", "regen", "cooldown".
static volatile LONG g_hpOn = 1, g_hpRevertReq = 0, g_cdSec = 8; static float g_hpArmor = 4.f, g_hpRegen = 0.012f; static DWORD g_cdUntil = 0;
static volatile float g_hpFrac = 1.f; static volatile DWORD g_hpHitAt = 0; static uint8_t* g_hpFor = nullptr; static bool g_hpSpent = false; static float g_hpPrev = 0.f; static DWORD g_hpTickAt = 0, g_hpLogAt = 0; static float g_hpLogSum = 0.f;
// Berserk (NOTES 62): a move of the Attack Titan. For g_bSec seconds he is faster, reaches further, takes less damage and steams (BerserkStart / BerserkTick, after Card).
static volatile DWORD g_bUntil = 0, g_bNext = 0; static volatile LONG g_bSec = 25;
static inline bool Berserk() { return g_bUntil && (LONG)(GetTickCount() - g_bUntil) < 0; }
static inline float BerserkSpeed() { return Berserk() ? 1.25f : 1.f; } static inline float BerserkReach() { return Berserk() ? 1.25f : 1.f; } static inline float BerserkTough() { return Berserk() ? 2.f : 1.f; }
static void BerserkStart(); static void BerserkTick();
static volatile LONG g_blowId = 0; static float g_atkReach = 1.f;      // g_blowId: one number per blow, so that a blow hurts a Titan once. TitanShift.ini AttackReach (NOTES 65): the reach of every blow as a share of its own
static volatile float g_dmgMul = 1.f, g_stunMul = 1.f;      // TitanShift.ini DamageMultiplier / StunMultiplier: how much health and how much posture your blows take off a Titan (1 = 100 %, 0.5 = 50 %, 2 = 200 %)
static int g_keyTf = VK_F10, g_keyNx = VK_F11; static char g_keyTfN[8] = "F10", g_keyNxN[8] = "F11";      // the key that transforms / changes back, the key that picks the next form
// The Titan's letter keys are places on the keyboard, not letters: a French (AZERTY) keyboard walks with Z Q S D, a German one is right as well. 'W' here means "the key where a US keyboard has W".
static int LayoutVk(int vk) {
    if (vk < 'A' || vk > 'Z') return vk;
    static const uint8_t sc[26] = { 0x1E, 0x30, 0x2E, 0x20, 0x12, 0x21, 0x22, 0x23, 0x17, 0x24, 0x25, 0x26, 0x32, 0x31, 0x18, 0x19, 0x10, 0x13, 0x1F, 0x14, 0x16, 0x2F, 0x11, 0x2D, 0x15, 0x2C };      // A..Z
    const UINT k = MapVirtualKeyExW(sc[vk - 'A'], MAPVK_VSC_TO_VK, GetKeyboardLayout(GetWindowThreadProcessId(GetForegroundWindow(), nullptr)));
    return k ? (int)k : vk;
}
static volatile LONG g_erenGod = 1;                          // keep the driven Eren's HP gauge full
// The shifters the transformation can create (NOTES section 43): the Titan form is spawned as this type with the ordinary-Titan group override (101).
struct ShifterDef { const char* name; int type; float camH; int group; int base; const char* title; };   // base: the form whose moves, attacks and jump it uses (0 = its own rows)
//   // group: the form's OWN motion bank (its animations); loaded by the game's loader thread (NOTES 44)
//   // camH: the height (cm) the follow camera scales its distance with (every Titan's own height field reads 2200)
static const ShifterDef kShifters[] = {
    { "eren", 741, 2200.f, 24, 0, "ATTACK TITAN (EREN)" }, { "armored", 710, 2400.f, 21, 0, "ARMORED TITAN (REINER)" }, { "colossus", 700, 9000.f, 20, 0, "COLOSSAL TITAN (BERTHOLDT)" },
    { "female", 720, 2200.f, 22, 0, "FEMALE TITAN (ANNIE)" }, { "beast", 730, 2600.f, 23, 0, "BEAST TITAN (ZEKE)" }, { "ymir", 750, 1500.f, 25, 0, "JAW TITAN (YMIR)" },
    { "cart", 760, 1300.f, 28, 0, "CART TITAN (PIECK)" }, { "warhammer", 780, 2200.f, 31, 0, "WAR HAMMER TITAN" }, { "jaw", 790, 1700.f, 32, 0, "JAW TITAN (GALLIARD)" },
#include "variants.inc"
};
static int BaseOf(int type) { for (const ShifterDef& d : kShifters) if (d.type == type && d.base) return d.base; return type; }
static volatile float g_camH = 0.f;                         // 0: use the character's own height field
static volatile LONG g_native = 1;                          // 1: every form uses its own motion bank (script "native 0|1"); 0 or a failed load: the ordinary Titans' group 101
static volatile LONG g_nativeBad = 0;                       // type whose own bank could not be loaded: falls back to group 101
static int NativeGroup(int type) { if (g_native && g_nativeBad != type) for (const ShifterDef& d : kShifters) if (d.type == type) return d.group; return 101; }
static volatile LONG g_shifterType = 741;                      // 0: spawn.txt decides (the Eren); otherwise the type picked with "shifter <name>" / F11
static uint8_t* g_tfEren = nullptr;                          // the Titan form created by the transformation
static uint8_t* g_spawned = nullptr;                         // the character the last spawn produced
// The KIND of a character: every Eren (740 / 741), plus the character the mod itself created when another shifter type is chosen.
// This says nothing about WHOSE character it is: the mission's own Eren (the ally who fights beside the player) is of this kind too.
static bool IsShifterKind(uint8_t* ch, uint16_t t) {
    if (t == 741 || t == 740) return true;
    return g_shifterType && t == (uint16_t)g_shifterType && (ch == g_spawned || ch == g_tfEren || ch == g_atkEren);
}
static bool ModOwns(uint8_t* ch);   // defined after g_tfBusy: the Titan form the mod itself made and is responsible for
static bool ScoutShielded();        // defined after g_tfBusy: the Scout is protected only while a transformation is being made, runs or ends
static void StaggerHold(uint8_t* ch);   // defined with the damage system: a Titan whose posture is broken forgets his target
// A character that is one of "my" Titan forms: of that kind AND made by the mod. Only these are made passive (target forgotten every frame, see g_passive).
// The mission's own Eren and its natural Titans (an Armored Titan, Annie, Reiner's fight in chapter 7) are NOT mine, so they keep their AI: it used to be broken
// for every Eren the moment the mod was loaded, because the kind alone decided.
static bool IsShifterChar(uint8_t* ch, uint16_t t) { return IsShifterKind(ch, t) && ModOwns(ch); }
static volatile LONG g_passive = 1;   // 1: every Titan form the mod itself made (IsShifterChar; never the mission's own Eren or Titans) is made to forget its target before each update
static volatile LONG g_protect = 1;   // 1: the player's Scout is refilled to full health each update
static volatile LONG g_clears = 0, g_clearFaults = 0, g_refills = 0;

// ctl -> character table of the Erens, filled by UpdateHook, so the input hook (which only sees the controller) can make ANY Eren forget its target,
// not just the driven one (an Eren that is not driven used to attack the Scout point-blank the moment drive mode ended).
struct ErenSlot { uint8_t* volatile ctl; uint8_t* volatile ch; };
static ErenSlot g_erens[16];
static void NoteEren(uint8_t* ch, uint8_t* ctl) {
    int freeIx = -1;
    for (int i = 0; i < 16; i++) {
        if (g_erens[i].ctl == ctl) { g_erens[i].ch = ch; return; }
        if (freeIx < 0 && (!g_erens[i].ctl || !g_erens[i].ch)) freeIx = i;
    }
    if (freeIx < 0) freeIx = (int)((uintptr_t)ctl >> 4) & 15;     // table full: overwrite a slot (stale entries are validated before use)
    g_erens[freeIx].ch = ch; g_erens[freeIx].ctl = ctl;
}
static uint8_t* ErenOfCtl(uint8_t* ctl) {
    for (int i = 0; i < 16; i++) if (g_erens[i].ctl == ctl) return g_erens[i].ch;
    return nullptr;
}

// ---- attack recorder (script command "watch on|off"): logs the derived command bits and the motion id of any non-Eren character that has a target within 15 m,
// to learn which command bits make a Titan start its attack (NOTES section 43).
static volatile LONG g_watch = 0, g_watchLines = 0;
struct WatchSlot { uint8_t* volatile ctl; uint8_t* volatile ch; uint64_t b0, b1, b2; uint32_t id; };
static WatchSlot g_ws[8];
static void NoteWatch(uint8_t* ch, uint8_t* ctl) {
    int freeIx = -1;
    for (int i = 0; i < 8; i++) {
        if (g_ws[i].ctl == ctl) { g_ws[i].ch = ch; return; }
        if (freeIx < 0 && !g_ws[i].ctl) freeIx = i;
    }
    if (freeIx < 0) freeIx = (int)((uintptr_t)ctl >> 4) & 7;
    g_ws[freeIx].ctl = ctl; g_ws[freeIx].ch = ch; g_ws[freeIx].b0 = g_ws[freeIx].b1 = g_ws[freeIx].b2 = ~0ull; g_ws[freeIx].id = 0;
}
static void WatchLog(uint8_t* cmd, uint8_t* ctx) {
    if (g_watchLines > 1500) return;
    __try {
        uint8_t* ctl = *(uint8_t**)(ctx + 0x10);
        for (int i = 0; i < 8; i++) {
            if (!ctl || g_ws[i].ctl != ctl) continue;
            uint8_t* ch = g_ws[i].ch;
            if (!ch || *(uint8_t**)(ch + 0xb00) != ctl) return;
            uint8_t* tg = *(uint8_t**)(ch + 0xb10);
            if (!tg) return;
            const uint64_t b0 = *(uint64_t*)cmd, b1 = *(uint64_t*)(cmd + 8), b2 = *(uint64_t*)(cmd + 0x10), inst = *(uint64_t*)(cmd - 0x1520 + 0x20);
            uint32_t id = 0; if (inst) id = *(uint32_t*)inst;
            if (b0 == g_ws[i].b0 && b1 == g_ws[i].b1 && b2 == g_ws[i].b2 && id == g_ws[i].id) return;
            g_ws[i].b0 = b0; g_ws[i].b1 = b1; g_ws[i].b2 = b2; g_ws[i].id = id;
            const float* a = (const float*)(ch + 0x60); const float* t = (const float*)(tg + 0x60);
            const float dx = t[0] - a[0], dz = t[2] - a[2];
            InterlockedIncrement(&g_watchLines);
            Log("  watch ch %llx type %u team %u -> tgt type %u team %u dist %.0f | b0=%016llx b1=%016llx b2=%016llx id=%u",
                (unsigned long long)ch, (unsigned)*(uint16_t*)(ch + 0x44), (unsigned)*(ch + 0x20b), (unsigned)*(uint16_t*)(tg + 0x44), (unsigned)*(tg + 0x20b), sqrtf(dx * dx + dz * dz),
                (unsigned long long)b0, (unsigned long long)b1, (unsigned long long)b2, id);
            return;
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}

static void ClearTarget(uint8_t* ch) {
    if (!ch) return;
    __try {
        if (*(uint64_t*)(ch + 0xb10) || *(uint64_t*)(ch + 0xb18)) {
            typedef void (*Fn)(void*);
            ((Fn)(g_base + kRvaClearTarget))(ch);
            *(uint64_t*)(ch + 0xb10) = 0; *(uint64_t*)(ch + 0xb18) = 0;
            *(uint16_t*)(ch + 0x1f8) = 0xffff; *(uint16_t*)(ch + 0x1fa) = 0xffff;
            InterlockedIncrement(&g_clears);
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) { InterlockedIncrement(&g_clearFaults); }
}

// Runs for every character every frame, on the game's job threads.
// Motion trace (script "trace <samples>", written to mod\trace.txt when full): where the driven form is at fixed points of the game's frame: A before its update, I at the input hook, C after its update, D at the camera.
struct TraceRow { LONGLONG q; char at; uint32_t id; float clk, rx, ry, rz, cx, cz, fx, fz, vx, vz, sx, sz, k; };
static TraceRow* g_trace = nullptr; static volatile LONG g_traceN = 0, g_traceCap = 0;
static void TraceAt(char at, uint8_t* me) {
    if (!g_traceCap || !me) return;
    __try {
        uint8_t* ctl = *(uint8_t**)(me + 0xb00); if (!ctl) return; uint8_t* rec = *(uint8_t**)(ctl + 0x2f8); uint8_t* comp = *(uint8_t**)(ctl + 0x2d0); if (!rec || !comp) return;
        const LONG i = InterlockedIncrement(&g_traceN) - 1; if (i >= g_traceCap) return;
        TraceRow& r = g_trace[i]; LARGE_INTEGER q; QueryPerformanceCounter(&q); r.q = q.QuadPart; r.at = at; uint8_t* nd = *(uint8_t**)(comp + 0x20); r.id = nd ? *(uint32_t*)nd : 0; r.clk = *(float*)(comp + 0xa0);
        const float* p = (const float*)(rec + 0x20); r.rx = p[0]; r.ry = p[1]; r.rz = p[2]; r.cx = *(float*)(me + 0x60); r.cz = *(float*)(me + 0x68); r.fx = *(float*)(rec + 0xe0); r.fz = *(float*)(rec + 0xe8); r.vx = *(float*)(rec + 0x170); r.vz = *(float*)(rec + 0x178); r.sx = *(float*)(rec + 0x2d0); r.sz = *(float*)(rec + 0x2d8); r.k = *(float*)(rec + 0x408);
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
static void TraceWrite() {                                    // worker thread: once the buffer is full
    if (!g_traceCap || g_traceN < g_traceCap) return;
    const LONG n = InterlockedExchange(&g_traceCap, 0); FILE* f = nullptr; if (fopen_s(&f, DataPath("trace.txt"), "w") != 0 || !f) return;
    LARGE_INTEGER fq; QueryPerformanceFrequency(&fq);
    for (LONG i = 0; i < n; i++) { const TraceRow& r = g_trace[i]; fprintf(f, "%.4f %c %u %.3f %.1f %.1f %.1f %.1f %.1f %.3f %.3f %.0f %.0f %.2f %.2f %.3f\n", (double)(r.q - g_trace[0].q) / (double)fq.QuadPart, r.at, r.id, r.clk, r.rx, r.ry, r.rz, r.cx, r.cz, r.fx, r.fz, r.vx, r.vz, r.sx, r.sz, r.k); }
    fclose(f); Log("trace: %ld samples written", n);
}
// Bone positions in the world, from the game's own function (script "feet <frames>", written to mod\feet.bin): 50 skeleton slots per character (FUN_142b33580(visual, slot) = bone number, FUN_142aee350(controller, bone, out)).
static const uintptr_t kRvaBoneId = 0x2b33580, kRvaBonePos = 0x2aee350;
static bool BoneAt(uint8_t* ctl, int slot, float* out) {
    alignas(16) float o[4] = {};
    __try {
        uint8_t* vis = *(uint8_t**)(ctl + 0x308); if (!vis) return false;
        const uint16_t id = ((uint16_t (*)(void*, uint8_t))(g_base + kRvaBoneId))(vis, (uint8_t)slot); if (id == 0xffff) return false;
        if (!((char (*)(void*, uint16_t, float*))(g_base + kRvaBonePos))(ctl, id, o)) return false;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
    out[0] = o[0]; out[1] = o[1]; out[2] = o[2]; return true;
}
static const int kFeetCols = 12 + 150; static float* g_feet = nullptr; static volatile LONG g_feetN = 0, g_feetCap = 0;
static void FeetAt(uint8_t* me) {
    const LONG i = g_feetN; if (i >= g_feetCap) return; float* r = g_feet + (size_t)i * kFeetCols;
    __try {
        uint8_t* ctl = *(uint8_t**)(me + 0xb00); uint8_t* rec = *(uint8_t**)(ctl + 0x2f8); uint8_t* comp = *(uint8_t**)(ctl + 0x2d0); uint8_t* nd = *(uint8_t**)(comp + 0x20); static LONGLONG q0 = 0; LARGE_INTEGER q, f; QueryPerformanceCounter(&q); QueryPerformanceFrequency(&f); if (!i) q0 = q.QuadPart;
        r[0] = (float)((double)(q.QuadPart - q0) / (double)f.QuadPart); memcpy(r + 1, nd, 4); r[2] = *(float*)(comp + 0xa0); r[3] = *(float*)(comp + 0x74); memcpy(r + 4, rec + 0x20, 12); r[7] = *(float*)(rec + 0xe0); r[8] = *(float*)(rec + 0xe8); r[9] = *(float*)(rec + 0x2d0); r[10] = *(float*)(rec + 0x2d8); r[11] = (float)*(uint16_t*)(me + 0x44);
        for (int k = 0; k < 50; k++) if (!BoneAt(ctl, k, r + 12 + k * 3)) r[12 + k * 3] = r[13 + k * 3] = r[14 + k * 3] = 0.f;
        InterlockedIncrement(&g_feetN);
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
static void FeetFlush() {
    if (!g_feetCap || g_feetN < g_feetCap) return; const LONG n = InterlockedExchange(&g_feetCap, 0); FILE* f = nullptr; if (fopen_s(&f, DataPath("feet.bin"), "wb") != 0 || !f) return;
    fwrite(g_feet, sizeof(float) * kFeetCols, n, f); fclose(f); Log("feet: %ld frames written", n);
}
// Titan health (NOTES 61). The driven Titan's own gauge (ctl+0x360: entries of 0x2c bytes at +0x1cc0, current at +0, maximum at +4, kind byte at +0x28; kind 0 = health) really falls when Titans hit him. It used to be
// filled up every frame. Now what the game took off is divided by g_hpArmor, he heals slowly when nobody has hit him for 6 s, and at 3 % the form gives out: g_hpRevertReq makes the worker change him back
// (the body falls and lies there, corpse.inc), so the game never gets to kill him. Game thread, every update of the driven Titan; false: no gauge found, the old refill applies.
static bool HealthTick(uint8_t* ch, uint8_t* ctl) {
    uint8_t* g = *(uint8_t**)(ctl + 0x360); if (!g || !(*(uint32_t*)(ctl + 0x1f4) & 0x800)) return false;
    float* cur = nullptr; float* mx = nullptr; for (int i = 0; i < 10; i++) if (*(g + 0x1ce8 + i * 0x2c) == 0) { cur = (float*)(g + 0x1cc0 + i * 0x2c); mx = (float*)(g + 0x1cc4 + i * 0x2c); break; }
    if (!cur || !(*mx > 1.f)) return false;
    const DWORD now = GetTickCount(); const float full = *mx;
    if (ch != g_hpFor) { g_hpFor = ch; g_hpPrev = *cur = full; g_hpTickAt = now; g_hpHitAt = 0; g_hpFrac = 1.f; g_hpRevertReq = 0; g_hpSpent = false; Log("hp: the Titan starts with %.0f (the game's own gauge), toughness %.1f, healing %.1f %% a second", full, g_hpArmor, g_hpRegen * 100.f); }
    float v = *cur; const float dt = (std::min)(0.25f, (now - g_hpTickAt) * 0.001f); g_hpTickAt = now;
    if (v < g_hpPrev - 0.01f) {
        const float d = g_hpPrev - v, eff = d / (std::max)(0.1f, g_hpArmor * BerserkTough()); v = g_hpPrev - eff; g_hpHitAt = now | 1u; g_hpLogSum += d;
        if (now - g_hpLogAt > 400) { Log("hp: the game took %.0f off, counted %.0f: %.0f of %.0f left", g_hpLogSum, g_hpLogSum / (std::max)(0.1f, g_hpArmor), v, full); g_hpLogAt = now; g_hpLogSum = 0.f; }
    }
    else if (g_hpRegen > 0.f && now - g_hpHitAt > 6000 && v < full) v = (std::min)(full, v + full * g_hpRegen * dt);
    if (v <= full * 0.03f) { v = full * 0.03f; if (!g_hpSpent) { g_hpSpent = true; g_hpRevertReq = 1; Log("hp: the Titan has no strength left, the form gives out"); } }
    *cur = v; g_hpPrev = v; g_hpFrac = v / full; return true;
}
static void CorpseTick(uint8_t* ch, bool late); static bool IsCorpse(const uint8_t* c); static void ArmAt(int where); static void NukeTick(uint8_t* me); static void Govern(uint8_t* me); static void GateTick(uint8_t* ch); static void WakeScout(); static uint8_t* volatile g_sleepCtl = nullptr; static uint32_t g_srOn = 0; static void ProbeRound(const float* pos); static void ScanRow(); static void ScanStart(const float* p); static void StepRecTick(uint8_t* me); static void StepRecOff(); static void WallTick(uint8_t* ch, bool form); static volatile LONG g_probeReq = 0, g_scoutSleep = 1; static volatile LONG g_govReset = 0;
// Frame times of the driven form (NOTES 62): the worst frame, the number of slow ones, and how many came right after a footstep. Logged with the "drive:" line. The sound of the game is mixed on the thread that also runs this hook,
// so a frame that takes long is heard as a gap.
static volatile LONG g_ftN = 0, g_ftSlow = 0, g_ftVSlow = 0, g_ftAfterStep = 0, g_ftSteps = 0; static volatile float g_ftMax = 0.f, g_ftSum = 0.f; static volatile LONG64 g_ftLast = 0, g_stepQpc = 0;
// What the mod costs (NOTES 63): processor cycles spent in the hook before and after the game's own update of a character, summed over all characters of a frame, and the game's own update for comparison. Logged with "frames:".
static volatile float g_gtSum = 0.f;                            // the game's clock (sum of the dt it hands to the hook) while a form is driven; next to the real time it shows any slow motion
static volatile unsigned long long g_cycMod = 0, g_cycOrig = 0; static LONG64 g_cycQ0 = 0; static unsigned long long g_cycT0 = 0;
static void FrameTime(float dt) {
    LARGE_INTEGER n, f; QueryPerformanceCounter(&n); QueryPerformanceFrequency(&f); const LONG64 last = g_ftLast; g_ftLast = n.QuadPart; if (!last) return;
    const float ms = (float)((n.QuadPart - last) * 1000.0 / (double)f.QuadPart); if (ms > 400.f) return;           // a pause of the game is not a frame
    g_gtSum += dt;
    InterlockedIncrement(&g_ftN); g_ftSum += ms; if (ms > g_ftMax) g_ftMax = ms; if (ms > 45.f) { InterlockedIncrement(&g_ftSlow); if (ms > 90.f) InterlockedIncrement(&g_ftVSlow); if ((n.QuadPart - g_stepQpc) * 1000.0 / (double)f.QuadPart < 200.0) InterlockedIncrement(&g_ftAfterStep); }
}
static inline void FrameStep() { LARGE_INTEGER n; QueryPerformanceCounter(&n); g_stepQpc = n.QuadPart; InterlockedIncrement(&g_ftSteps); }
static void TfClockHook(void* character, float dt); static volatile LONG g_tcOn = 0;
static void UpdateHook(void* character, float dt) {
    const unsigned long long cyc0 = __rdtsc(); if (g_tcOn) TfClockHook(character, dt);
    const bool traced = g_traceCap && character == g_atkEren; if (traced) TraceAt('A', (uint8_t*)character);
    if (g_collect) Record(character); if (*(uint64_t*)((uint8_t*)character + 0x90) & 2) ArmAt(1);
    if (g_pending == character &&
        InterlockedCompareExchangePointer(&g_pending, nullptr, character) == character)
        { ApplyMove((uint8_t*)character); if (character == g_atkEren) g_govReset = 1; }
    if (g_drive) GateTick((uint8_t*)character); else if (g_sleepCtl) WakeScout();      // however the transformation ended, the Scout never stays asleep
    if (g_drive && character == g_atkEren) { FrameTime(dt); __try { StepRecTick((uint8_t*)character); WallTick((uint8_t*)character, true); } __except (EXCEPTION_EXECUTE_HANDLER) {} Govern((uint8_t*)character); NukeTick((uint8_t*)character); } else if (!g_drive && g_srOn) StepRecOff();
    if (*(uint64_t*)((uint8_t*)character + 0x90) & 2) {
        WallTick((uint8_t*)character, false);
        const LONG rq = g_probeReq ? InterlockedExchange(&g_probeReq, 0) : 0; const float* at = (const float*)((uint8_t*)(g_drive && g_atkEren ? g_atkEren : character) + 0x60); if (rq == 2) ScanStart(at); else if (rq) ProbeRound(at); ScanRow();
    }
    CorpseTick((uint8_t*)character, false); DieTick((uint8_t*)character);
    for (int i = 0; i < 8; i++)
        if (g_despawn[i] == character && InterlockedCompareExchangePointer(&g_despawn[i], nullptr, character) == character)
            __try { InterlockedOr64((volatile LONG64*)((uint8_t*)character + 0x90), (LONG64)0x8000000000000000ull); } __except (EXCEPTION_EXECUTE_HANDLER) {}
    {
        uint8_t* ch = (uint8_t*)character;
        __try {
            const uint16_t t = *(uint16_t*)(ch + 0x44);
            if (IsShifterChar(ch, t) && *(uint8_t**)(ch + 0xb00)) NoteEren(ch, *(uint8_t**)(ch + 0xb00));
            if (g_watch && !IsShifterKind(ch, t)) {
                uint8_t* tg = *(uint8_t**)(ch + 0xb10); uint8_t* wc = *(uint8_t**)(ch + 0xb00);
                if (tg && wc) {
                    const float dx = *(float*)(tg + 0x60) - *(float*)(ch + 0x60), dz = *(float*)(tg + 0x68) - *(float*)(ch + 0x68);
                    if (dx * dx + dz * dz < 1500.f * 1500.f) NoteWatch(ch, wc);
                }
            }
            if (g_passive && IsShifterChar(ch, t) && !(ch == g_atkEren && g_runOn)) ClearTarget(ch);
            StaggerHold(ch);
            if (g_erenGod && ch == g_atkEren) {                // the driven Eren cannot be killed: his HP gauge (kind 0) stays full
                uint8_t* ctl = *(uint8_t**)(ch + 0xb00);
                uint8_t* g = ctl ? *(uint8_t**)(ctl + 0x360) : nullptr;
                if (g_hpOn && g_drive && ctl && HealthTick(ch, ctl)) {}
                else if (g && (*(uint32_t*)(ctl + 0x1f4) & 0x800))
                    for (int i = 0; i < 10; i++) if (*(g + 0x1ce8 + i * 0x2c) == 0) { *(float*)(g + 0x1cc0 + i * 0x2c) = *(float*)(g + 0x1cc4 + i * 0x2c); break; }
            }
            if (g_protect && (*(uint64_t*)(ch + 0x90) & 2)) {
                const bool shield = ScoutShielded();                              // only while a transformation is being made, runs or ends: as a human the Scout takes damage and can die
                const uint32_t hp = *(uint32_t*)(ch + 0xc8), mx = *(uint32_t*)(ch + 0xd0);
                if (shield && hp > 0 && hp < mx) { *(uint32_t*)(ch + 0xc8) = mx; InterlockedIncrement(&g_refills); }
                uint8_t* ctl = *(uint8_t**)(ch + 0xb00);
                uint8_t* rec = ctl ? *(uint8_t**)(ctl + 0x2f0) : nullptr;       // the real hp source of a non-gauge character (section 40)
                if (rec && *(float*)(rec + 0x3c) > 0.f) {                        // while transformed no single hit can reach zero
                    float* cur = (float*)(rec + 0x3c); const float full = *(float*)(rec + 0x38);
                    if (shield) { if (g_drive && ch == g_playerChar) *cur = full * 5000.f; else if (*cur != full) *cur = full; }
                    else if (full > 0.f && *cur > full) *cur = full;             // a human again: only the inflated value of the transformation is taken back, his health is otherwise left to the game
                }
            }
        } __except (EXCEPTION_EXECUTE_HANDLER) {}
    }
    const unsigned long long cyc1 = __rdtsc(); g_original(character, dt); const unsigned long long cyc2 = __rdtsc(); CorpseTick((uint8_t*)character, true);
    if (traced) TraceAt('C', (uint8_t*)character);
    if (g_feetCap && character == g_atkEren) FeetAt((uint8_t*)character);
    g_cycMod += (cyc1 - cyc0) + (__rdtsc() - cyc2); g_cycOrig += cyc2 - cyc1;
}

// ---------------------------------------------------------------- camera

static CameraGetFn      g_cameraGet = nullptr;
static uint8_t* volatile g_follow = nullptr;   // Titan the camera is on, or null
static volatile LONG    g_followFrames = 0;
static volatile LONG    g_followLost = 0;

// The finished camera: +0x00 eye, +0x10 look-at, +0x30 view matrix (translation
// at +0x60), +0x70 a second copy of it, +0xB0 projection, +0xF0 view*projection.
// The game's own rotation is kept, so mouse/stick orbiting still works; only the
// pivot moves to the Titan and the distance grows with its height.
static void ClipNear(float* out, float footY, float height, float dist);
static uint8_t* volatile g_anchorChar = nullptr; static volatile float g_anchorTall = 180.f; static volatile LONG g_anchorOk = 0;   // the character the transformation effect belongs to
static volatile DWORD g_tcUntil = 0;
static void TfClockHook(void* character, float dt) {         // game thread: the game's clock next to the real one, every half second, while a transformation runs and for 6 s after it (NOTES 63: is there slow motion?)
    if (character != (void*)g_anchorChar) return; static LONG64 t0 = 0; static double gs = 0.0; LARGE_INTEGER n, f; QueryPerformanceCounter(&n); QueryPerformanceFrequency(&f);
    if (g_tcUntil && (LONG)(GetTickCount() - g_tcUntil) > 0) { g_tcOn = 0; g_tcUntil = 0; t0 = 0; return; }
    if (!t0) { t0 = n.QuadPart; gs = 0.0; return; } gs += dt; const double real = (double)(n.QuadPart - t0) / (double)f.QuadPart;
    if (real >= 0.5) { Log("tfclock: the game's clock ran %.2f s in %.2f s of real time (x%.2f)", gs, real, real > 0.0 ? gs / real : 0.0); t0 = n.QuadPart; gs = 0.0; }
}
static float g_anchor[3] = { 0.5f, 0.8f, 0.5f }, g_anchorPos[3] = { 0.f, 0.f, 0.f };                                               // on the screen (0..1): x, feet, top; last known world position
static void Project(const float* out) {
    uint8_t* c = g_anchorChar; if (!c) { g_anchorOk = 0; return; }
    __try { if (*(uintptr_t*)(c + 0x8d0) == g_base + kRvaComponentVt) memcpy(g_anchorPos, c + 0x60, 12); } __except (EXCEPTION_EXECUTE_HANDLER) {}
    const float* m = out + 0xf0 / 4; float r[2][2]; 
    for (int i = 0; i < 2; i++) {
        const float x = g_anchorPos[0], y = g_anchorPos[1] + (i ? g_anchorTall : 0.f), z = g_anchorPos[2], w = x * m[3] + y * m[7] + z * m[11] + m[15];
        if (w < 50.f) { g_anchorOk = 0; return; }
        r[i][0] = 0.5f + 0.5f * (x * m[0] + y * m[4] + z * m[8] + m[12]) / w; r[i][1] = 0.5f - 0.5f * (x * m[1] + y * m[5] + z * m[9] + m[13]) / w;
    }
    g_anchor[0] = r[0][0]; g_anchor[1] = r[0][1]; g_anchor[2] = r[1][1]; g_anchorOk = 1;
}
static volatile float g_shake = 0.f;                          // camera shake in cm, fades by itself
static volatile LONG g_shakeOn = 1;                            // ini CameraShake: 0 = the camera never shakes (the steps, jumps, blows, the arrival)
static void Shake(float cm) { if (g_shakeOn && cm > g_shake) g_shake = cm; }
// The game's own camera shake option: with it off (byte DB+9891Bh = 0) the game starts no jolt of its own (FUN_1431e3070), and the mod's camera does not move either. The controller rumble stays.
static bool GameShakes() { bool on = true; __try { const uint8_t* db = *(const uint8_t* const*)(g_base + 0x3f675d8); if (db) on = db[0x9891b] != 0; } __except (EXCEPTION_EXECUTE_HANDLER) {} return on; }
static volatile LONG g_stepShake = 0;                          // ini StepShake: 1 = the view jolts at every step (off: players found it far too strong)
static volatile LONG g_camRun = 0;                            // the form is sprinting: wider view, camera a little further back
static volatile LONG g_camAir = 0;                            // jumping: the camera follows the height closely
static float g_camPiv[3] = { 0.f, 0.f, 0.f }, g_camRunK = 0.f; static uint8_t* g_camPivOf = nullptr; static LONGLONG g_camQ = 0;
// ---------------------------------------------------------------- the ears (NOTES 75)
// The game keeps the listener at the player's feet. For a 15 m Titan at a run that is inside his own footsteps: every step lands beside one ear, then the other.
// While the follow camera is on, the ears sit on the line from the Titan's head to that camera, keep the game's facing, and carry no speed (no pitch bending).
static float g_earAt[3], g_earEye[3]; static volatile DWORD g_earTick; static volatile float g_earK = 0.45f;   // share of the way from the head to the camera; below 0 = the game's own ears
typedef void (*ListenerFn)(void*, uint32_t, float*);
static ListenerFn g_earOrig = nullptr; static bool g_earHooked = false; static LONG64 g_earOrigQ = 0;
static void ListenerHook(void* sys, uint32_t mask, float* d) {      // d: +00h position, +10h facing, +20h up, +30h offset to the camera, +40h speed
    __try {
        const float k = g_earK;
        if (d && (mask & 1) && g_follow && k >= 0.f && GetTickCount() - g_earTick < 300) {
            for (int i = 0; i < 3; i++) d[i] = g_earAt[i] + (g_earEye[i] - g_earAt[i]) * k;
            if (mask & 8) d[12] = d[13] = d[14] = 0.f;
            if (mask & 16) d[16] = d[17] = d[18] = 0.f;
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    g_earOrig(sys, mask, d);
}
static void FollowView(float* out) {
    uint8_t* b = g_follow;
    if (!b) return;
    __try {
        static int badFrames = 0;
        if (*(uintptr_t*)(b + 0x8d0) != g_base + kRvaComponentVt) {                 // destroyed
            g_follow = nullptr; badFrames = 0;
            InterlockedExchange(&g_followLost, 1);
            return;
        }
        if (!*(uint8_t**)(b + 0xb00) || *(uint32_t*)(b + 0xc8) == 0) {              // no controller / no hp: may be momentary (the game swaps controllers); give up after ~1.5 s
            if (++badFrames > 90) { g_follow = nullptr; badFrames = 0; InterlockedExchange(&g_followLost, 1); }
            return;
        }
        badFrames = 0;
        const float* rpos = (const float*)(b + 0x60);
        const float height = g_camH > 0.f ? g_camH : *(float*)(b + 0x30);
        LARGE_INTEGER cq, cf; QueryPerformanceCounter(&cq); QueryPerformanceFrequency(&cf); float cdt = g_camQ ? (float)((double)(cq.QuadPart - g_camQ) / (double)cf.QuadPart) : 0.f; g_camQ = cq.QuadPart; if (!(cdt >= 0.f && cdt < 0.25f)) cdt = 0.25f;
        if (g_camPivOf != b || fabsf(g_camPiv[0] - rpos[0]) + fabsf(g_camPiv[2] - rpos[2]) + fabsf(g_camPiv[1] - rpos[1]) > 4000.f) { memcpy(g_camPiv, rpos, 12); g_camPivOf = b; g_camRunK = 0.f; }
        { const float kh = 1.f - expf(-cdt * 13.f), kv = 1.f - expf(-cdt * (g_camRun && !g_camAir ? 1.6f : 8.f)); g_camPiv[0] += (rpos[0] - g_camPiv[0]) * kh; g_camPiv[1] += (rpos[1] - g_camPiv[1]) * kv; g_camPiv[2] += (rpos[2] - g_camPiv[2]) * kh; }      // the camera has a little weight of its own
        g_camRunK += ((g_camRun ? 1.f : 0.f) - g_camRunK) * (1.f - expf(-cdt * 4.5f));
        float spos[3] = { g_camPiv[0], g_camPiv[1], g_camPiv[2] };
        if (g_shake > 0.5f && !GameShakes()) g_shake = g_shake * expf(-cdt * 5.5f);      // fades for the rumble, the picture stays
        else if (g_shake > 0.5f) { const double tt = (double)cq.QuadPart / (double)cf.QuadPart; const float ph = (float)fmod(tt, 1000.0); spos[0] += g_shake * 0.7f * sinf(ph * 47.f + 1.3f); spos[1] += g_shake * sinf(ph * 59.f); spos[2] += g_shake * 0.7f * sinf(ph * 53.f + 2.1f); g_shake = g_shake * expf(-cdt * 5.5f); } else g_shake = 0.f;
        const float* pos = spos;
        float* eye = out;
        float* at = out + 4;
        const float* view = out + 12;
        float* t = out + 24;

        // Leave anything that does not look like the expected camera alone.
        if (fabsf(-(eye[0] * view[0] + eye[1] * view[4] + eye[2] * view[8]) - t[0]) > 200.f) return;
        const float o[3] = { eye[0] - at[0], eye[1] - at[1], eye[2] - at[2] };
        const float len = sqrtf(o[0] * o[0] + o[1] * o[1] + o[2] * o[2]);
        if (!(len > 1.f && len < 100000.f)) return;

        float dist = (std::max)(900.f, (1.8f + 0.12f * g_camRunK) * height);
        if (o[1] < 0.f) { const float near0 = 0.55f * height / (-o[1] / len); if (near0 < dist) dist = (std::max)(near0, 1.15f * height); }
        float newAt[3] = { pos[0], pos[1] + 0.7f * height, pos[2] };
        float newEye[3];
        for (int i = 0; i < 3; i++) newEye[i] = newAt[i] + o[i] / len * dist;
        const float lift = pos[1] + 0.12f * height - newEye[1];  // keep the camera above ground
        if (lift > 0) { newEye[1] += lift; newAt[1] += lift; }

        const float d[3] = { newEye[0] - eye[0], newEye[1] - eye[1], newEye[2] - eye[2] };
        for (int i = 0; i < 3; i++) {
            t[i] -= d[0] * view[i] + d[1] * view[4 + i] + d[2] * view[8 + i];
            out[0xa0 / 4 + i] = t[i];
        }
        const float* proj = out + 0xb0 / 4;
        for (int j = 0; j < 4; j++)
            out[0x120 / 4 + j] = t[0] * proj[j] + t[1] * proj[4 + j] + t[2] * proj[8 + j] + proj[12 + j];
        for (int i = 0; i < 3; i++) { eye[i] = newEye[i]; at[i] = newAt[i]; }
        if (g_camRunK > 0.01f) {                              // sprinting: the view opens up by up to 9 %
            const float k = 1.f / (1.f + 0.09f * g_camRunK); float* P = out + 0xb0 / 4; P[0] *= k; P[5] *= k;
            for (int r = 0; r < 4; r++) { out[0xf0 / 4 + r * 4] *= k; out[0xf0 / 4 + r * 4 + 1] *= k; }
            out[0x138 / 4] = 2.f * atanf(tanf(out[0x138 / 4] * 0.5f) / k);
        }
        ClipNear(out, rpos[1], height, dist);
        for (int i = 0; i < 3; i++) { g_earAt[i] = newAt[i]; g_earEye[i] = newEye[i]; }
        g_earTick = GetTickCount();
        InterlockedIncrement(&g_followFrames);
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}

// Camera direction on the ground plane, kept for the virtual controller: forward = look-at minus eye, right = the view matrix's first column.
static volatile float g_camFwd[2] = { 0.f, 1.f };
static volatile float g_camRight[2] = { 1.f, 0.f };
static volatile LONG  g_camOk = 0;

// Scenery between the camera and the Titan (tree crowns, roofs) is simply not drawn: the near plane moves out towards him.
// +0x130 near, +0x134 far, +0x138 vertical field of view, +0x13C aspect; reversed depth: proj[2][2] = n/(f-n), proj[3][2] = n*f/(f-n).
static volatile float g_camClip = 0.8f;       // script "camclip <0..1>": near plane at this share of the free distance to the Titan (0 = the game's own)
static void ClipNear(float* out, float footY, float height, float dist) {
    const float n0 = out[0x130 / 4], f = out[0x134 / 4], fov = out[0x138 / 4];
    if (!(g_camClip > 0.f) || !(n0 > 0.f && n0 < 1000.f) || !(f > 10000.f) || !(fov > 0.1f && fov < 2.8f)) return;
    const float* proj = out + 0xb0 / 4; const float* view = out + 12;
    if (fabsf(proj[10] - n0 / (f - n0)) > 1e-6f + 0.01f * proj[10] || fabsf(proj[14] - n0 * f / (f - n0)) > 0.01f * proj[14]) return;   // not the projection we know
    float n = g_camClip * (dist - 0.45f * height);
    const float dy = out[5] - out[1], dl = sqrtf((out[4] - out[0]) * (out[4] - out[0]) + dy * dy + (out[6] - out[2]) * (out[6] - out[2]));
    const float low = fov * 0.5f - asinf(dl > 1.f ? (std::max)(-1.f, (std::min)(1.f, dy / dl)) : 0.f);   // how far the bottom edge of the picture looks down
    if (low > 0.02f) n = (std::min)(n, 0.75f * (out[1] - footY) / sinf((std::min)(low, 1.57f)) * cosf(fov * 0.5f));   // never cut the ground away
    if (!(n > n0)) return;
    const float a = n / (f - n), b = n * f / (f - n);
    out[0xb0 / 4 + 10] = a; out[0xb0 / 4 + 14] = b; out[0x130 / 4] = n;
    for (int r = 0; r < 4; r++) out[0xf0 / 4 + r * 4 + 2] = view[r * 4 + 2] * a + (r == 3 ? b : 0.f);
}
static volatile LONG g_camDump = 0;          // script "camdump": log the camera block once
static void DumpCamera(const char* tag, const float* out) {
    __try { for (int r = 0; r < 24; r++) Log("cam %s +%03x: %14.6g %14.6g %14.6g %14.6g", tag, r * 16, out[r * 4], out[r * 4 + 1], out[r * 4 + 2], out[r * 4 + 3]); } __except (EXCEPTION_EXECUTE_HANDLER) { Log("cam dump stopped"); }
}
static void SaveCamera(const float* out) {
    __try {
        const float* eye = out; const float* at = out + 4; const float* view = out + 12;
        float fx = at[0] - eye[0], fz = at[2] - eye[2], rx = view[0], rz = view[8];
        const float fl = sqrtf(fx * fx + fz * fz), rl = sqrtf(rx * rx + rz * rz);
        if (!(fl > 1e-3f) || !(rl > 1e-3f)) return;
        fx /= fl; fz /= fl; rx /= rl; rz /= rl;
        if (fabsf(fx * rx + fz * rz) > 0.2f) return;   // not a plausible camera
        g_camFwd[0] = fx; g_camFwd[1] = fz; g_camRight[0] = rx; g_camRight[1] = rz;
        g_camOk = 1;
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}

// ---------------------------------------------------------------- HUD parts (NOTES 46)
// exe+0x3f9afa8 = the action HUD. +0x20 = its aiming part (+0x68 lock-on mark, +0x70.. six anchor marks, +0xA0 / +0xA8 reticle, +0xB0 aim cursor, +0x60 the bars over Titans), +0x28 = its state part (+0x78 gas and blades).
// Widget: +0x14 state (1 closed, 2 opening, 4 open), +0x40 layout; layout +0x68 panes (0 = root), +0x88 id. Bit 0x40 at pane+0x104 = hidden; the game sets it itself on the root of every closed widget.
// While the player is a Titan the ODM parts and the bar over his own head are hidden. Everything else stays.
static const uintptr_t kRvaHud = 0x3f9afa8, kRvaBarsVt = 0x3b24e48; static volatile LONG g_hudHide = 1;
struct HudPart { uint8_t* w; uint8_t* pane; uint16_t id; bool on; };
static HudPart g_hud[40]; static int g_hudN = 0;
static volatile LONG g_hudTest = 0;            // script "hudid <layout, decimal>": also hides every widget of that layout, to find out which part of the screen it is. 0 = none. Tests only, see HudList
static bool IsHeap(uint64_t p) { return p > 0x10000000000ull && p < 0x7ff000000000ull && !(p & 7); }
static bool IsObj(uint64_t p) { if (!IsHeap(p)) return false; const uint64_t v = *(uint64_t*)p; return v >= g_base && v < g_base + 0x4400000; }      // the caller guards
static uint8_t* HudRoot(uint8_t* w, uint16_t* id) {       // the caller guards
    if (!IsObj((uint64_t)w)) return nullptr; const uint64_t L = *(uint64_t*)(w + 0x40); if (!IsHeap(L)) return nullptr;
    *id = *(uint16_t*)(L + 0x88); const uint64_t pa = *(uint64_t*)(L + 0x68); if (*id >= 1000 || !IsHeap(pa)) return nullptr;
    const uint64_t root = *(uint64_t*)pa; return IsObj(root) ? (uint8_t*)root : nullptr;
}
static void HudOff(uint64_t wp, bool odm) {
    __try {
        uint8_t* w = (uint8_t*)wp; uint16_t id = 0; uint8_t* r = HudRoot(w, &id); if (!r) return;
        if (odm && !(g_hudTest && id == g_hudTest) && id != 1 && id != 3 && id != 6 && id != 0x34 && id != 0x153 && id != 0x10a) return;
        int i = 0; while (i < g_hudN && g_hud[i].w != w) i++;
        if (i == g_hudN) { if (g_hudN == 40) return; g_hudN++; Log("hud: %s %x hidden", odm ? "ODM part" : "own bar", id); }
        g_hud[i] = { w, r, id, true }; *(uint32_t*)(r + 0x104) |= 0x40u;
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
static void HudSweep(bool all) {                          // what no longer has to be hidden is shown again, if the game has it open
    int k = 0; const int n0 = g_hudN;
    for (int i = 0; i < g_hudN; i++) {
        if (!all && g_hud[i].on) { g_hud[k++] = g_hud[i]; continue; }
        __try { uint16_t id = 0; uint8_t* r = HudRoot(g_hud[i].w, &id); if (r && r == g_hud[i].pane && id == g_hud[i].id && (*(uint32_t*)(g_hud[i].w + 0x14) & 6)) *(uint32_t*)(r + 0x104) &= ~0x40u; } __except (EXCEPTION_EXECUTE_HANDLER) {}
    }
    g_hudN = k; if (all && n0) Log("hud: %d parts are back", n0);
}
static void HudShow() { HudSweep(true); }
// Widgets below the mission's HUD object exe+0x3f9af98, looked up by their layout id (g_hudTest).
static uint8_t* g_hudClu[4] = {};
static bool HudIs(uint64_t wp, uint16_t want) { __try { uint16_t id = 0; return IsObj(wp) && HudRoot((uint8_t*)wp, &id) && id == want; } __except (EXCEPTION_EXECUTE_HANDLER) { return false; } }
static void ClusterScan() {
    static DWORD at = 0; bool ok = g_hudClu[0] != nullptr; for (int i = 0; i < 4; i++) if (g_hudClu[i] && !HudIs((uint64_t)g_hudClu[i], (uint16_t)g_hudTest)) ok = false;
    if (GetTickCount() - at < (ok ? 15000u : 2000u)) { if (!ok) memset(g_hudClu, 0, sizeof(g_hudClu)); return; } at = GetTickCount(); int n = 0; uint8_t* f[4] = {};
    __try {
        const uint64_t M = *(uint64_t*)(g_base + 0x3f9af98); if (!IsHeap(M)) return;
        for (int o = 0x10; o < 0x200; o += 8) { const uint64_t p = *(uint64_t*)(M + o); __try { if (!IsObj(p)) continue; for (int q = 0x10; q < 0x2400 && n < 4; q += 8) { const uint64_t w = *(uint64_t*)(p + q); if (!IsHeap(w) || !HudIs(w, (uint16_t)g_hudTest)) continue; bool have = false; for (int i = 0; i < n; i++) have |= f[i] == (uint8_t*)w; if (!have) f[n++] = (uint8_t*)w; } } __except (EXCEPTION_EXECUTE_HANDLER) {} }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    memcpy(g_hudClu, f, sizeof(f));
}
// Crash of 2026-12-09 22:26 (build 128, NOTES 49): the 2D command list that the HUD widgets draw into had grown to 75626 entries, nobody emptied it any more, and the game ran out of its own memory for it. Cause: layout 0x13 was hidden; 75626 / 1279 frames = 59 a frame, the normal amount, never emptied.
// widget +0x98 = drawer, drawer +8 = context, context +0x3e8 = the list (vtable exe+0x3ccd7d0), its entry count at +0x18. Guard: if it grows without being emptied, every hidden part is given back and stays visible.
// The map widgets (layout 0x25, below *(exe+0x3f9af98)+0xb0) draw into the same list. Normal: emptied every frame, at most about 70 entries.
static int64_t HudList() {
    static uint64_t ctx = 0; static DWORD at = 0;
    __try { if (ctx && IsHeap(ctx)) { const uint64_t v = *(uint64_t*)(ctx + 0x3e8); if (v == g_base + 0x3ccd7d0) return *(int64_t*)(ctx + 0x400); } } __except (EXCEPTION_EXECUTE_HANDLER) {}
    ctx = 0; if (GetTickCount() - at < 2000) return -1; at = GetTickCount();
    __try {
        const uint64_t M = *(uint64_t*)(g_base + 0x3f9af98); if (!IsHeap(M)) return -1; const uint64_t p = *(uint64_t*)(M + 0xb0); if (!IsObj(p)) return -1;
        for (int q = 0x10; q < 0x2400; q += 8) { const uint64_t w = *(uint64_t*)(p + q); if (!IsHeap(w) || !HudIs(w, 0x25)) continue; const uint64_t d = *(uint64_t*)(w + 0x98); if (!IsObj(d)) continue; const uint64_t c = *(uint64_t*)(d + 8); if (IsHeap(c) && *(uint64_t*)(c + 0x3e8) == g_base + 0x3ccd7d0) { ctx = c; return *(int64_t*)(c + 0x400); } }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    return -1;
}
static int64_t g_hudListMax = 0;
static void HudTick(uint8_t* titan) {                     // game thread, once per frame
    static bool bad = false; static DWORD at = 0; const int64_t n = HudList(); if (n > g_hudListMax) g_hudListMax = n;
    if (GetTickCount() - at > 5000 && g_hudN) { at = GetTickCount(); Log("hud: 2D list now %lld, most %lld entries", (long long)n, (long long)g_hudListMax); }
    if (!bad && n > 3000) { bad = true; g_hudTest = 0; Log("hud: GUARD - the 2D list has %lld entries and is not being emptied; every hidden part is given back", (long long)n); }
    if (bad) titan = nullptr;
    if (!titan || !g_hudHide) { if (g_hudN) HudShow(); return; }
    for (int i = 0; i < g_hudN; i++) g_hud[i].on = false;
    __try {
        const uint64_t H = *(uint64_t*)(g_base + kRvaHud);
        if (IsHeap(H)) {
            const uint64_t A = *(uint64_t*)(H + 0x20), B = *(uint64_t*)(H + 0x28);
            if (IsObj(A)) {
                for (int o = 0x68; o <= 0xb0; o += 8) HudOff(*(uint64_t*)(A + o), true);
                const uint64_t C = *(uint64_t*)(A + 0x60); uint8_t* ctl = *(uint8_t**)(titan + 0xb00); const uint64_t hp = ctl ? *(uint64_t*)(ctl + 0x10) : 0;
                if (IsHeap(C) && *(uint64_t*)C == g_base + kRvaBarsVt && IsHeap(hp)) {
                    const uint64_t h = *(uint64_t*)hp;
                    if ((uint32_t)h) for (int i = 0; i < 23; i++) { const uint64_t w = *(uint64_t*)(C + 0x1a0 + i * 8); if (IsObj(w) && (*(uint64_t*)(w + 0x680) == h || *(uint64_t*)(w + 0x6c4) == h)) HudOff(w, false); }
                }
            }
            if (IsObj(B)) HudOff(*(uint64_t*)(B + 0x78), true);
        }
        if (g_hudTest) { ClusterScan(); for (int i = 0; i < 4; i++) if (g_hudClu[i]) HudOff((uint64_t)g_hudClu[i], true); }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    HudSweep(false);
}

#include "scene.inc"
#include "queue.inc"
#include "pose.inc"
static void* CameraGetHook(void* self, int index, float* out) {
    void* result = g_cameraGet(self, index, out); ArmAt(2);
    if (index == 0 && out && *(void**)((uint8_t*)self + 0xd0)) {
        SaveCamera(out);
        const bool dump = InterlockedExchange(&g_camDump, 0) != 0;
        if (dump) DumpCamera("game", out);
        if (g_traceCap && g_follow) TraceAt('D', g_follow);
        float game[0x140 / 4]; if (g_scene) memcpy(game, out, sizeof(game));
        if (g_follow) FollowView(out);
        if (g_scene) SceneView(game, out);
        HudTick((uint8_t*)g_follow);
        if (g_anchorChar) Project(out);
        if (dump && g_follow) DumpCamera("follow", out);
    }
    return result;
}

static bool SetSlot(uintptr_t slot, uintptr_t value) {
    DWORD old = 0;
    if (!VirtualProtect((void*)slot, 8, PAGE_READWRITE, &old)) return false;
    InterlockedExchangePointer((void* volatile*)slot, (void*)value);
    VirtualProtect((void*)slot, 8, old, &old);
    return true;
}

static void InstallCameraHook() {
    uintptr_t slot = g_base + kRvaCameraSlot;
    if (*(uintptr_t*)slot != g_base + kRvaCameraGet) {
        Log("camera hook NOT installed: unexpected value in the camera slot");
        return;
    }
    g_cameraGet = (CameraGetFn)(g_base + kRvaCameraGet);
    if (SetSlot(slot, (uintptr_t)&CameraGetHook)) Log("camera hook installed");
}

static void RemoveCameraHook() {
    g_follow = nullptr; HudShow();
    if (g_cameraGet) SetSlot(g_base + kRvaCameraSlot, g_base + kRvaCameraGet);
}

// ---------------------------------------------------------------- spawning

// A spawn is requested from the worker thread but carried out inside the game's own
// once-per-frame spawner tick, the same place the game creates Titans itself.
static volatile LONG g_spawnState = 0;        // 0 idle, 1 requested, 2 done
static void*    g_spawnPool = nullptr;        // the pool the player belongs to; must match the tick's
static uint16_t g_spawnType = 0;
// The game loads these with aligned 16-byte moves, so they must be 16-byte aligned.
__declspec(align(16)) static float g_spawnPos[4];
__declspec(align(16)) static float g_spawnFace[4];
static const char* g_spawnWhy = "";

static volatile int g_stage = 0;
static DWORD     g_excCode = 0;
static uintptr_t g_excAddr = 0, g_excInfo[2] = { 0, 0 };

static int SpawnFilter(EXCEPTION_POINTERS* ep) {
    const EXCEPTION_RECORD* r = ep->ExceptionRecord;
    g_excCode = r->ExceptionCode;
    g_excAddr = (uintptr_t)r->ExceptionAddress;
    g_excInfo[0] = r->NumberParameters > 0 ? (uintptr_t)r->ExceptionInformation[0] : 0;
    g_excInfo[1] = r->NumberParameters > 1 ? (uintptr_t)r->ExceptionInformation[1] : 0;
    return EXCEPTION_EXECUTE_HANDLER;
}

// spawn.txt third number = a Titan group (1..499): written into the type row's group field (+0x08) before the spawn. The game picks the shared
// motion bank by that group (NOTES section 30): group 0 = the human Scout bank (wrong pose on a Titan), 24 = no bank (T-pose), 101 = ordinary Titans.
// The row stays patched afterwards: the game reads the group live from the table on every call (FUN_142af0f00), restoring it would change a live bank.
static volatile int g_spawnGroup = 0;
static float g_spawnGapM = 18.f;
static uint16_t SetTypeGroup(uint16_t type, uint16_t group);   // defined with the other table helpers below
static uint16_t TypeGroup(uint16_t type);

static void DoSpawn(void* pool) {
    g_spawned = nullptr;
    g_stage = 0;
    g_excCode = 0;
    if (pool != g_spawnPool) { g_spawnWhy = "the spawner's pool is not the player's pool"; return; }
    __try {
        g_stage = 1;
        uint8_t* c = ((AllocFn)(g_base + kRvaAlloc))(pool, 1);
        if (!c) { g_spawnWhy = "no free character slot"; return; }
        g_spawned = c;
        g_stage = 2;
        // The same fields the game's wave spawner writes before it applies the type.
        *(uint64_t*)(c + 0x90) = 0;
        *(uint32_t*)(c + 0xb8) = 0;
        *(uint16_t*)(c + 0x20b) = 0x301;       // team 1 (Titans)
        *(uint8_t*)(c + 0x56) = 8;
        *(uint8_t*)(c + 0x5b) = 0xff;
        *(uint16_t*)(c + 0x50) = 0;
        *(uint8_t*)(c + 0x58) = 0xff;
        memcpy(c, g_spawnPos, 16);
        g_stage = 3;
        if (g_spawnGroup) SetTypeGroup(g_spawnType, (uint16_t)g_spawnGroup);
        ((SetTypeFn)(g_base + kRvaSetType))(c, g_spawnType, 0, 0);
        g_stage = 4;
        *(uint32_t*)(c + 0xb8) |= 0x1000;
        *(uint64_t*)(c + 0x90) |= 1;
        ((FinishFn)(g_base + kRvaFinish))(c, 0xffff, 0, 0, g_spawnPos, g_spawnFace);
        g_stage = 5;
        g_spawnWhy = "ok";
    } __except (SpawnFilter(GetExceptionInformation())) {
        g_spawnWhy = "the game faulted while creating the character";
    }
}

// ---------------------------------------------------------------- profile preload
//
// A mission can only keep characters whose profile it has registered AND loaded (see NOTES section 13/14).
// This asks the game's own preload for a type's profile, then runs the game's blocking resolve, on the game thread.
static const uintptr_t kRvaDb           = 0x3f675d8;  // pointer to the game database
static const uintptr_t kRvaTypeTableIdx = 0x3f2388c;  // table number of the type table
static const uintptr_t kRvaPreType      = 0x33b6590;  // FUN_1433b6590(type, gear, x): the game's "preload one character type"
static const uintptr_t kRvaRegister     = 0x2b05b00;  // FUN_142b05b00(manager, profile, variant, 0): add a profile to the map
static const uintptr_t kRvaResolve      = 0x2b058a0;  // FUN_142b058a0(manager, 1): load everything that is queued
typedef uint64_t (*PreTypeFn)(uint16_t type, uint16_t gear, uint8_t x);
typedef void (*RegisterFn)(void* manager, uint16_t profile, uint8_t variant, void* x);
typedef uint64_t (*ResolveFn)(void* manager, char flag);

static volatile LONG g_preState = 0;                  // 0 idle, 1 requested, 3 running, 2 done
static uint16_t g_preType = 0;
static volatile int g_preStage = 0;
static const char* g_preWhy = "";
static DWORD g_preExc = 0;
static uintptr_t g_preExcAddr = 0;

static uint8_t* DbPtr() { return *(uint8_t**)(g_base + kRvaDb); }
static uint8_t* Manager() { uint8_t* db = DbPtr(); return db ? *(uint8_t**)(db + 0x9a0) : nullptr; }

// Group of a character type (type table entry +0x08), or 0xFFFF.
static uint16_t TypeGroup(uint16_t type) {
    __try {
        uint8_t* db = DbPtr();
        uint32_t ti = *(uint32_t*)(g_base + kRvaTypeTableIdx);
        uint8_t* tbl = *(uint8_t**)(db + 0xa40 + (uintptr_t)ti * 8);
        uint64_t count = *(uint64_t*)(tbl + 0x10);
        uint8_t* data = *(uint8_t**)(tbl + 0x20);
        if (!data || type >= count) return 0xffff;
        return *(uint16_t*)(data + (uintptr_t)type * 0x24 + 0x08);
    } __except (EXCEPTION_EXECUTE_HANDLER) { return 0xffff; }
}

// Writes a new group into a type row; returns the old one (0xFFFF if the row could not be reached).
static uint8_t* TableRow(uintptr_t idxRva, uint32_t row, uint32_t width) { uint8_t* t = *(uint8_t**)(DbPtr() + 0xa40 + (uintptr_t)*(uint16_t*)(g_base + idxRva) * 8); uint8_t* d = *(uint8_t**)(t + 0x20); return d && row < *(uint64_t*)(t + 0x10) ? d + (uintptr_t)row * width : nullptr; }
// Falco's Jaw Titan (NOTES 61): model 204 (M1016_Falco_Titan) is in profile 415, which only the type 880 of a cutscene uses (hp 0, group 210). The same way as the fury: type 898 (a Jaw Titan: body 871, group 32, hp 600)
// gets that profile, and the profile gets the ordinary Jaw's data (410) except for the body. Found with the model-table chain of NOTES 21; NOT SEEN IN THE GAME YET.
static const uint16_t kTypeFalco = 898, kProfFalco = 415, kProfJaw = 410, kModelFalco = 204;
static void FalcoRows() {
    uint8_t *ty = TableRow(kRvaTypeTableIdx, kTypeFalco, 0x24), *to = TableRow(0x3f23234, kProfFalco, 0x78), *from = TableRow(0x3f23234, kProfJaw, 0x78); if (!ty || !to || !from) return;
    if (*(uint16_t*)(to + 0x66) != kModelFalco || *(uint16_t*)(ty + 0x0a) == kProfFalco) return; memcpy(to, from, 0x78); *(uint16_t*)(to + 0x66) = kModelFalco; *(uint16_t*)(ty + 0x0a) = kProfFalco; Log("falco: type %u now uses profile %u (the Jaw's data, model %u)", (unsigned)kTypeFalco, (unsigned)kProfFalco, (unsigned)kModelFalco);
}
// Armin's Colossus (770) and the giant Eren (775) come from cutscenes: their type rows name NO sound bank (+10h = 0xFFFF), so no footstep or body sound plays for them. They take the Colossus's (type 700) sound fields: +0Eh voice,
// +10h bank of the body sounds, +12h (all three alike in the five other shifters' rows, one per shifter). NOT HEARD YET (NOTES 63).
static void ColossusSoundRows(uint16_t type) {
    if (type != 770 && type != 775) return; uint8_t *to = TableRow(kRvaTypeTableIdx, type, 0x24), *from = TableRow(kRvaTypeTableIdx, 700, 0x24); if (!to || !from || *(uint16_t*)(from + 0x10) == 0xffff) return;
    if (*(uint16_t*)(to + 0x10) == *(uint16_t*)(from + 0x10) && *(uint16_t*)(to + 0x0e) == *(uint16_t*)(from + 0x0e)) return;
    Log("sound rows: type %u had voice %u / body bank %u / %u, now the Colossus's %u / %u / %u", (unsigned)type, (unsigned)*(uint16_t*)(to + 0x0e), (unsigned)*(uint16_t*)(to + 0x10), (unsigned)*(uint16_t*)(to + 0x12), (unsigned)*(uint16_t*)(from + 0x0e), (unsigned)*(uint16_t*)(from + 0x10), (unsigned)*(uint16_t*)(from + 0x12));
    memcpy(to + 0x0e, from + 0x0e, 6);
}
// Other holders of the War Hammer (variants.inc, base 780: the Predecessor 891). Reported: their weapons lie on the ground instead of being in the hands. The game decides what a War Hammer is by the type row's +17h byte
// (-> character +55h): only the kinds 24h, 1Bh, 2Ch have a new weapon written into the owner's list of held weapons (FUN_142ae7090), and 1Bh / 2Ch (FUN_142b0deb0) or 24h / 1Bh / 2Ah / 2Ch (motion condition 46h) pass its
// "is War Hammer" tests. So the variant takes the War Hammer's byte. Both rows are logged once: if the bytes were already alike the cause is elsewhere. NOT SEEN IN THE GAME YET (NOTES 72).
static void LogTypeRow(unsigned type, const uint8_t* r) {
    char s[0x24 * 3 + 1] = ""; for (int i = 0; i < 0x24; i++) _snprintf_s(s + i * 3, sizeof(s) - i * 3, _TRUNCATE, "%02x ", r[i]);
    Log("type row %u: %s", type, s);
}
static void WarHammerRows(uint16_t type) {
    if (type == 780 || BaseOf(type) != 780) return; uint8_t *to = TableRow(kRvaTypeTableIdx, type, 0x24), *from = TableRow(kRvaTypeTableIdx, 780, 0x24); if (!to || !from) return;
    static uint16_t said = 0; if (said != type) { said = type; LogTypeRow(780, from); LogTypeRow(type, to); }
    const uint8_t k = from[0x17]; if (to[0x17] == k || (k != 0x24 && k != 0x1b && k != 0x2c)) return;
    Log("war hammer rows: type %u had kind %u, now the War Hammer's %u", (unsigned)type, (unsigned)to[0x17], (unsigned)k); to[0x17] = k;
}
static uint16_t SetTypeGroup(uint16_t type, uint16_t group) {
    __try {
        if (type == kTypeFalco) FalcoRows(); ColossusSoundRows(type); WarHammerRows(type);
        uint8_t* db = DbPtr();
        uint32_t ti = *(uint32_t*)(g_base + kRvaTypeTableIdx);
        uint8_t* tbl = *(uint8_t**)(db + 0xa40 + (uintptr_t)ti * 8);
        uint64_t count = *(uint64_t*)(tbl + 0x10);
        uint8_t* data = *(uint8_t**)(tbl + 0x20);
        if (!data || type >= count) return 0xffff;
        uint16_t* p = (uint16_t*)(data + (uintptr_t)type * 0x24 + 0x08);
        uint16_t old = *p;
        *p = group;
        return old;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return 0xffff; }
}

// Profile id of a character type (type table entry +0x0A), or 0xFFFF.
static uint16_t ProfileOfType(uint16_t type) {
    __try {
        if (type == kTypeFalco) FalcoRows(); ColossusSoundRows(type); WarHammerRows(type);      // every way to the profile of Falco's type (preload, spawn) finds the rows ready
        uint8_t* db = DbPtr();
        uint32_t ti = *(uint32_t*)(g_base + kRvaTypeTableIdx);
        uint8_t* tbl = *(uint8_t**)(db + 0xa40 + (uintptr_t)ti * 8);
        uint64_t count = *(uint64_t*)(tbl + 0x10);
        uint8_t* data = *(uint8_t**)(tbl + 0x20);
        if (!data || type >= count) return 0xffff;
        return *(uint16_t*)(data + (uintptr_t)type * 0x24 + 0x0a);
    } __except (EXCEPTION_EXECUTE_HANDLER) { return 0xffff; }
}

struct Entry { bool found; uint8_t loaded; int refs; uint8_t* value; };

// The game's own lookup (FUN_142b021f0), but it also tells registered-and-not-loaded from not registered.
static Entry FindEntry(uint8_t* set, uint32_t key) {
    Entry e = { false, 0, 0, nullptr };
    __try {
        uint64_t h = 0xcbf29ce484222325ull;
        for (int i = 0; i < 4; i++) h = (h ^ ((key >> (8 * i)) & 0xff)) * 0x100000001b3ull;
        uint64_t* bucket = (uint64_t*)(*(uint8_t**)(set + 0x18) + (h & *(uint64_t*)(set + 0x30)) * 0x10);
        uint64_t sentinel = *(uint64_t*)(set + 8);
        uint64_t node = bucket[1];
        if (node == sentinel) return e;
        while (*(uint32_t*)(node + 0x10) != key) {
            if (node == bucket[0]) return e;
            node = *(uint64_t*)(node + 8);
        }
        uint8_t* value = *(uint8_t**)(node + 0x18);
        e.found = true;
        e.value = value;
        e.loaded = *(value + 0x22);
        e.refs = *(int*)(value + 0x14);
    } __except (EXCEPTION_EXECUTE_HANDLER) { e.found = false; }
    return e;
}

static void LogRegistry(const char* when, uint8_t* rm, uint16_t profile) {
    __try {
        uint8_t* set = *(uint8_t**)(rm + 0x1b0);
        Entry e = FindEntry(set, profile);
        Log("  %s: profile %u %s (loaded flag %u, refs %d); %llu profiles registered; manager +0xac %.2f +0xb0 %.2f +0xb4 0x%02x",
            when, profile, e.found ? "REGISTERED" : "not registered", e.loaded, e.refs,
            (unsigned long long)*(uint64_t*)(set + 0x10), *(float*)(rm + 0xac), *(float*)(rm + 0xb0), *(uint8_t*)(rm + 0xb4));
        char line[1500]; int n = 0;
        uint8_t* head = *(uint8_t**)(set + 8);
        int guard = 0;
        for (uint8_t* node = *(uint8_t**)head; node != head && guard < 200; node = *(uint8_t**)node, guard++) {
            uint8_t* value = *(uint8_t**)(node + 0x18);
            n += snprintf(line + n, sizeof(line) - n, " %u%s", *(uint32_t*)(node + 0x10), *(value + 0x22) ? "" : "(!)");
            if (n > (int)sizeof(line) - 24) break;
        }
        Log("  %s: registered ids (!) = not loaded yet:%s", when, line);
    } __except (EXCEPTION_EXECUTE_HANDLER) { Log("  %s: fault reading the resource manager", when); }
}

static int PreFilter(EXCEPTION_POINTERS* ep) {
    g_preExc = ep->ExceptionRecord->ExceptionCode;
    g_preExcAddr = (uintptr_t)ep->ExceptionRecord->ExceptionAddress;
    return EXCEPTION_EXECUTE_HANDLER;
}

static uint16_t g_preProfile = 0xffff;

static void DoPreload() {
    g_preStage = 0; g_preExc = 0;
    __try {
        g_preStage = 1;
        uint8_t* rm = Manager();
        if (!rm) { g_preWhy = "no resource manager (not inside a mission?)"; return; }
        g_preProfile = ProfileOfType(g_preType);
        if (g_preProfile >= 0x83d) { g_preWhy = "this type has no profile"; return; }
        const float oldB0 = *(float*)(rm + 0xb0);   // the resolve changes this; put it back afterwards
        g_preStage = 2;
        ((PreTypeFn)(g_base + kRvaPreType))(g_preType, 0xffff, 0xff);   // model loads + the type's own extras
        g_preStage = 3;
        ((RegisterFn)(g_base + kRvaRegister))(rm, g_preProfile, 0xff, nullptr);  // the profile itself
        g_preStage = 4;
        ((ResolveFn)(g_base + kRvaResolve))(rm, 1);
        g_preStage = 5;
        *(float*)(rm + 0xb0) = oldB0;
        g_preWhy = "ok";
    } __except (PreFilter(GetExceptionInformation())) {
        g_preWhy = "the game faulted during the preload";
    }
}

// ---------------------------------------------------------------- asynchronous preload (no blocking resolve)
//
// NOTES section 22. The blocking resolve spins the model loader's pump on the game thread, and a pending model only
// finishes after a render-side readiness check that probably needs the game thread to run frames, so a Titan mesh
// never finishes inside it (section 19). This path only REQUESTS the loads (the game's own per-type preload and the
// profile registration, both asynchronous) and returns to the game loop. The worker thread then watches the model
// loader; once every model of the profile and of its linked profiles is loaded (state 2) the game thread marks
// those profiles loaded (registry value +0x22 = 1), which is what the resolver does for a finished model.
static const uintptr_t kRvaProfileTableIdx = 0x3f23234;   // table number of the profile table (0x78 B rows)

static volatile LONG g_apState = 0;     // 0 idle, 1 requested, 3 running on the game thread, 2 done
static volatile LONG g_markState = 0;   // same, for marking the profiles loaded
static uint16_t g_apType = 0;
static volatile int g_apStage = 0;
static const char* g_apWhy = "";
static DWORD g_apExc = 0;
static uintptr_t g_apExcAddr = 0;
static uint16_t g_apIds[8];             // the profile of the type and the profiles linked to it
static int g_apIdN = 0;
static volatile int g_markCount = 0;

static int ApFilter(EXCEPTION_POINTERS* ep) {
    g_apExc = ep->ExceptionRecord->ExceptionCode;
    g_apExcAddr = (uintptr_t)ep->ExceptionRecord->ExceptionAddress;
    return EXCEPTION_EXECUTE_HANDLER;
}

// Row of the profile table (0x78 bytes), or nullptr.
static uint8_t* ProfileRow(uint16_t p) {
    __try {
        uint8_t* db = DbPtr();
        uint32_t ti = *(uint32_t*)(g_base + kRvaProfileTableIdx);
        uint8_t* tbl = *(uint8_t**)(db + 0xa40 + (uintptr_t)ti * 8);
        uint64_t count = *(uint64_t*)(tbl + 0x10);
        uint8_t* data = *(uint8_t**)(tbl + 0x20);
        if (!data || p >= count) return nullptr;
        return data + (uintptr_t)p * 0x78;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return nullptr; }
}

// The profile and the profiles linked to it (row +0x54..+0x5B, four u16), one level at a time, at most 8.
static void BuildIdSet(uint16_t profile) {
    g_apIdN = 0;
    g_apIds[g_apIdN++] = profile;
    for (int i = 0; i < g_apIdN; i++) {
        uint8_t* row = ProfileRow(g_apIds[i]);
        if (!row) continue;
        for (int k = 0; k < 4; k++) {
            uint16_t l = *(uint16_t*)(row + 0x54 + k * 2);
            if (l >= 0x83d) continue;
            bool have = false;
            for (int j = 0; j < g_apIdN; j++) have |= g_apIds[j] == l;
            if (!have && g_apIdN < 8) g_apIds[g_apIdN++] = l;
        }
    }
}

// Model id of a profile (row +0x66), if it names a model.
static bool ModelOf(uint16_t profile, uint16_t* model) {
    uint8_t* row = ProfileRow(profile);
    if (!row) return false;
    uint16_t m = *(uint16_t*)(row + 0x66);
    if (m >= 0x4c6) return false;
    *model = m;
    return true;
}

// Reads the model loader's entry for a model id without taking its lock: state 0 idle, 1 loading, 2 loaded.
static bool LoaderEntry(uint16_t model, int* state, bool* hasResult, bool* hasFuture) {
    __try {
        uint8_t* loader = *(uint8_t**)(DbPtr() + 0x908);
        if (!loader) return false;
        uint8_t* tbl = *(uint8_t**)(loader + 0x40);
        if (!tbl) return false;
        uint8_t* e = tbl + (uintptr_t)model * 0x20;
        *hasResult = *(uint64_t*)e != 0;
        *state = *(int*)(e + 8);
        *hasFuture = *(uint64_t*)(e + 0x10) != 0;
        return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}

// ---- animation sets (loader gm+0x940, 0x15 entries, selected by profile row +0x6E). NOTES section 23.
// The blocking resolve's profile pass requests these; the async path has to do it itself. Same loader family as the
// model loader: entries of 0x20 bytes at *(loader+0x40) (+8 state: 0 idle/failed, 1 loading, 2 loaded), refcounts at
// *(loader+0x50) (8 B per id), refcount lock at loader+0x48. FUN_1405ef660 queues one load (it takes the loader's own
// lock); FUN_140116a00 is its pump (non-blocking; completes entries whose future has finished).
static const uintptr_t kRvaAnimRequest = 0x5ef660;   // FUN_1405ef660(loader, id, descriptor, 0)
static const uintptr_t kRvaAnimPump    = 0x116a00;   // FUN_140116a00(loader)
static const uintptr_t kRvaKeyDescVt   = 0x3b1aa80;  // vtable of the small "key" descriptor object (id byte at +8)
typedef void (*AnimRequestFn)(void* loader, uint32_t id, void* desc, void* extra);
typedef uint64_t (*AnimPumpFn)(void* loader);

static volatile LONG g_animPump = 0;    // 1: the spawner tick pumps the animation loader once per frame

static uint8_t* AnimLoader() { uint8_t* db = DbPtr(); return db ? *(uint8_t**)(db + 0x940) : nullptr; }

// Animation set id of a profile (row +0x6E, 0 when out of range, as the resolver does).
static uint8_t AnimOf(uint16_t profile) {
    uint8_t* row = ProfileRow(profile);
    if (!row) return 0;
    uint8_t a = *(row + 0x6e);
    return a < 0x15 ? a : 0;
}

static bool AnimEntry(uint8_t id, int* state, bool* hasResult, int* refs) {
    __try {
        uint8_t* loader = AnimLoader();
        if (!loader) return false;
        uint8_t* tbl = *(uint8_t**)(loader + 0x40);
        uint8_t* rc = *(uint8_t**)(loader + 0x50);
        if (!tbl || !rc || id >= 0x15) return false;
        *hasResult = *(uint64_t*)(tbl + (uintptr_t)id * 0x20) != 0;
        *state = *(int*)(tbl + (uintptr_t)id * 0x20 + 8);
        *refs = *(int*)(rc + (uintptr_t)id * 8);
        return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}

// Game thread. Like the resolver: take the refcount lock, queue the load when nobody holds the set, count a user.
// Gives up (without queuing) if the lock cannot be had quickly; the lock is never left held.
static bool RequestAnimSet(uint8_t id) {
    uint8_t* loader = AnimLoader();
    if (!loader || id >= 0x15) return false;
    volatile LONG* lock = (volatile LONG*)(loader + 0x48);
    bool got = false;
    for (int i = 0; i < 200000 && !got; i++) got = InterlockedCompareExchange(lock, (LONG)0x80000000, 0) == 0;
    if (!got) return false;
    bool ok = true;
    __try {
        int* refs = (int*)(*(uint8_t**)(loader + 0x50) + (uintptr_t)id * 8);
        if (*refs == 0) {
            struct { void* vt; uint8_t id; uint8_t pad[7]; } desc = { (void*)(g_base + kRvaKeyDescVt), id, {} };
            ((AnimRequestFn)(g_base + kRvaAnimRequest))(loader, id, &desc, nullptr);
        }
        *refs += 1;
    } __except (ApFilter(GetExceptionInformation())) { ok = false; }
    InterlockedExchange(lock, 0);
    return ok;
}

// Game thread, inside the spawner tick. Requests only; never waits.
static void DoAsyncPreload() {
    g_apStage = 0; g_apExc = 0;
    __try {
        g_apStage = 1;
        uint8_t* rm = Manager();
        if (!rm) { g_apWhy = "no resource manager (not inside a mission?)"; return; }
        uint16_t profile = ProfileOfType(g_apType);
        if (profile >= 0x83d) { g_apWhy = "this type has no profile"; return; }
        g_apStage = 2;
        ((PreTypeFn)(g_base + kRvaPreType))(g_apType, 0xffff, 0xff);              // model requests, linked profiles, extras
        g_apStage = 3;
        ((RegisterFn)(g_base + kRvaRegister))(rm, profile, 0xff, nullptr);        // the profile itself
        g_apStage = 4;
        BuildIdSet(profile);                                                      // the preload may have linked more profiles
        for (int i = 0; i < g_apIdN; i++) {                                       // animation sets, once per distinct id
            uint8_t a = AnimOf(g_apIds[i]);
            bool seen = false;
            for (int j = 0; j < i; j++) seen |= AnimOf(g_apIds[j]) == a;
            if (!seen && !RequestAnimSet(a)) { g_apWhy = "could not request an animation set"; return; }
        }
        g_apStage = 5;
        g_apWhy = "ok";
    } __except (ApFilter(GetExceptionInformation())) {
        g_apWhy = "the game faulted during the async preload";
    }
}

// Game thread. Sets (1) or clears (0) the loaded flag of every registered profile in the set.
static volatile int g_markValue = 1;
static void DoMarkLoaded() {
    g_markCount = 0;
    __try {
        uint8_t* rm = Manager();
        if (!rm) return;
        uint8_t* set = *(uint8_t**)(rm + 0x1b0);
        for (int i = 0; i < g_apIdN; i++) {
            Entry e = FindEntry(set, g_apIds[i]);
            if (e.found && e.value) { *(e.value + 0x22) = (uint8_t)g_markValue; g_markCount++; }
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) { g_markCount = -1; }
}

// ---- native load (NOTES 44): the game's own runtime recipe (FUN_1430554c0): FUN_1433b6590 (models), FUN_1433b6340 (motion bank of the type's group, profile, extras),
// then set bit 1 of the resource manager's state byte and wake its loader thread "CActionResourceLoadResource" (FUN_142b02030 -> the resolver, off the game thread).
static const uintptr_t kRvaFullPreload = 0x33b6340;    // FUN_1433b6340(type, gear, x, 1)
static const uintptr_t kRvaWakeLoader  = 0x1025d0;     // FUN_1401025d0(manager+0x338, 0)
static const uintptr_t kRvaBankMgr     = 0x40d2428;    // pointer to the motion-bank table: 0xA8 bytes per type group, +8 / +0x98 bank pointers
typedef uint64_t (*PreType4Fn)(uint16_t type, uint16_t gear, uint8_t x, char flag);
static volatile LONG g_natState = 0; static uint16_t g_natType = 0, g_natGroup = 0; static const char* g_natWhy = ""; static int g_natStage = 0;
static bool BankLoaded(int group) {
    __try { uint8_t* m = *(uint8_t**)(g_base + kRvaBankMgr); return m && group >= 0 && group < 500 && *(uint64_t*)(m + (uintptr_t)group * 0xa8 + 0x98) && *(uint64_t*)(m + (uintptr_t)group * 0xa8 + 8); }
    __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}
static void DoNativeLoad() {
    g_natStage = 0; g_apExc = 0;
    __try {
        uint8_t* rm = Manager();
        if (!rm) { g_natWhy = "no resource manager"; return; }
        const uint8_t st = *(rm + 0xb4);
        if (*(int*)(rm + 0xa8) == 4 || (st & 0x1a)) { g_natWhy = "the loader is busy"; return; }
        g_natStage = 1; SetTypeGroup(g_natType, g_natGroup);
        g_natStage = 2; ((PreType4Fn)(g_base + kRvaPreType))(g_natType, 0xffff, 0xff, 0);
        g_natStage = 3; ((PreType4Fn)(g_base + kRvaFullPreload))(g_natType, 0xffff, 0xff, 1);
        g_natStage = 4; *(rm + 0xb4) |= 2;
        ((void (*)(void*, void*))(g_base + kRvaWakeLoader))(rm + 0x338, nullptr);
        g_natStage = 5; g_natWhy = "ok";
    } __except (ApFilter(GetExceptionInformation())) { g_natWhy = "the game faulted"; }
}

static PoolTickFn g_poolTickOrig = nullptr;
static volatile LONG g_poolTicks = 0;                        // counts the pool hook's ticks: only while a battle is running, and not while the game is paused

// Which mode is running, and is it a battle? These are the values for which the game's own pool update takes its battle path (FUN_14294f370). The wave spawner
// only runs in mode 10, and only in missions that have waves, so a hook on it never ran in story missions such as Annie in the Forest of Giant Trees (NOTES 70).
static int GameMode() { __try { const uint8_t* g = *(uint8_t**)(g_base + kRvaGameState); return g ? g[0x18e70a] : -1; } __except (EXCEPTION_EXECUTE_HANDLER) { return -1; } }
static bool BattleMode(int m) {
    if (m >= 0 && m <= 50 && ((0x4010026001CC0ull >> m) & 1)) return true;       // 6 7 10 11 12 25 26 29 40 50
    if (m == 4 || m == 5 || m == 8 || m == 9 || m == 45) return true;
    if (m != 24) return false;
    __try { return (*(*(uint8_t**)(g_base + kRvaGameState) + 0x18c968) & 1) != 0; } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}

static volatile LONG g_transformed = 0; static volatile LONG g_sceneCut = 0; extern volatile LONG g_presentCalls; static void BlurTick(); static void ScTick(); static void SceneTick();
#include "eff.inc"
#include "snd.inc"
#include "blood.inc"
// ---- mission loader (development): the game's own "start mission N", FUN_14335be40. It writes the request headquarters reads (type 5, the mission's area from the mission table),
// so it must run on the game thread. Script op "mission <n>"; the table is DB+0xA40+[exe+0x3F23A8C]*8, 1000 records of 0x2E bytes, +0x1C = area (0x5F or more = no mission there).
static const uintptr_t kRvaMissionStart = 0x335be40;
static volatile LONG g_missionReq = -1;
static void MissionTick() {
    if (g_missionReq < 0) return;
    const LONG id = InterlockedExchange(&g_missionReq, -1); if (id < 0 || id >= 1000) return;
    static const uint8_t expect[8] = { 0x40, 0x53, 0x48, 0x83, 0xec, 0x20, 0xb8, 0xe7 };
    __try {
        if (memcmp((const void*)(g_base + kRvaMissionStart), expect, 8) != 0) { Log("mission: unexpected code at the start function, nothing done"); return; }
        // Only from headquarters (mode 12). Asked for during a battle the load has hung on the loading screen for good (from a button prompt of the last story battle), so no jump is made from anywhere else.
        if (GameMode() != 12) { Log("mission: not from here (game mode %d). Go back to headquarters first (pause menu > Abandon Mission), then ask again", GameMode()); return; }
        ((void(*)(uint16_t))(g_base + kRvaMissionStart))((uint16_t)id);
        Log("mission: asked the game for mission %ld (game mode %d)", id, GameMode());
    } __except (EXCEPTION_EXECUTE_HANDLER) { Log("mission: the game faulted starting %ld", id); }
}

static void PoolTickHook(void* pool) {
    if (kDevTools) MissionTick();
    const int mode = GameMode(); const bool battle = BattleMode(mode);
    { static int seen = -2; if (mode != seen) { seen = mode; Log("game mode %d (%s)", mode, battle ? "a battle: Titans can appear" : "no battle: Titans stay off"); } }
    { static int play = -2; if (mode != 14 && mode != play) {            // 14 is the pause menu: the mission goes on behind it
        const bool scene = mode >= 0 && (mode <= 3 || mode == 5 || mode == 27 || mode == 28 || (mode == 12 && play >= 0 && BattleMode(play)));      // loading, the screen before a mission, back at headquarters
        if (scene && g_transformed) InterlockedExchange(&g_sceneCut, 2); play = mode; } }
    if (!battle) { g_poolTickOrig(pool); return; }          // headquarters and menus: nothing is loaded or created there
    InterlockedIncrement(&g_poolTicks); g_gameTid = GetCurrentThreadId(); if (kDevTools && g_hangTest) { const LONG ms = InterlockedExchange(&g_hangTest, 0); Log("test: holding the game's step for %ld ms", ms); Sleep((DWORD)ms); } g_beatAt = GetTickCount(); g_noteStep = 1; EffTick(); g_noteStep = 2; SndTick(); g_noteStep = 3; BlurTick(); g_noteStep = 4; ScTick(); g_noteStep = 5; SceneTick(); g_noteStep = 0;
    if (g_natState == 1 && InterlockedCompareExchange(&g_natState, 3, 1) == 1) { g_noteStep = 6; DoNativeLoad(); g_noteStep = 0; InterlockedExchange(&g_natState, 2); }
    if (g_apState == 1 && InterlockedCompareExchange(&g_apState, 3, 1) == 1) {
        g_noteStep = 7; DoAsyncPreload(); g_noteStep = 0;
        InterlockedExchange(&g_apState, 2);
    }
    if (g_animPump) {                                   // finish animation-set loads whose futures are done (non-blocking)
        g_noteStep = 8;
        __try {
            uint8_t* loader = AnimLoader();
            if (loader) ((AnimPumpFn)(g_base + kRvaAnimPump))(loader);
        } __except (EXCEPTION_EXECUTE_HANDLER) { g_animPump = 0; }
        g_noteStep = 0;
    }
    if (g_markState == 1 && InterlockedCompareExchange(&g_markState, 3, 1) == 1) {
        DoMarkLoaded();
        InterlockedExchange(&g_markState, 2);
    }
    if (g_preState == 1 && InterlockedCompareExchange(&g_preState, 3, 1) == 1) {
        DoPreload();
        InterlockedExchange(&g_preState, 2);
    }
    if (g_spawnState == 1 && InterlockedCompareExchange(&g_spawnState, 3, 1) == 1) {
        DoSpawn(pool);
        InterlockedExchange(&g_spawnState, 2);
    }
    g_poolTickOrig(pool);
}

// ---------------------------------------------------------------- hooking

// A 5-byte jump only reaches +-2 GB, so go through a stub placed near the game.
static uint8_t* AllocNearPage() {
    SYSTEM_INFO si; GetSystemInfo(&si);
    uintptr_t step = si.dwAllocationGranularity;
    for (uintptr_t off = step; off < 0x70000000; off += step) {
        uint8_t* p = (uint8_t*)VirtualAlloc((void*)(g_base - off), 0x1000,
                                            MEM_RESERVE | MEM_COMMIT, PAGE_EXECUTE_READWRITE);
        if (p) return p;
    }
    return nullptr;
}

// ---------------------------------------------------------------- the two gates (NOTES 47)
// 1. FUN_142997ed0(controller) is the whole per-frame life of a character: aiming, lock-on, hooks, motion, falling. The game itself returns from its first line for a character it wants to rest (controller+0xb8
//    bit 56), but that word is rebuilt every frame, so a bit set from outside is gone before it is read. The stub returns at the same place for the Scout while the player is a Titan.
// 2. FUN_142a01b60(record, ctx) prepares the step of the frame: it scales the clip's own root motion so that a blow ends at the AI's target (record+0x408, distance at *(controller+0x300)+0xa8, FLT_MAX = no
//    target), and the step function adds a slide (+0x3fc), a timed turn (+0x3f8), a pull towards a victim (+0x588) and a braking factor (+0x440). For the driven form all of that is switched off: what is left
//    is the animation's own root motion, one to one.
// 3. FUN_1431e69c0(view, preset, controller, ..) asks for another camera preset. The AI's attack clips carry such requests (a low camera that looks up from the victim); while the player drives the form they tore the
//    view away from the mouse. Requests that come from the driven form are dropped, the normal camera stays.
// 4. FUN_143410430(position): "does the player stand in one of the map's 50 no-go zones". FUN_14294d030 then starts a timer, fades out and puts him at a fixed point of the map (a Titan that sprints reaches such a
//    zone within seconds; that was the throw of 200 - 450 m). The stub answers "no".
static const uintptr_t kRvaCtlUpdate = 0x2997ed0, kRvaStepPrep = 0x2a01b60, kRvaCamPreset = 0x31e69c0, kRvaNoGo = 0x3410430;
static volatile LONG* g_zoneSlot = nullptr; static bool g_zoneHooked = false; static LONG64 g_zoneOrigQ = 0;
static uint8_t* volatile* g_camSlot = nullptr; static bool g_camHooked = false; static LONG64 g_camOrigQ = 0;
static uint8_t* volatile* g_sleepSlot = nullptr; static uint8_t* volatile* g_pureSlot = nullptr; static bool g_gateHooked = false, g_stepHooked = false; static LONG64 g_gateOrigQ = 0, g_stepOrigQ = 0;
static bool PatchJmp(uintptr_t site, uint8_t* to, LONG64* saved) {
    const int64_t rel = (int64_t)((uintptr_t)to - (site + 5)); if (rel > INT32_MAX || rel < INT32_MIN) return false;
    DWORD old = 0; if (!VirtualProtect((void*)site, 8, PAGE_EXECUTE_READWRITE, &old)) return false;
    *saved = *(volatile LONG64*)site; LONG64 v = *saved; uint8_t* b = (uint8_t*)&v; b[0] = 0xE9; const int32_t r = (int32_t)rel; memcpy(b + 1, &r, 4);
    InterlockedExchange64((volatile LONG64*)site, v); VirtualProtect((void*)site, 8, old, &old); FlushInstructionCache(GetCurrentProcess(), (void*)site, 8); return true;
}
static void UnpatchJmp(uintptr_t site, LONG64 saved) {
    DWORD old = 0; if (!VirtualProtect((void*)site, 8, PAGE_EXECUTE_READWRITE, &old)) return;
    InterlockedExchange64((volatile LONG64*)site, saved); VirtualProtect((void*)site, 8, old, &old); FlushInstructionCache(GetCurrentProcess(), (void*)site, 8);
}
static void BuildGateStub(uint8_t* at, const void* slot, uintptr_t back, const uint8_t* moved, int n) {
    uint8_t* p = at; const uint8_t a[] = { 0x48, 0xB8 }; memcpy(p, a, 2); p += 2; memcpy(p, &slot, 8); p += 8;      // mov rax,slot
    const uint8_t b[] = { 0x48, 0x3B, 0x08, 0x75, 0x01, 0xC3 }; memcpy(p, b, sizeof(b)); p += sizeof(b);                // cmp rcx,[rax] ; jne +1 ; ret
    memcpy(p, moved, n); p += n; const uint8_t j[6] = { 0xFF, 0x25, 0, 0, 0, 0 }; memcpy(p, j, 6); p += 6; memcpy(p, &back, 8);
}
static void BuildStepStub(uint8_t* at, const void* slot, uintptr_t back, const uint8_t* moved, int n) {
    uint8_t* p = at; const uint8_t a[] = { 0x48, 0xB8 }; memcpy(p, a, 2); p += 2; memcpy(p, &slot, 8); p += 8;      // mov rax,slot
    const uint8_t b[] = {
        0x48, 0x8B, 0x00,                                                       // mov rax,[rax]
        0x48, 0x3B, 0x42, 0x08,                                                 // cmp rax,[rdx+8]
        0x75, 0x3F,                                                             // jne done
        0xC7, 0x81, 0xFC, 0x03, 0x00, 0x00, 0, 0, 0, 0,                         // mov dword [rcx+3FCh],0
        0xC7, 0x81, 0xF8, 0x03, 0x00, 0x00, 0, 0, 0, 0,                         // mov dword [rcx+3F8h],0
        0xC7, 0x81, 0x40, 0x04, 0x00, 0x00, 0, 0, 0, 0,                         // mov dword [rcx+440h],0
        0x48, 0xC7, 0x81, 0x88, 0x05, 0x00, 0x00, 0, 0, 0, 0,                   // mov qword [rcx+588h],0
        0x48, 0x8B, 0x80, 0x00, 0x03, 0x00, 0x00,                               // mov rax,[rax+300h]
        0x48, 0x85, 0xC0, 0x74, 0x0A,                                           // test rax,rax ; je done
        0xC7, 0x80, 0xA8, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0x7F, 0x7F };           // mov dword [rax+0A8h],FLT_MAX
    memcpy(p, b, sizeof(b)); p += sizeof(b);
    memcpy(p, moved, n); p += n; const uint8_t j[6] = { 0xFF, 0x25, 0, 0, 0, 0 }; memcpy(p, j, 6); p += 6; memcpy(p, &back, 8);
}
static void BuildCamStub(uint8_t* at, const void* slot, uintptr_t back, const uint8_t* moved, int n) {
    uint8_t* p = at; const uint8_t a[] = { 0x48, 0xB8 }; memcpy(p, a, 2); p += 2; memcpy(p, &slot, 8); p += 8;      // mov rax,slot
    const uint8_t b[3] = { 0x4C, 0x3B, 0x00 }; memcpy(p, b, 3); p += 3;      // cmp r8,[rax]
    const uint8_t c[] = { 0x75, 0x0A, 0xF0, 0xFF, 0x40, 0x08, 0xB8, 0, 0, 0, 0, 0xC3 }; static_assert(sizeof(c) == 12, ""); memcpy(p, c, 12); p += 12;   // jne +10 ; lock inc dword [rax+8] ; mov eax,0 ; ret
    memcpy(p, moved, n); p += n; const uint8_t j[6] = { 0xFF, 0x25, 0, 0, 0, 0 }; memcpy(p, j, 6); p += 6; memcpy(p, &back, 8);
}
static void BuildZoneStub(uint8_t* at, const void* slot, uintptr_t back, const uint8_t* moved, int n) {
    uint8_t* p = at; const uint8_t a[] = { 0x48, 0xB8 }; memcpy(p, a, 2); p += 2; memcpy(p, &slot, 8); p += 8;      // mov rax,slot
    const uint8_t b[] = { 0x83, 0x38, 0x00, 0x74, 0x03, 0x31, 0xC0, 0xC3 }; memcpy(p, b, sizeof(b)); p += sizeof(b);    // cmp dword [rax],0 ; je +3 ; xor eax,eax ; ret
    memcpy(p, moved, n); p += n; const uint8_t j[6] = { 0xFF, 0x25, 0, 0, 0, 0 }; memcpy(p, j, 6); p += 6; memcpy(p, &back, 8);
}
// Every hit a character receives goes through FUN_142a729f0(record, {.., +8 the one who is hit}, blow, .., +30h out). While a blow is played the form stands on the Scouts' side; the foot colliders its own walk had
// put into the world a moment earlier still belonged to the other side, so the first step out of a walk into a blow "hit" the form itself and threw it into a stagger. Nothing the form or its Scout does reaches either of them.
struct HitSlot { uint8_t* volatile form; uint8_t* volatile scout; volatile LONG n, poise; LONG pad[10]; struct { uint64_t victim, attacker, row, dropped; } ring[32]; };
struct CarrySlot { uint8_t* volatile ctl; volatile LONG on, n; float v[4]; volatile LONG hold; volatile float mul; LONG pad[2]; };      // hold: write the speed every frame, not only on the first one
static const uintptr_t kRvaHit = 0x2a729f0, kRvaAttacker = 0x29b7a10, kRvaMove = 0x2a23b20;
static HitSlot* g_hit = nullptr; static CarrySlot* g_carry = nullptr; static bool g_hitHooked = false, g_moveHooked = false; static LONG64 g_hitOrigQ = 0, g_moveOrigQ = 0;
struct Asm {                                                 // small helper: bytes, 64-bit constants and short jumps to one common label
    uint8_t* p; uint8_t* fix[8]; int nf;
    void b(std::initializer_list<int> l) { for (int x : l) *p++ = (uint8_t)x; }
    void q(const void* v) { memcpy(p, &v, 8); p += 8; }
    void j(int op) { *p++ = 0x0F; *p++ = (uint8_t)op; fix[nf++] = p; p += 4; }          // jcc rel32 -> Orig()
    void orig(const uint8_t* moved, int n, uintptr_t back) { for (int i = 0; i < nf; i++) { const int32_t r = (int32_t)(p - (fix[i] + 4)); memcpy(fix[i], &r, 4); } memcpy(p, moved, n); p += n; b({ 0xFF, 0x25, 0, 0, 0, 0 }); memcpy(p, &back, 8); p += 8; }
};
static void BuildHitStub(uint8_t* at, HitSlot* sl, const void* who, uintptr_t back, const uint8_t* moved, int n) {
    Asm a = { at };
    a.b({ 0x4D, 0x85, 0xC0 }); a.j(0x84);                                  // test r8,r8 ; jz orig
    a.b({ 0x48, 0xB8 }); a.q(sl); a.b({ 0x4C, 0x8B, 0x52, 0x08 });         // mov rax,slot ; mov r10,[rdx+8]
    a.b({ 0x4D, 0x85, 0xD2 }); a.j(0x84);                                  // test r10,r10 ; jz orig
    a.b({ 0x4C, 0x3B, 0x10, 0x74, 0x0A, 0x4C, 0x3B, 0x50, 0x08 }); a.j(0x85);      // cmp r10,[rax] ; je +10 ; cmp r10,[rax+8] ; jne orig
    a.b({ 0x51, 0x52, 0x41, 0x50, 0x41, 0x51, 0x48, 0x83, 0xEC, 0x28, 0x4C, 0x89, 0xC1, 0x48, 0xB8 }); a.q(who); a.b({ 0xFF, 0xD0, 0x48, 0x83, 0xC4, 0x28, 0x41, 0x59, 0x41, 0x58, 0x5A, 0x59 });     // rax = who(blow), argument registers kept
    a.b({ 0x49, 0xBA }); a.q(sl); a.b({ 0x41, 0xBB, 1, 0, 0, 0, 0xF0, 0x45, 0x0F, 0xC1, 0x5A, 0x10, 0x41, 0x83, 0xE3, 0x1F, 0x41, 0xC1, 0xE3, 0x05, 0x4F, 0x8D, 0x5C, 0x1A, 0x40 });      // r10 = slot ; r11 = next ring entry
    a.b({ 0x49, 0x89, 0x43, 0x08, 0x48, 0x8B, 0x42, 0x08, 0x49, 0x89, 0x03, 0x49, 0x8B, 0x80, 0x08, 0x04, 0, 0, 0x49, 0x89, 0x43, 0x10, 0x49, 0xC7, 0x43, 0x18, 0, 0, 0, 0, 0x49, 0x8B, 0x43, 0x08 });   // attacker, victim, row, 0
    a.b({ 0x49, 0x3B, 0x02, 0x74, 0x1E, 0x49, 0x3B, 0x42, 0x08, 0x74, 0x18 });     // cmp rax,[r10] ; je drop ; cmp rax,[r10+8] ; je drop
    a.b({ 0x41, 0x83, 0x7A, 0x14, 0x00 }); a.j(0x84); a.b({ 0x48, 0x8B, 0x42, 0x08, 0x49, 0x3B, 0x02 }); a.j(0x85);      // cmp dword [r10+14h],0 ; je orig ; mov rax,[rdx+8] ; cmp rax,[r10] ; jne orig ; drop:  (poise: the form shrugs this one off)
    a.b({ 0x49, 0xC7, 0x43, 0x18, 1, 0, 0, 0, 0x48, 0x8B, 0x44, 0x24, 0x30, 0x48, 0x85, 0xC0, 0x74, 0x03, 0xC6, 0x00, 0x00, 0x0F, 0x57, 0xC0, 0xC3 });    // dropped = 1 ; *out = 0 ; return 0
    a.orig(moved, n, back);
}
// The walk and run loops are moved by the game from a carried speed (motion record +180h, cm per 1/60 s). In a start, stop, landing or attack clip the clip itself moves the body and the carried speed is zero, so every
// loop began at a standstill and needed half a second to get going again. On the first frame of a walk or run loop (movement 2 / 42h / 43h, +334h = time in this movement = 0) it now gets the speed the body really has.
static void BuildCarryStub(uint8_t* at, CarrySlot* sl, uintptr_t back, const uint8_t* moved, int n) {
    Asm a = { at };
    a.b({ 0x48, 0xB8 }); a.q(sl); a.b({ 0x4C, 0x8B, 0x52, 0x08, 0x4C, 0x3B, 0x10 }); a.j(0x85);       // mov rax,slot ; mov r10,[rdx+8] ; cmp r10,[rax] ; jne orig
    a.b({ 0x44, 0x8B, 0x50, 0x24, 0x45, 0x85, 0xD2, 0x74, 0x07, 0x44, 0x89, 0x91, 0x40, 0x03, 0, 0 });      // mov r10d,[rax+24h] ; test r10d,r10d ; je +7 ; mov [rcx+340h],r10d
    a.b({ 0x83, 0x78, 0x08, 0x00 }); a.j(0x84); a.b({ 0x83, 0xB9, 0x34, 0x03, 0, 0, 0, 0x74, 0x0A, 0x83, 0x78, 0x20, 0x00 }); a.j(0x84);      // cmp dword [rax+8],0 ; je orig ; cmp dword [rcx+334h],0 ; je +10 ; cmp dword [rax+20h],0 ; je orig
    a.b({ 0x44, 0x0F, 0xB7, 0x91, 0x28, 0x03, 0, 0, 0x41, 0x83, 0xFA, 0x02, 0x74, 0x0E, 0x41, 0x83, 0xEA, 0x42, 0x41, 0x83, 0xFA, 0x01 }); a.j(0x87);     // movzx r10d,word [rcx+328h] ; cmp 2 ; je +14 ; sub 42h ; cmp 1 ; ja orig
    a.b({ 0xF0, 0xFF, 0x40, 0x0C, 0x0F, 0x10, 0x40, 0x10, 0x0F, 0x11, 0x81, 0x80, 0x01, 0, 0 });         // lock inc dword [rax+0Ch] ; movups xmm0,[rax+10h] ; movups [rcx+180h],xmm0
    a.orig(moved, n, back);
}
// The invisible barriers: every map region carries hand drawn boundary lines per kind of unit (they keep the AI out of cliffs and corners). FUN_142a8b980(body component, ..) collects the ones near a character, the contact
// stage FUN_142a8df00 then pushes him back behind them. They are no geometry, no ray ever sees them. For the player's own characters the collector finds none.
struct WallSlot { uint8_t* volatile form; uint8_t* volatile scout; volatile LONG n; LONG pad[3]; };
static const uintptr_t kRvaWalls = 0x2a8b980; static WallSlot* g_wall = nullptr; static bool g_wallHooked = false; static LONG64 g_wallOrigQ = 0; static volatile LONG g_wallsOff = 1;      // script "walls 0|1": 1 = the game's barriers are back
// The second half: FUN_142a8be80(body component, position, ..) knows the ground every kind of unit may stand on and puts a character who left it back on his last position (at cliff edges that looks like an invisible wall).
// Its only caller ignores the result; for the player's characters it leaves the position alone.
static const uintptr_t kRvaArea = 0x2a8be80; static bool g_areaHooked = false; static LONG64 g_areaOrigQ = 0;
static void BuildWallStub(uint8_t* at, WallSlot* sl, uintptr_t back, const uint8_t* moved, int n, int ret = 0) {
    Asm a = { at };
    a.b({ 0x48, 0xB8 }); a.q(sl); a.b({ 0x48, 0x3B, 0x08, 0x74, 0x0A, 0x48, 0x3B, 0x48, 0x08 }); a.j(0x85);      // mov rax,slot ; cmp rcx,[rax] ; je +10 ; cmp rcx,[rax+8] ; jne orig
    a.b({ 0xF0, 0xFF, 0x40, 0x10 }); if (ret) a.b({ 0xB0, 0x01, 0xC3 }); else a.b({ 0x31, 0xC0, 0xC3 });         // lock inc dword [rax+10h] ; xor eax,eax (or mov al,1) ; ret
    a.orig(moved, n, back);
}
static uint8_t* volatile g_rootRec;
static void WallTick(uint8_t* ch, bool form) {               // ch = a character of the player
    if (form) { __try { uint8_t* ctl = *(uint8_t**)(ch + 0xb00); g_rootRec = ctl ? *(uint8_t**)(ctl + 0x2f8) : nullptr; } __except (EXCEPTION_EXECUTE_HANDLER) { g_rootRec = nullptr; } }
    if (!g_wall) return; __try { uint8_t* ctl = *(uint8_t**)(ch + 0xb00); uint8_t* k = ctl && g_wallsOff ? *(uint8_t**)(ctl + 0x360) : nullptr; if (form) g_wall->form = k; else g_wall->scout = k; } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
// Root motion (NOTES 48): FUN_1429fb340(record, step) samples the clip's root now and one step earlier; the step it looks back is dt * (+0x74, the playback speed the mod sets) * (+0x68, the clip's current speed, which already
// contains +0x74). So the body moved <playback speed> times as far as the drawn figure, which fell behind and jumped up to 12 m to the body at the next change of state. While the function runs, +0x68 is the clip's own speed.
typedef void (*RootFn)(uint8_t* rec, float* step);
static const uintptr_t kRvaRoot = 0x29fb340; static bool g_rootHooked = false; static LONG64 g_rootOrigQ = 0; static RootFn g_rootOrig = nullptr; static volatile LONG g_rootOn = 1, g_rootN = 0;      // script "root 0|1"
// Crawl (NOTES 57): while a body touches scenery (world objects of kind 17h / 18h) FUN_1429e51xx sets bit 51 in the controller's +0C8h, one frame later it stands in +0C0h, and FUN_1429f3c80 scales every step of the root
// motion by a table value of 0.1. A giant touches something all the time: the Colossus walked 2.3 m per step instead of 21 m, "in place". For the driven form the bit is gone before anything reads it.
static volatile LONG g_creepOff = 1, g_creepN = 0;           // script "creep 0|1" (1 = the game's own crawl)
static void RootHook(uint8_t* rec, float* step) {
    if (rec && rec == g_rootRec && g_creepOff) if (uint8_t* ctl = *(uint8_t**)(rec + 8)) { const uint64_t crawl = 1ull << 51; if (*(uint64_t*)(ctl + 0xc0) & crawl) { *(uint64_t*)(ctl + 0xc0) &= ~crawl; g_creepN++; } }
    uint8_t* comp = rec && rec == g_rootRec && g_rootOn ? *(uint8_t**)(step + 10) : nullptr; float keep = 0.f;
    if (comp) { const float k = *(float*)(comp + 0x74); if (k > 0.015f && k < 12.f && fabsf(k - 1.f) > 0.001f) { keep = *(float*)(comp + 0x68); *(float*)(comp + 0x68) = keep / k; g_rootN++; } else comp = nullptr; }
    g_rootOrig(rec, step);
    if (comp) *(float*)(comp + 0x68) = keep;
}
#include "pad.inc"
#include "blur.inc"
// FUN_14299a150(controller, scene) works through everything that touched a character this frame. The Scout sleeps 35 m behind his Titan; the stomps of the Armored Titan's run reached him once per run cycle, and although
// the hit gate took the damage away, the game still froze the whole world for 0.15 s as it does for every blow that lands (NOTES 55). While he sleeps nothing is worked through for him.
// FUN_14293dc70(self, target): the AI part of the form kept choosing enemies (his own squad while he stood on the Titans' side, the Titans now). Forgetting the target afterwards came too late: with a target the game does not
// turn him by the stick, he walked on in one direction. For the form the function returns at once.
static bool g_aimHooked = false; static LONG64 g_aimOrigQ = 0; static uint8_t* volatile* g_aimSlot = nullptr;
static const uintptr_t kRvaFeel = 0x299a150; static bool g_feelHooked = false; static LONG64 g_feelOrigQ = 0;
static void FeelNothing(uint8_t* ctl) {                      // and what piles up meanwhile is thrown away (list count +20h, its lock +24h)
    uint8_t* h = *(uint8_t**)(ctl + 0x2e0); if (!h || InterlockedCompareExchange((volatile LONG*)(h + 0x24), 1, 0) != 0) return;
    *(volatile LONG*)(h + 0x20) = 0; InterlockedExchange((volatile LONG*)(h + 0x24), 0);
}
// The impact freeze (NOTES 55): FUN_142b2a9b0(scene, time block, real dt, dt) decides how fast the world runs this frame; +98h / +A0h the scaled step, +A8h the factor. Every blow that lands anywhere near the player sets it to 0.02 for
// 0.15 s. The Armored Titan tramples something with every other step, so his run stood still all the time. While the player is a Titan the world runs on; the mod's own blows have their own short stop, of the Titan alone.
typedef void (*TimeFn)(uint8_t* scene, uint8_t* t, float real, float dt);
static const uintptr_t kRvaTime = 0x2b2a9b0; static bool g_timeHooked = false; static LONG64 g_timeOrigQ = 0; static TimeFn g_timeOrig = nullptr; static volatile LONG g_timeOn = 1, g_timeN = 0;      // script "freeze 0|1" (1 = the game's freeze is back)
static void TimeHook(uint8_t* scene, uint8_t* t, float real, float dt) {
    ArmAt(4); if (!t) return; g_timeOrig(scene, t, real, dt);          // the function's own first test; the patched entry is skipped
    if (g_timeOn && g_transformed && dt > 0.f) { const float k = *(float*)(t + 0xa8); if (k < 0.999f) { *(float*)(t + 0x98) = dt; *(float*)(t + 0xa0) = dt; *(float*)(t + 0xa8) = 1.f; g_timeN++; } }
}
static uint16_t CtlType(uint8_t* ctl);
static void HitLog() {                                       // worker: who hit the form or the Scout
    static LONG seen = 0; static int told = 0; if (!g_hit) return; const LONG n = g_hit->n; if (n - seen > 32) seen = n - 32;
    for (; seen < n; seen++) { const auto& r = g_hit->ring[seen & 31]; if (told++ > 400) continue; uint8_t* at = (uint8_t*)r.attacker; int ty = -1, tm = -1, kd = -1; __try { if (at) { ty = CtlType(at); tm = *(at + 0x90); } if (r.row) kd = *(uint8_t*)(r.row + 0x72); } __except (EXCEPTION_EXECUTE_HANDLER) {}
        Log("hit: on %s by %s (type %d, team %d), blow kind %02x -> %s", r.victim == (uint64_t)g_hit->form ? "the form" : "the Scout", !at ? "nobody" : at == g_hit->form ? "the form itself" : at == g_hit->scout ? "his own Scout" : "somebody else", ty, tm, kd, r.dropped ? "ignored" : "counts"); }
}
// ---- kill credit: the form's kills go through the game's bare death function, which names no killer, so nothing counted them (no kills on the result screen, no rewards).
// FUN_142941090(victim, newlyDead) is the game's own "who killed him" step of a character's update; for a Titan the form struck down it is told: the Scout, through FUN_14293ee20(victim, killer, his team).
static const uintptr_t kRvaKillStep = 0x2941090, kRvaKilledBy = 0x293ee20;
typedef void (*KillStepFn)(uint8_t*, uint64_t); typedef void (*KilledByFn)(uint8_t*, uint8_t*, uint64_t);
static KillStepFn g_killStep = nullptr; static bool g_killHooked = false; static LONG64 g_killOrigQ = 0;
struct Credit { uint8_t* volatile c; volatile DWORD at; }; static Credit g_credit[64] = {}; static volatile LONG g_creditAt = 0;
static bool SlayByForm(uint8_t* ch) {                        // a kill by the form: the Titan dies, and he is remembered so that the game counts him for the player
    if (!Slay(ch)) return false;
    Credit& s = g_credit[(unsigned)InterlockedIncrement(&g_creditAt) & 63]; s.at = GetTickCount(); s.c = ch; return true;
}
static void KillStepHook(uint8_t* victim, uint64_t fresh) {
    bool ours = false;
    if (g_killHooked && (char)fresh) for (Credit& s : g_credit) if (s.c == victim && GetTickCount() - s.at < 8000u) { s.c = nullptr; ours = true; break; }
    uint8_t* scout = g_playerChar;
    if (ours && scout && scout != victim) {
        int team = -1; bool done = false;
        __try {
            if (victim[0x20b] == 1) {
                const uint32_t before = *(uint32_t*)(scout + 0x8c4);
                team = scout[0x20b]; scout[0x20b] = 0;       // (he is parked on the Titans' team while transformed; the game counts only the other side's kills)
                ((KilledByFn)(g_base + kRvaKilledBy))(victim, scout, 0); done = true;
                Log("kill credit: Titan %p counts for you (your kills %u -> %u)", victim, before, *(uint32_t*)(scout + 0x8c4));
            }
        } __except (EXCEPTION_EXECUTE_HANDLER) { Log("kill credit: the game faulted counting Titan %p", victim); done = true; }
        __try { if (team >= 0) scout[0x20b] = (uint8_t)team; } __except (EXCEPTION_EXECUTE_HANDLER) {}
        if (done) return;
    }
    g_killStep(victim, fresh);
}
static void InstallKillCredit(uint8_t* pg) {
    static const uint8_t e[6] = { 0x40, 0x53, 0x48, 0x83, 0xEC, 0x20 }, e2[5] = { 0x48, 0x89, 0x5C, 0x24, 0x18 }; const uintptr_t s = g_base + kRvaKillStep;
    { Asm a = { pg + 0xE40 }; a.orig(e, 6, s + 6); Asm b = { pg + 0xE60 }; b.b({ 0xFF, 0x25, 0, 0, 0, 0 }); b.q((const void*)&KillStepHook); }
    g_killStep = (KillStepFn)(pg + 0xE40); FlushInstructionCache(GetCurrentProcess(), pg + 0xE40, 0x40);
    if (memcmp((const void*)s, e, 6) || (s & 7) || memcmp((const void*)(g_base + kRvaKilledBy), e2, 5)) Log("kill credit NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaKillStep);
    else g_killHooked = PatchJmp(s, pg + 0xE60, &g_killOrigQ);
}
// ---- "is this spot outside the map?" FUN_1430e45a0(-, position): below the map region's lowest height, or in a region that is closed. When that is so for the player, the game fades to black and carries him back (in a battle FUN_1430e6620, in
// the mission's script and the character update through FUN_1430e4790). A Titan wades where no soldier can, and his Scout is carried with him: the game then pulls the Scout back while the mod holds him to the Titan, so the fade
// never ends (the black screen reported on 2026-12-12). Within 30 m of a driven Titan and his Scout the answer is "no". The last spot the game accepted is kept: the Scout is put there when he changes back somewhere outside.
// (Bit 40 of GameState+0x18c960, which FUN_1430e4790 reads, is NOT an off switch here: FUN_1430e6620 then runs another reaction.)
static const uintptr_t kRvaOutOfMap = 0x30e45a0;
typedef uint64_t (*OutOfMapFn)(void*, const float*);
static OutOfMapFn g_outOrig = nullptr; static bool g_outHooked = false; static LONG64 g_outOrigQ = 0;
static float g_inMap[3] = {}; static volatile LONG g_inMapSet = 0; static volatile DWORD g_outAt = 0;
static uint64_t OutOfMapHook(void* unused, const float* pos) {
    const uint64_t r = g_outOrig(unused, pos);
    if (!g_outHooked || !g_drive || !pos) return r;
    __try {
        const uint8_t* who[2] = { g_playerChar, g_atkEren };
        for (const uint8_t* c : who) {
            if (!c) continue; const float* at = (const float*)(c + 0x60); const float dx = pos[0] - at[0], dz = pos[2] - at[2];
            if (!(dx * dx + dz * dz < 3000.f * 3000.f)) continue;
            if ((char)r) {
                static DWORD told = 0; g_outAt = GetTickCount() | 1u;
                if (GetTickCount() - told > 5000) { told = GetTickCount(); Log("map: the game says you have left the map (%.0f, %.0f, %.0f m); not while you are a Titan", pos[0] / 100.f, pos[1] / 100.f, pos[2] / 100.f); }
                return r & ~(uint64_t)0xff;
            }
            if (GetTickCount() - g_outAt > 1500) { memcpy(g_inMap, pos, 12); g_inMapSet = 1; }
            break;
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    return r;
}
static void InstallOutOfMap(uint8_t* pg) {
    static const uint8_t e[5] = { 0x48, 0x89, 0x5C, 0x24, 0x08 }, e2[16] = { 0x48, 0x89, 0x5C, 0x24, 0x08, 0x57, 0x48, 0x83, 0xEC, 0x40, 0x48, 0x8B, 0xCA, 0x48, 0x8B, 0xDA }; const uintptr_t s = g_base + kRvaOutOfMap;
    { Asm a = { pg + 0x900 }; a.orig(e, 5, s + 5); Asm b = { pg + 0x940 }; b.b({ 0xFF, 0x25, 0, 0, 0, 0 }); b.q((const void*)&OutOfMapHook); }
    g_outOrig = (OutOfMapFn)(pg + 0x900); FlushInstructionCache(GetCurrentProcess(), pg + 0x900, 0x60);
    if (memcmp((const void*)s, e2, 16) || (s & 7)) Log("map gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaOutOfMap);
    else { g_outHooked = PatchJmp(s, pg + 0x940, &g_outOrigQ); Log("map gate: %s", g_outHooked ? "installed (no \"back to the battlefield\" fade while you are a Titan)" : "NOT installed"); }
}
static const uintptr_t kRvaListener = 0x348cf90;
static void InstallEars(uint8_t* pg) {
    static const uint8_t e[5] = { 0x48, 0x89, 0x5C, 0x24, 0x08 }, e2[16] = { 0x48, 0x89, 0x5C, 0x24, 0x08, 0x57, 0x48, 0x83, 0xEC, 0x20, 0x48, 0x8B, 0xF9, 0x49, 0x8B, 0xD8 }; const uintptr_t s = g_base + kRvaListener;
    { Asm a = { pg + 0x980 }; a.orig(e, 5, s + 5); Asm b = { pg + 0x9C0 }; b.b({ 0xFF, 0x25, 0, 0, 0, 0 }); b.q((const void*)&ListenerHook); }
    g_earOrig = (ListenerFn)(pg + 0x980); FlushInstructionCache(GetCurrentProcess(), pg + 0x980, 0x60);
    if (memcmp((const void*)s, e2, 16) || (s & 7)) Log("ears NOT moved: unexpected code at exe+0x%llx", (unsigned long long)kRvaListener);
    else { g_earHooked = PatchJmp(s, pg + 0x9C0, &g_earOrigQ); Log("ears: %s", g_earHooked ? "installed (they follow your camera while you are a Titan)" : "NOT installed"); }
}
static void InstallGates() {
    static const uint8_t e1[5] = { 0x48, 0x89, 0x54, 0x24, 0x10 }, e2[7] = { 0x48, 0x8B, 0xC4, 0x48, 0x89, 0x50, 0x10 };
    const uintptr_t s1 = g_base + kRvaCtlUpdate, s2 = g_base + kRvaStepPrep; uint8_t* pg = AllocNearPage(); if (!pg) { Log("gates NOT installed: no memory near the game"); return; }
    g_sleepSlot = (uint8_t* volatile*)(pg + 0x800); g_pureSlot = (uint8_t* volatile*)(pg + 0x808); *g_sleepSlot = nullptr; *g_pureSlot = nullptr;
    BuildGateStub(pg, (const void*)g_sleepSlot, s1 + 5, e1, 5); BuildStepStub(pg + 0x100, (const void*)g_pureSlot, s2 + 7, e2, 7); FlushInstructionCache(GetCurrentProcess(), pg, 0x400);
    if (memcmp((const void*)s1, e1, 5) || (s1 & 7)) Log("scout gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaCtlUpdate); else g_gateHooked = PatchJmp(s1, pg, &g_gateOrigQ);
    if (memcmp((const void*)s2, e2, 7) || (s2 & 7)) Log("step hook NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaStepPrep); else g_stepHooked = PatchJmp(s2, pg + 0x100, &g_stepOrigQ);
    static const uint8_t e3[5] = { 0x48, 0x89, 0x5C, 0x24, 0x20 }; const uintptr_t s3 = g_base + kRvaCamPreset; g_camSlot = (uint8_t* volatile*)(pg + 0x810); *g_camSlot = nullptr;   // +8: how many were dropped
    BuildCamStub(pg + 0x200, (const void*)g_camSlot, s3 + 5, e3, 5); FlushInstructionCache(GetCurrentProcess(), pg + 0x200, 0x100);
    if (memcmp((const void*)s3, e3, 5) || (s3 & 7)) Log("camera gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaCamPreset); else g_camHooked = PatchJmp(s3, pg + 0x200, &g_camOrigQ);
    static const uint8_t e4[] = { 0x40, 0x55, 0x48, 0x83, 0xec, 0x40 }; const uintptr_t s4 = g_base + kRvaNoGo; g_zoneSlot = (volatile LONG*)(pg + 0x820); *g_zoneSlot = 1;
    BuildZoneStub(pg + 0x300, (const void*)g_zoneSlot, s4 + sizeof(e4), e4, sizeof(e4)); FlushInstructionCache(GetCurrentProcess(), pg + 0x300, 0x80);
    if (memcmp((const void*)s4, e4, sizeof(e4)) || (s4 & 7)) Log("zone gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaNoGo); else g_zoneHooked = PatchJmp(s4, pg + 0x300, &g_zoneOrigQ);
    static const uint8_t e10[10] = { 0x4C, 0x8B, 0xDC, 0x48, 0x81, 0xEC, 0x98, 0x00, 0x00, 0x00 }; const uintptr_t s10 = g_base + kRvaFeel;
    BuildGateStub(pg + 0x380, (const void*)g_sleepSlot, s10 + 10, e10, 10); FlushInstructionCache(GetCurrentProcess(), pg + 0x380, 0x80);
    if (memcmp((const void*)s10, e10, 10) || (s10 & 7)) Log("touch gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaFeel); else g_feelHooked = PatchJmp(s10, pg + 0x380, &g_feelOrigQ);
    static const uint8_t e12[5] = { 0x48, 0x89, 0x5C, 0x24, 0x08 }; const uintptr_t s12 = g_base + kRvaSetTarget; g_aimSlot = (uint8_t* volatile*)(pg + 0x828); *g_aimSlot = nullptr; BuildGateStub(pg + 0x3D0, (const void*)g_aimSlot, s12 + 5, e12, 5); FlushInstructionCache(GetCurrentProcess(), pg + 0x3D0, 0x30);
    if (memcmp((const void*)s12, e12, 5) || (s12 & 7)) Log("target gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaSetTarget); else g_aimHooked = PatchJmp(s12, pg + 0x3D0, &g_aimOrigQ);
    static const uint8_t e11[12] = { 0x48, 0x85, 0xD2, 0x0F, 0x84, 0x65, 0x16, 0x00, 0x00, 0x4C, 0x8B, 0xDC }; const uintptr_t s11 = g_base + kRvaTime; { Asm b = { pg + 0x3C0 }; b.b({ 0xFF, 0x25, 0, 0, 0, 0 }); b.q((const void*)&TimeHook); } FlushInstructionCache(GetCurrentProcess(), pg + 0x3C0, 0x20);
    g_timeOrig = (TimeFn)(s11 + 9); if (memcmp((const void*)s11, e11, 12) || (s11 & 7)) Log("time gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaTime); else g_timeHooked = PatchJmp(s11, pg + 0x3C0, &g_timeOrigQ);
    Log("gates: impact freeze %s, touches of the sleeping Scout %s, the AI's own targets %s", g_timeHooked ? "off while you are a Titan" : "still there", g_feelHooked ? "ignored" : "still there", g_aimHooked ? "off" : "still there");
    static const uint8_t e5[7] = { 0x48, 0x8B, 0xC4, 0x48, 0x89, 0x58, 0x20 }, e6[5] = { 0x48, 0x89, 0x5C, 0x24, 0x08 }; const uintptr_t s5 = g_base + kRvaHit, s6 = g_base + kRvaMove;
    memset(pg + 0xA00, 0, sizeof(HitSlot)); g_hit = (HitSlot*)(pg + 0xA00); g_carry = (CarrySlot*)(pg + 0x840); memset((void*)g_carry, 0, sizeof(CarrySlot)); static_assert(sizeof(HitSlot) == 0x440 && sizeof(CarrySlot) == 0x30, "stub layout");
    BuildHitStub(pg + 0x400, g_hit, (const void*)(g_base + kRvaAttacker), s5 + 7, e5, 7); BuildCarryStub(pg + 0x600, g_carry, s6 + 5, e6, 5); FlushInstructionCache(GetCurrentProcess(), pg + 0x400, 0x400);
    if (memcmp((const void*)s5, e5, 7) || (s5 & 7)) Log("hit gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaHit); else g_hitHooked = PatchJmp(s5, pg + 0x400, &g_hitOrigQ);
    if (memcmp((const void*)s6, e6, 5) || (s6 & 7)) Log("carry gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaMove); else g_moveHooked = PatchJmp(s6, pg + 0x600, &g_moveOrigQ);
    static const uint8_t e7[11] = { 0x40, 0x53, 0x41, 0x56, 0x48, 0x81, 0xEC, 0x38, 0x01, 0x00, 0x00 }; const uintptr_t s7 = g_base + kRvaWalls; g_wall = (WallSlot*)(pg + 0x880); memset((void*)g_wall, 0, sizeof(WallSlot)); static_assert(sizeof(WallSlot) == 0x20, "stub layout");
    BuildWallStub(pg + 0x700, g_wall, s7 + 11, e7, 11); FlushInstructionCache(GetCurrentProcess(), pg + 0x700, 0x80);
    if (memcmp((const void*)s7, e7, 11) || (s7 & 7)) Log("barrier gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaWalls); else g_wallHooked = PatchJmp(s7, pg + 0x700, &g_wallOrigQ);
    static const uint8_t e8[11] = { 0x48, 0x8B, 0xC4, 0x4C, 0x89, 0x48, 0x20, 0x4C, 0x89, 0x40, 0x18 }; const uintptr_t s8 = g_base + kRvaArea;
    BuildWallStub(pg + 0x780, g_wall, s8 + 11, e8, 11, 1); FlushInstructionCache(GetCurrentProcess(), pg + 0x780, 0x80);
    if (memcmp((const void*)s8, e8, 11) || (s8 & 7)) Log("area gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaArea); else g_areaHooked = PatchJmp(s8, pg + 0x780, &g_areaOrigQ);
    Log("gates: invisible barriers: lines %s, walkable area %s", g_wallHooked ? "off for the player" : "still there", g_areaHooked ? "off for the player" : "still there");
    static const uint8_t e9[7] = { 0x48, 0x8B, 0xC4, 0x48, 0x89, 0x58, 0x18 }; const uintptr_t s9 = g_base + kRvaRoot; { Asm a = { pg + 0xE80 }; a.orig(e9, 7, s9 + 7); Asm b = { pg + 0xEC0 }; b.b({ 0xFF, 0x25, 0, 0, 0, 0 }); b.q((const void*)&RootHook); } FlushInstructionCache(GetCurrentProcess(), pg + 0xE80, 0x80);
    g_rootOrig = (RootFn)(pg + 0xE80); if (memcmp((const void*)s9, e9, 7) || (s9 & 7)) Log("root gate NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaRoot); else g_rootHooked = PatchJmp(s9, pg + 0xEC0, &g_rootOrigQ);
    Log("gates: root motion %s", g_rootHooked ? "follows the drawn figure" : "NOT corrected");
    InstallKillCredit(pg); InstallOutOfMap(pg);
    InstallEars(pg);        // the ears (NOTES 75): also in the public file, so that the sound does not cut out or go quiet while you are a Titan. TitanShift.ini Ears=0 gives the game's own ears back
    Log("gates: the form's kills %s", g_killHooked ? "count for you" : "are NOT counted");
    g_padHooked = PadSlot(true); BlurInstall(pg + 0xF00);
    Log("gates: controllers %s", g_padHooked ? "drive the Titan too" : "NOT installed");
    Log("gates: own hits %s, carried speed %s", g_hitHooked ? "ignored" : "NOT installed", g_moveHooked ? "installed" : "NOT installed");
    Log("gates: scout %s, step %s, camera %s, no-go zones %s", g_gateHooked ? "installed" : "NOT installed", g_stepHooked ? "installed" : "NOT installed", g_camHooked ? "installed" : "NOT installed", g_zoneHooked ? "off" : "NOT installed");
}
static volatile LONG g_panelQuitReq = 0;
static void RemoveGates() {
    InterlockedExchange(&g_panelQuitReq, 1);
    if (g_sleepSlot) *g_sleepSlot = nullptr; if (g_pureSlot) *g_pureSlot = nullptr; if (g_camSlot) *g_camSlot = nullptr;
    if (g_hit) { g_hit->form = nullptr; g_hit->scout = nullptr; } if (g_carry) { g_carry->ctl = nullptr; g_carry->on = 0; g_carry->hold = 0; g_carry->mul = 0.f; }
    BlurRemove(); SimOn(false); if (g_padHooked) PadSlot(false); g_padHooked = false;
    if (g_killHooked) UnpatchJmp(g_base + kRvaKillStep, g_killOrigQ); g_killHooked = false;
    if (g_outHooked) UnpatchJmp(g_base + kRvaOutOfMap, g_outOrigQ); g_outHooked = false;
    if (g_earHooked) UnpatchJmp(g_base + kRvaListener, g_earOrigQ); g_earHooked = false;
    g_rootRec = nullptr; if (g_rootHooked) UnpatchJmp(g_base + kRvaRoot, g_rootOrigQ); g_rootHooked = false;
    if (g_wall) g_wall->form = g_wall->scout = nullptr; if (g_wallHooked) UnpatchJmp(g_base + kRvaWalls, g_wallOrigQ); g_wallHooked = false; if (g_areaHooked) UnpatchJmp(g_base + kRvaArea, g_areaOrigQ); g_areaHooked = false;
    if (g_hitHooked) UnpatchJmp(g_base + kRvaHit, g_hitOrigQ); if (g_moveHooked) UnpatchJmp(g_base + kRvaMove, g_moveOrigQ); g_hitHooked = g_moveHooked = false;
    if (g_camHooked) UnpatchJmp(g_base + kRvaCamPreset, g_camOrigQ); g_camHooked = false; if (g_feelHooked) UnpatchJmp(g_base + kRvaFeel, g_feelOrigQ); g_feelHooked = false; if (g_timeHooked) UnpatchJmp(g_base + kRvaTime, g_timeOrigQ); g_timeHooked = false; if (g_aimSlot) *g_aimSlot = nullptr; if (g_aimHooked) UnpatchJmp(g_base + kRvaSetTarget, g_aimOrigQ); g_aimHooked = false;
    if (g_zoneSlot) *g_zoneSlot = 0; if (g_zoneHooked) UnpatchJmp(g_base + kRvaNoGo, g_zoneOrigQ); g_zoneHooked = false;
    if (g_gateHooked) UnpatchJmp(g_base + kRvaCtlUpdate, g_gateOrigQ); if (g_stepHooked) UnpatchJmp(g_base + kRvaStepPrep, g_stepOrigQ); g_gateHooked = g_stepHooked = false;
}

// ---------------------------------------------------------------- world queries (NOTES 46)
// Every collision ray of the game (ground, walls, ODM hooks, camera) goes through FUN_14320fde0(scene, query); query+0x58 is the 64-bit mask of the layers it may hit. The stub takes layers out of that mask,
// so whatever lies on such a layer no longer exists for the game. Bit 62 marks the mod's own probes, which see everything.
static const uintptr_t kRvaSceneRay = 0x320fde0, kRvaWorldRay = 0x3411550;
static volatile LONG64* g_layerMaskP = nullptr;      // lives in the stub's page, which is never freed: a ray may be inside the stub while the mod is unloaded
static bool g_rayHooked = false; static LONG64 g_rayOrigQ = 0;
static const uint64_t kProbeBit = 1ull << 62;
struct RaySlot { volatile LONG64 mask, nearMask; volatile LONG nearOn, pad; volatile float x, z, r2, pad2; volatile LONG64 nearAdd; };      // nearMask counts for rays that start within sqrt(r2) of (x, z): the body of the driven form or of the Scout
static RaySlot* g_ray = nullptr;
static uint8_t* BuildRayStub(uint8_t* p, RaySlot* sl, const uint8_t* expect, uintptr_t back) {
    // An object is hit when (its layers & mask) != 0, but a mask of 0 means "hit everything": a mask that would become empty gets bit 62, which no object has.
    // The caller also sets +44h (back side distance) to the ray length when the mask has layer 22; that goes back to "off" together with the layer.
    const uint8_t a[] = { 0x48, 0x0F, 0xBA, 0x62, 0x58, 0x3E, 0x0F, 0x82, 0, 0, 0, 0, 0x48, 0xB8 }; uint8_t* fix = p + 8; memcpy(p, a, sizeof(a)); p += sizeof(a); memcpy(p, &sl, 8); p += 8;      // bt qword [rdx+58h],62 ; jc done ; mov rax,slot
    const uint8_t n[] = {
        0x83, 0x78, 0x10, 0x00, 0x74, 0x41,             // cmp dword [rax+10h],0 ; je global
        0xF3, 0x0F, 0x10, 0x62, 0x30, 0xF3, 0x0F, 0x5C, 0x60, 0x18, 0xF3, 0x0F, 0x59, 0xE4,      // movss xmm4,[rdx+30h] ; subss xmm4,[rax+18h] ; mulss xmm4,xmm4
        0xF3, 0x0F, 0x10, 0x6A, 0x38, 0xF3, 0x0F, 0x5C, 0x68, 0x1C, 0xF3, 0x0F, 0x59, 0xED,      // movss xmm5,[rdx+38h] ; subss xmm5,[rax+1Ch] ; mulss xmm5,xmm5
        0xF3, 0x0F, 0x58, 0xE5, 0x0F, 0x2F, 0x60, 0x20, // addss xmm4,xmm5 ; comiss xmm4,[rax+20h]
        0x77, 0x1B,                                     // ja global
        0x4C, 0x8B, 0x42, 0x58, 0x4C, 0x8B, 0x48, 0x28, 0x48, 0x8B, 0x40, 0x08, 0x4C, 0x21, 0xC0,      // mov r8,[rdx+58h] ; mov r9,[rax+28h] ; mov rax,[rax+8] ; and rax,r8
        0x49, 0x0F, 0xBA, 0xE0, 0x18, 0x73, 0x11, 0x4C, 0x09, 0xC8, 0xEB, 0x0C };      // bt r8,24 ; jnc common ; or rax,r9 ; jmp common
    memcpy(p, n, sizeof(n)); p += sizeof(n);
    const uint8_t b[] = {
        0xEB, 0x00,                                     // global: (padding)
        0x4C, 0x8B, 0x42, 0x58,                         // mov r8,[rdx+58h]
        0x48, 0x8B, 0x00,                               // mov rax,[rax]
        0x4C, 0x21, 0xC0,                               // and rax,r8      ; common:
        0x4C, 0x39, 0xC0,                               // cmp rax,r8
        0x74, 0x2B,                                     // je done
        0x48, 0x85, 0xC0,                               // test rax,rax
        0x75, 0x05,                                     // jne +5
        0x48, 0x0F, 0xBA, 0xE8, 0x3E,                   // bts rax,62
        0x48, 0x89, 0x42, 0x58,                         // mov [rdx+58h],rax
        0x49, 0x0F, 0xBA, 0xE0, 0x16,                   // bt r8,22
        0x73, 0x16,                                     // jnc done
        0x48, 0x0F, 0xBA, 0xE0, 0x16,                   // bt rax,22
        0x72, 0x0F,                                     // jc done
        0x8B, 0x42, 0x60,                               // mov eax,[rdx+60h]
        0x3B, 0x42, 0x44,                               // cmp eax,[rdx+44h]
        0x75, 0x07,                                     // jne done
        0xC7, 0x42, 0x44, 0x00, 0x00, 0x80, 0xBF };     // mov dword [rdx+44h],-1.0f
    memcpy(p, b, sizeof(b)); p += sizeof(b); const int32_t r = (int32_t)(p - (fix + 4)); memcpy(fix, &r, 4);
    memcpy(p, expect, 5); p += 5; const uint8_t j[6] = { 0xFF, 0x25, 0, 0, 0, 0 }; memcpy(p, j, 6); p += 6; memcpy(p, &back, 8); return p + 8;
}
// Layer 24 is a coarse hull around every cliff, rock and tower that only the big bodies collide with: it stands out of the visible rock by many metres and closes ledges a Titan could step onto. For rays that start at the
// driven form it is replaced by the layers with the real shapes.
static volatile LONG g_hullMode = 0; static volatile LONG64 g_hullAdd = 0;      // script "hull 0|1", "hull -<layer>" adds or takes out one of the layers
static void HullTick(const float* pos, float r) {
    if (!g_ray) return; if (!pos || !g_hullMode) { g_ray->nearOn = 0; return; }
    g_ray->x = pos[0]; g_ray->z = pos[2]; g_ray->r2 = r * r; g_ray->nearMask = ~(1ll << 24); g_ray->nearAdd = g_hullAdd; g_ray->nearOn = 1;
}
static bool InstallRayHook() {
    const uintptr_t site = g_base + kRvaSceneRay; static const uint8_t expect[10] = { 0x48, 0x89, 0x5c, 0x24, 0x08, 0x48, 0x89, 0x6c, 0x24, 0x18 };
    if (memcmp((const void*)site, expect, 10) || (site & 7)) { Log("ray hook NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaSceneRay); return false; }
    uint8_t* stub = AllocNearPage(); if (!stub) { Log("ray hook NOT installed: no memory near the game"); return false; }
    g_ray = (RaySlot*)(stub + 0x800); memset((void*)g_ray, 0, sizeof(RaySlot)); g_ray->mask = g_ray->nearMask = -1; g_layerMaskP = &g_ray->mask;
    uint8_t* p = BuildRayStub(stub, g_ray, expect, site + 5);
    FlushInstructionCache(GetCurrentProcess(), stub, (SIZE_T)(p - stub));
    const int64_t rel = (int64_t)((uintptr_t)stub - (site + 5)); if (rel > INT32_MAX || rel < INT32_MIN) { Log("ray hook NOT installed: stub out of range"); return false; }
    DWORD old = 0; if (!VirtualProtect((void*)site, 8, PAGE_EXECUTE_READWRITE, &old)) { Log("ray hook NOT installed: VirtualProtect failed"); return false; }
    g_rayOrigQ = *(volatile LONG64*)site; LONG64 v = g_rayOrigQ; uint8_t* vb = (uint8_t*)&v; vb[0] = 0xE9; const int32_t r32 = (int32_t)rel; memcpy(vb + 1, &r32, 4);
    InterlockedExchange64((volatile LONG64*)site, v); VirtualProtect((void*)site, 8, old, &old); FlushInstructionCache(GetCurrentProcess(), (void*)site, 8);
    g_rayHooked = true; Log("ray hook installed at exe+0x%llx", (unsigned long long)kRvaSceneRay); return true;
}
static void RemoveRayHook() {
    if (g_ray) { g_ray->nearOn = 0; g_ray->nearMask = -1; } if (g_layerMaskP) *g_layerMaskP = -1; if (!g_rayHooked) return;
    const uintptr_t site = g_base + kRvaSceneRay; DWORD old = 0;
    if (VirtualProtect((void*)site, 8, PAGE_EXECUTE_READWRITE, &old)) { InterlockedExchange64((volatile LONG64*)site, g_rayOrigQ); VirtualProtect((void*)site, 8, old, &old); FlushInstructionCache(GetCurrentProcess(), (void*)site, 8); }
    g_rayHooked = false; Log("ray hook removed");
}
// One ray with the game's own function: distance in cm, or -1. n = surface normal.
static float RayDist(const float* o, const float* dir, float len, uint64_t mask, float* n = nullptr) {
    alignas(16) uint8_t q[0x80] = {}; float* f = (float*)q;
    f[12] = o[0]; f[13] = o[1]; f[14] = o[2]; f[15] = 1.f; f[16] = dir[0]; f[17] = dir[1]; f[18] = dir[2]; f[20] = len;
    *(uint16_t*)(q + 0x54) = 0xffff; *(uint64_t*)(q + 0x58) = mask | kProbeBit; q[0x68] = 1; f[27] = -1.f;
    __try { if (!((void* (*)(void*))(g_base + kRvaWorldRay))(q)) return -1.f; } __except (EXCEPTION_EXECUTE_HANDLER) { return -1.f; }
    if (n) { n[0] = f[4]; n[1] = f[5]; n[2] = f[6]; }
    const float dx = f[0] - o[0], dy = f[1] - o[1], dz = f[2] - o[2]; return sqrtf(dx * dx + dy * dy + dz * dz);
}
static uint64_t GroundMask() { const uint64_t m = 1ull << 13 | 1ull << 22 | 1ull << 23 | 1ull << 24; return m & (g_ray && g_ray->nearOn ? (uint64_t)g_ray->nearMask : ~0ull) & (g_layerMaskP ? (uint64_t)*g_layerMaskP : ~0ull); }      // what he stands on right now
static void SceneTick() {                                    // game thread: ground below the scene's camera (and a third of the way to the Titan, for slopes)
    const LONG st = g_scene; static bool looked = false; if (st != 1) looked = false;
    if (st == 1 && !looked) {                                // while the Scout is on the screen: from which side is the place free to see? (walls, towers and houses in the way; tree tops do not count)
        looked = true; const ScenePath& p = *g_scenePath; const float H = g_sceneH; static const float turns[] = { 0.f, 35.f, -35.f, 70.f, -70.f, 110.f, -110.f, 150.f, 180.f }; float best = 0.f, far_ = -1.f;
        __try {
            for (float tn : turns) {
                float all = 1.f; for (int i = 0; i < 3; i++) {
                    float eye[3], at[3]; ScenePlace((i == 2 ? p.a1 : p.a0) + tn, (i == 2 ? p.d1 : p.d0) * H, (std::max)(0.18f, i == 2 ? p.e1 : p.e0) * H, (i == 1 ? 0.6f : 0.35f) * H, eye, at);
                    float d[3] = { eye[0] - at[0], eye[1] - at[1], eye[2] - at[2] }; const float l = sqrtf(d[0] * d[0] + d[1] * d[1] + d[2] * d[2]); for (float& x : d) x /= l; const float k = RayDist(at, d, l, GroundMask()); if (k >= 0.f) all = (std::min)(all, k / l);
                }
                if (all > far_ + 0.02f) { far_ = all; best = tn; } if (all >= 1.f) break;
            }
        } __except (EXCEPTION_EXECUTE_HANDLER) {}
        g_sceneTurn = best; Log("camera scene: turned by %.0f degrees, %.0f %% of the way free", best, far_ * 100.f);
    }
    if (st < 2) return; if (!g_sceneEye[0] && !g_sceneEye[2]) return;
    __try {
        const float dn[3] = { 0.f, -1.f, 0.f }; float top = -1e9f; for (int i = 0; i < 2; i++) { const float w = i * 0.33f, q[3] = { g_sceneEye[0] + (g_sceneAt[0] - g_sceneEye[0]) * w, g_sceneAt[1] + 5000.f, g_sceneEye[2] + (g_sceneAt[2] - g_sceneEye[2]) * w }; const float k = RayDist(q, dn, 11000.f, GroundMask()); if (k >= 0.f) top = (std::max)(top, q[1] - k); }
        if (top > -1e8f) { g_sceneGnd = top; g_sceneGndOk = 1; }
    } __except (EXCEPTION_EXECUTE_HANDLER) { g_sceneGndOk = 0; }
}
// What is ahead of a character: nearest hit per layer at three heights, and the ground profile per layer.
static void ProbeAhead(const float* pos, const float* fc, const char* why) {
    char b[700]; int k = snprintf(b, sizeof(b), "probe (%s) at %.0f %.0f %.0f heading %.2f %.2f:", why, pos[0] / 100, pos[1] / 100, pos[2] / 100, fc[0], fc[1]);
    const float d[3] = { fc[0], 0.f, fc[1] };
    for (float h : { 120.f, 500.f, 1200.f }) {
        const float o[3] = { pos[0], pos[1] + h, pos[2] }; k += snprintf(b + k, sizeof(b) - k, " | %.0f m up:", h / 100);
        for (int l = 0; l < 32 && k < 600; l++) { float n[3] = {}; const float r = RayDist(o, d, 4000.f, 1ull << l, n); if (r >= 0.f) k += snprintf(b + k, sizeof(b) - k, " L%d %.1fm(ny %.2f)", l, r / 100, n[1]); }
    }
    Log("%s", b);
    k = snprintf(b, sizeof(b), "  ground ahead (m above him):"); const float down[3] = { 0.f, -1.f, 0.f };
    for (float a : { 0.f, 500.f, 1000.f, 2000.f, 3000.f }) {
        const float o[3] = { pos[0] + fc[0] * a, pos[1] + 6000.f, pos[2] + fc[1] * a }; k += snprintf(b + k, sizeof(b) - k, " | +%.0f m:", a / 100);
        for (int l : { 13, 22, 23, 24, 30, 31 }) { const float r = RayDist(o, down, 12000.f, 1ull << l); if (r >= 0.f && k < 640) k += snprintf(b + k, sizeof(b) - k, " L%d %.1f", l, (6000.f - r) / 100); }
    }
    Log("%s", b);
}
// Census around a point: for 24 directions the nearest hit of every layer within 200 m.
static void ProbeRound(const float* pos) {
    Log("census at %.0f %.0f %.0f (2.5 m up, nearest hit in m per layer)", pos[0] / 100, pos[1] / 100, pos[2] / 100);
    for (int i = 0; i < 24; i++) {
        const float a = i * 0.261799f, d[3] = { cosf(a), 0.f, sinf(a) }, o[3] = { pos[0], pos[1] + 250.f, pos[2] }; char b[400]; int k = snprintf(b, sizeof(b), "  %3d deg:", i * 15);
        for (int l = 0; l < 32 && k < 350; l++) { const float r = RayDist(o, d, 20000.f, 1ull << l); if (r >= 0.f) k += snprintf(b + k, sizeof(b) - k, " L%d %.0f", l, r / 100); }
        Log("%s", b);
    }
}

static bool Retarget(uintptr_t site, uintptr_t dest); static bool RetargetCall(uintptr_t site, uintptr_t dest);
// Test aid "steps <frames>": who moves the form? The step function FUN_142a01080 calls its parts one after another; every one of those calls gets a wrapper that notes the body's position before and after it.
struct StepMark { float a[4], b[4]; };
struct StepRec { uint8_t* volatile rec; LONG64 pad; StepMark m[24]; };
static const struct { uint32_t site, to; } kStepCalls[] = { { 0x2a010d1, 0x29faf70 }, { 0x2a010e7, 0x29fd1c0 }, { 0x2a010f2, 0x29f4450 }, { 0x2a01108, 0x2a23b20 }, { 0x2a011a7, 0x29ee770 }, { 0x2a01314, 0x29f19c0 }, { 0x2a0146f, 0x29fbae0 },
    { 0x2a0169b, 0x29f2290 }, { 0x2a016a6, 0x29f7050 }, { 0x2a016b1, 0x29ef560 }, { 0x2a016bb, 0x29fcc50 }, { 0x2a016c6, 0x29f3710 }, { 0x2a016d1, 0x29f33c0 }, { 0x2a018e9, 0x29f4e50 }, { 0x2a01912, 0x29f6830 }, { 0x2a01928, 0x29f2600 }, { 0x2a0195b, 0x29ffa30 } };
static const int kStepN = sizeof(kStepCalls) / sizeof(kStepCalls[0]); static StepRec* g_srec = nullptr; static volatile LONG g_srFrames = 0; static float g_srEnd[3];
static void BuildStepWrap(uint8_t* p, StepRec* r, int i, const void* to) {
    Asm a = { p }; StepMark* m = &r->m[i];
    a.b({ 0x48, 0x83, 0xEC, 0x58, 0x48, 0x89, 0x4C, 0x24, 0x40, 0x49, 0xBA }); a.q(r);                                      // sub rsp,58h ; mov [rsp+40h],rcx ; mov r10,rec record
    a.b({ 0x49, 0x3B, 0x0A, 0x75, 0x1D, 0x49, 0xBB }); a.q(m);                                                               // cmp rcx,[r10] ; jne +29 ; mov r11,mark
    a.b({ 0x48, 0x8B, 0x41, 0x20, 0x49, 0x89, 0x03, 0x48, 0x8B, 0x41, 0x28, 0x49, 0x89, 0x43, 0x08, 0x0F, 0x1F, 0x40, 0x00 });   // mov rax,[rcx+20h] ; mov [r11],rax ; mov rax,[rcx+28h] ; mov [r11+8],rax ; nop
    a.b({ 0x48, 0xB8 }); a.q(to); a.b({ 0xFF, 0xD0, 0x48, 0x8B, 0x4C, 0x24, 0x40, 0x49, 0xBA }); a.q(r);                     // mov rax,to ; call rax ; mov rcx,[rsp+40h] ; mov r10,rec record
    a.b({ 0x49, 0x3B, 0x0A, 0x75, 0x1A, 0x49, 0xBB }); a.q(m);                                                               // cmp rcx,[r10] ; jne +26 ; mov r11,mark
    a.b({ 0x4C, 0x8B, 0x51, 0x20, 0x4D, 0x89, 0x53, 0x10, 0x4C, 0x8B, 0x51, 0x28, 0x4D, 0x89, 0x53, 0x18 });                  // the same for the position afterwards, in r10: rax is the result
    a.b({ 0x48, 0x83, 0xC4, 0x58, 0xC3 });
}
static void StepRecOff() {
    if (g_srec) g_srec->rec = nullptr; for (int i = 0; i < kStepN; i++) if (g_srOn >> i & 1) { const uintptr_t at = g_base + kStepCalls[i].site, to = g_base + kStepCalls[i].to; if (!Retarget(at, to)) RetargetCall(at, to); }
    if (g_srOn) Log("steps: recorder off"); g_srOn = 0;
}
static void StepRecOn(int frames) {
    if (!g_srec) { uint8_t* pg = AllocNearPage(); if (!pg) return; memset(pg, 0, 0x1000); g_srec = (StepRec*)(pg + 0xC00); static_assert(sizeof(StepRec) <= 0x400, "step recorder"); for (int i = 0; i < kStepN; i++) BuildStepWrap(pg + i * 0xA0, g_srec, i, (const void*)(g_base + kStepCalls[i].to)); FlushInstructionCache(GetCurrentProcess(), pg, 0x1000); }
    int n = 0; for (int i = 0; i < kStepN; i++) if (!(g_srOn >> i & 1)) {
        const uintptr_t at = g_base + kStepCalls[i].site, to = (uintptr_t)g_srec - 0xC00 + i * 0xA0; int32_t r; memcpy(&r, (const void*)(at + 1), 4); if (*(uint8_t*)at != 0xE8 || at + 5 + r != g_base + kStepCalls[i].to) { Log("steps: unexpected code at exe+0x%x", kStepCalls[i].site); continue; }
        if (Retarget(at, to) || RetargetCall(at, to)) { g_srOn |= 1u << i; n++; } else Log("steps: exe+0x%x cannot be patched", kStepCalls[i].site);
    }
    g_srEnd[0] = 0.f; g_srFrames = frames; Log("steps: recorder on, %d new calls wrapped", n);
}
static void StepRecTick(uint8_t* me) {                       // after the step of the form: what each part did to the position (cm, along x and z; up only when it is large)
    if (!g_srOn) return; uint8_t* rec = *(uint8_t**)(*(uint8_t**)(me + 0xb00) + 0x2f8); if (g_srec->rec != rec) { g_srec->rec = rec; g_srEnd[0] = 0.f; return; } if (g_srFrames <= 0 || InterlockedDecrement(&g_srFrames) <= 0) { StepRecOff(); return; }
    char b[700]; int k = 0; const float* now = (const float*)(rec + 0x20); const float* prev = g_srEnd[0] != 0.f ? g_srEnd : g_srec->m[0].a; const auto part = [&](const char* w, uint32_t f, const float* x, const float* y) { const float dx = y[0] - x[0], dy = y[1] - x[1], dz = y[2] - x[2]; if (dx * dx + dz * dz < 4.f && fabsf(dy) < 12.f) return; if (k < 620) k += snprintf(b + k, sizeof(b) - k, " | %s%x %+.0f %+.0f (up %+.0f)", w, f, dx, dz, dy); };
    for (int i = 0; i < kStepN; i++) { const StepMark& m = g_srec->m[i]; if (m.a[0] == 0.f) continue; part(i ? "before " : "outside, before ", kStepCalls[i].to, prev, m.a); part("", kStepCalls[i].to, m.a, m.b); prev = m.b; }
    part("after the last", 0, prev, now); memcpy(g_srEnd, now, 12); if (k) Log("steps: at %.1f %.1f %.1f%s", now[0] / 100, now[1] / 100, now[2] / 100, b);
}
// Test aid: looks over the country around a point for (a) long clear lanes and (b) places where only the coarse hull (layer 24) is in the way. One row of the grid per frame, so the game does not stall.
static int g_scanRow = -1; static float g_scanAt[3];
static void ScanRow() {
    if (g_scanRow < 0) return; const int kN = 12; const float step = 2500.f; const uint64_t ground = 1ull << 13 | 1ull << 22 | 1ull << 23, real = ground | 1ull << 2 | 1ull << 8 | 1ull << 17 | 1ull << 18, hull = 1ull << 24;
    const int r = g_scanRow - kN; if (++g_scanRow > 2 * kN) { g_scanRow = -1; Log("scan: end"); }
    for (int c = -kN; c <= kN; c++) {
        const float o[3] = { g_scanAt[0] + r * step, g_scanAt[1] + 8000.f, g_scanAt[2] + c * step }, dn[3] = { 0.f, -1.f, 0.f }; const float h = RayDist(o, dn, 16000.f, ground); if (h < 0.f) continue; const float gy = o[1] - h;
        for (int i = 0; i < 8; i++) {
            const float a = i * 0.785398f, d[3] = { cosf(a), 0.f, sinf(a) }, p[3] = { o[0], gy + 300.f, o[2] }; const float R = RayDist(p, d, 20000.f, real), H = RayDist(p, d, 20000.f, hull), rr = R < 0.f ? 20000.f : R, hh = H < 0.f ? 20000.f : H;
            const auto gnd = [&](float m) { const float q[3] = { p[0] + d[0] * m, gy + 6000.f, p[2] + d[2] * m }; const float k = RayDist(q, dn, 12000.f, ground); return k < 0.f ? -9999.f : 6000.f - k; };
            if (rr > 13000.f && hh > 13000.f) { float lo = 0.f, hi = 0.f; for (float m = 1000.f; m < 13000.f; m += 1000.f) { const float g = gnd(m); lo = (std::min)(lo, g); hi = (std::max)(hi, g); } if (hi - lo < 900.f) Log("scan: lane from %.0f %.1f %.0f heading %d: %.0f m clear, ground %.1f .. %.1f m", p[0] / 100, gy / 100, p[2] / 100, i * 45, (std::min)(rr, hh) / 100, lo / 100, hi / 100); }
            if (hh > 400.f && hh < 6000.f && rr > hh + 1200.f) Log("scan: hull from %.0f %.1f %.0f heading %d: hull %.0f m, real %.0f m, ground at hull %+.1f, 8 m behind %+.1f, 16 m behind %+.1f", p[0] / 100, gy / 100, p[2] / 100, i * 45, hh / 100, rr / 100, gnd(hh) / 100, gnd(hh + 800.f) / 100, gnd(hh + 1600.f) / 100);
        }
    }
}

static void ScanStart(const float* p) { memcpy(g_scanAt, p, 12); g_scanRow = 0; Log("scan: start at %.0f %.0f %.0f", p[0] / 100, p[1] / 100, p[2] / 100); }
static uint8_t* MakeStub(void* dest) {
    uint8_t* p = AllocNearPage();
    if (!p) return nullptr;
    const uint8_t jmpAbs[6] = { 0xFF, 0x25, 0, 0, 0, 0 };
    memcpy(p, jmpAbs, 6);
    memcpy(p + 6, &dest, 8);
    FlushInstructionCache(GetCurrentProcess(), p, 14);
    return p;
}

// Replaces a jump's displacement in one atomic store (both sites keep the four
// bytes inside one aligned qword).
static bool Retarget(uintptr_t site, uintptr_t dest) {
    int32_t rel = (int32_t)(dest - (site + 5));
    uintptr_t first = site + 1, qaddr = first & ~(uintptr_t)7;
    if (first - qaddr > 4) return false;
    DWORD old = 0;
    if (!VirtualProtect((void*)qaddr, 8, PAGE_EXECUTE_READWRITE, &old)) return false;
    LONG64 value = *(volatile LONG64*)qaddr;
    memcpy((uint8_t*)&value + (first - qaddr), &rel, 4);
    InterlockedExchange64((volatile LONG64*)qaddr, value);
    VirtualProtect((void*)qaddr, 8, old, &old);
    FlushInstructionCache(GetCurrentProcess(), (void*)site, 5);
    return true;
}

static bool InstallHook() {
    g_original = (UpdateFn)(g_base + kRvaUpdate);
    for (uintptr_t rva : kRvaSites) {
        const uint8_t* s = (const uint8_t*)(g_base + rva);
        int32_t rel; memcpy(&rel, s + 1, 4);
        if (s[0] != 0xE9 || (uintptr_t)(s + 5) + rel != g_base + kRvaUpdate) {
            Log("hook NOT installed: unexpected code at rva 0x%llx (other game version or already hooked)",
                (unsigned long long)rva);
            return false;
        }
    }
    uint8_t* stub = MakeStub((void*)&UpdateHook);
    if (!stub) { Log("hook NOT installed: no memory near the game"); return false; }
    for (uintptr_t rva : kRvaSites)
        if (!Retarget(g_base + rva, (uintptr_t)stub)) {
            Log("hook install failed at rva 0x%llx", (unsigned long long)rva);
            return false;
        }
    Log("hook installed (stub at 0x%llx)", (unsigned long long)stub);
    return true;
}

static void RemoveHook() {
    for (uintptr_t rva : kRvaSites) Retarget(g_base + rva, g_base + kRvaUpdate);
    Log("hook removed");
}

// The call to the spawner tick has its displacement straddling two qwords, so it is
// replaced with one 16-byte compare-exchange on the aligned block that holds it.
static bool RetargetCall(uintptr_t site, uintptr_t dest) {
    int32_t rel = (int32_t)(dest - (site + 5));
    uintptr_t blk = site & ~(uintptr_t)15;
    if (site + 5 - blk > 16) return false;
    DWORD old = 0;
    if (!VirtualProtect((void*)blk, 16, PAGE_EXECUTE_READWRITE, &old)) return false;
    bool ok = false;
    for (int i = 0; i < 1000 && !ok; i++) {
        __declspec(align(16)) LONG64 cur[2], want[2];
        cur[0] = ((volatile LONG64*)blk)[0];
        cur[1] = ((volatile LONG64*)blk)[1];
        want[0] = cur[0]; want[1] = cur[1];
        memcpy((uint8_t*)want + (site + 1 - blk), &rel, 4);
        ok = _InterlockedCompareExchange128((volatile LONG64*)blk, want[1], want[0], cur) != 0;
    }
    VirtualProtect((void*)blk, 16, old, &old);
    FlushInstructionCache(GetCurrentProcess(), (void*)site, 5);
    return ok;
}

static bool g_poolHooked = false;

static bool InstallPoolHook() {
    const uint8_t* s = (const uint8_t*)(g_base + kRvaPoolCall);
    int32_t rel; memcpy(&rel, s + 1, 4);
    if (s[0] != 0xE8 || (uintptr_t)(s + 5) + rel != g_base + kRvaPoolStep) {
        Log("spawner hook NOT installed: unexpected code at the pool update call");
        return false;
    }
    g_poolTickOrig = (PoolTickFn)(g_base + kRvaPoolStep);
    uint8_t* stub = MakeStub((void*)&PoolTickHook);
    if (!stub) { Log("spawner hook NOT installed: no memory near the game"); return false; }
    if (!RetargetCall(g_base + kRvaPoolCall, (uintptr_t)stub)) { Log("spawner hook install failed"); return false; }
    g_poolHooked = true;
    Log("spawner hook installed (stub at 0x%llx)", (unsigned long long)stub);
    return true;
}

static void RemovePoolHook() {
    if (g_poolHooked) RetargetCall(g_base + kRvaPoolCall, g_base + kRvaPoolStep);
    g_poolHooked = false;
    Log("spawner hook removed");
}

// ---------------------------------------------------------------- characters

struct Char {
    uint8_t* b;
    float pos[3], face[3], height;
    uint64_t flags;
    uint32_t hp, maxHp;
    uint8_t team;
    uint32_t ctlVt, recVt;   // vtable RVAs, 0 when dormant
};

static bool ReadChar(uint8_t* b, Char* c) {
    __try {
        if (*(uintptr_t*)(b + 0x8d0) != g_base + kRvaComponentVt) return false;
        c->b = b;
        memcpy(c->pos, b + 0x60, 12);
        memcpy(c->face, b + 0x70, 12);
        c->height = *(float*)(b + 0x30);
        c->flags  = *(uint64_t*)(b + 0x90);
        c->hp     = *(uint32_t*)(b + 0xc8);
        c->maxHp  = *(uint32_t*)(b + 0xd0);
        c->team   = *(b + 0x20b);
        c->ctlVt = c->recVt = 0;
        uint8_t* ctl = *(uint8_t**)(b + 0xb00);
        if (ctl) {
            c->ctlVt = (uint32_t)(*(uintptr_t*)ctl - g_base);
            uint8_t* rec = *(uint8_t**)(ctl + 0x2f8);
            if (rec) c->recVt = (uint32_t)(*(uintptr_t*)rec - g_base);
        }
        return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}

static std::vector<Char> Collect() {
    memset((void*)g_slots, 0, sizeof(g_slots));
    InterlockedExchange(&g_collect, 1);
    Sleep(250);
    InterlockedExchange(&g_collect, 0);
    Sleep(20);
    std::vector<Char> v;
    for (int i = 0; i < kSlots; i++) {
        Char c;
        if (g_slots[i] && ReadChar((uint8_t*)g_slots[i], &c)) v.push_back(c);
    }
    return v;
}

static const Char* FindPlayer(const std::vector<Char>& v) {
    for (const Char& c : v)
        if ((c.flags & 2) && c.team <= 1) return &c;                     // the player's Scout (his team is 1 while transformed, 0 otherwise)
    return nullptr;
}

static float Flat(const float* a, const float* b) {  // horizontal distance, cm
    float dx = a[0] - b[0], dz = a[2] - b[2];
    return sqrtf(dx * dx + dz * dz);
}

static bool Movable(const Char& c) {
    return c.team == 1 && c.hp > 0 && c.ctlVt == kRvaControllerVt && c.recVt == kRvaMotionVt;
}

static void Report() {
    std::vector<Char> v = Collect();
    const Char* p = FindPlayer(v);
    if (!p) {
        Log("report: %zu characters updating, no player (paused, in a menu or not in a mission)", v.size());
        return;
    }
    std::vector<const Char*> t;
    int titans = 0;
    for (const Char& c : v) {
        titans += c.team == 1;
        if (c.team == 1 && c.ctlVt) t.push_back(&c);
    }
    std::sort(t.begin(), t.end(), [&](const Char* a, const Char* b) { return Flat(a->pos, p->pos) < Flat(b->pos, p->pos); });
    Log("report: %zu characters, %d titans, %zu animated. player hp %u/%u at (%.0f, %.0f, %.0f)",
        v.size(), titans, t.size(), p->hp, p->maxHp, p->pos[0], p->pos[1], p->pos[2]);
    for (size_t i = 0; i < t.size() && i < 8; i++)
        Log("  titan %p  %5.0f m  height %4.1f m  hp %u/%u  ctl 0x%x rec 0x%x%s", t[i]->b, Flat(t[i]->pos, p->pos) / 100,
            t[i]->height / 100, t[i]->hp, t[i]->maxHp, t[i]->ctlVt, t[i]->recVt, Movable(*t[i]) ? "" : "  (not movable)");
}

// Asks the game thread to move the character on its next update.
static bool Move(uint8_t* b, const float* to) {
    memcpy(g_target, to, sizeof(g_target));
    InterlockedExchangePointer(&g_pending, b);
    for (int i = 0; i < 50 && g_pending; i++) Sleep(10);
    return InterlockedCompareExchangePointer(&g_pending, nullptr, b) != b;
}

static void LogPosition(const char* when, uint8_t* b) {
    Char c;
    if (ReadChar(b, &c)) Log("  %s: (%.0f, %.0f, %.0f)", when, c.pos[0], c.pos[1], c.pos[2]);
}

static uint8_t* g_titan = nullptr;  // the Titan last brought to you

// undo=true is a self-test: move, check, and put the Titan straight back.
static void Bring(bool undo) {
    std::vector<Char> v = Collect();
    const Char* p = FindPlayer(v);
    if (!p) { Log("bring: no player found (%zu characters updating)", v.size()); return; }

    std::vector<const Char*> near1;
    for (const Char& c : v)
        if (Movable(c) && Flat(c.pos, p->pos) >= 1.5f * (std::max)(1200.f, c.height))  // not already next to you
            near1.push_back(&c);
    std::sort(near1.begin(), near1.end(), [&](const Char* a, const Char* b) { return Flat(a->pos, p->pos) < Flat(b->pos, p->pos); });
    if (near1.empty()) { Log("bring: no animated Titan to bring"); return; }

    float fx = p->face[0], fz = p->face[2];
    float len = sqrtf(fx * fx + fz * fz);
    if (len < 0.1f) { fx = 0; fz = 1; len = 1; }

    // Some Titans ignore the move (the game pushes them straight back), so check and try the next.
    for (size_t i = 0; i < near1.size() && i < 6; i++) {
        const Char& t = *near1[i];
        float gap = (std::max)(1200.f, t.height);
        float to[3] = { p->pos[0] + fx / len * gap,
                        (std::max)(p->pos[1], t.pos[1]),  // never below ground; the game settles the height
                        p->pos[2] + fz / len * gap };
        Log("bring%s: titan %p from %.0f m away, (%.0f, %.0f, %.0f) -> (%.0f, %.0f, %.0f)", undo ? " (self-test)" : "",
            t.b, Flat(t.pos, p->pos) / 100, t.pos[0], t.pos[1], t.pos[2], to[0], to[1], to[2]);
        if (!Move(t.b, to)) { Log("  it did not update, trying the next one"); continue; }
        Sleep(150);
        Char now;
        if (!ReadChar(t.b, &now) || Flat(now.pos, to) > 600.f) {
            LogPosition("did not get there", t.b);
            Move(t.b, t.pos);
            continue;
        }
        g_titan = t.b;
        LogPosition("arrived", t.b);
        if (undo) {
            Sleep(350);
            bool ok = Move(t.b, t.pos);
            Sleep(200); LogPosition(ok ? "put back" : "put back FAILED", t.b);
        }
        return;
    }
    Log("bring: none of the nearest Titans could be moved");
}

// Camera onto the Titan you brought (or the nearest one), and back again.
static void ToggleFollow() {
    if (g_follow) {
        g_follow = nullptr;
        Log("follow: off after %ld frames, camera back on your Scout", g_followFrames);
        return;
    }
    std::vector<Char> v = Collect();
    const Char* p = FindPlayer(v);
    if (!p) { Log("follow: no player found"); return; }
    const Char* pick = nullptr;
    for (const Char& c : v)
        if (c.b == g_titan && Movable(c)) pick = &c;
    if (!pick)
        for (const Char& c : v)
            if (Movable(c) && (!pick || Flat(c.pos, p->pos) < Flat(pick->pos, p->pos))) pick = &c;
    if (!pick) { Log("follow: no Titan to follow"); return; }
    InterlockedExchange(&g_followFrames, 0);
    g_follow = pick->b;
    Log("follow: on, titan %p, height %.1f m", pick->b, pick->height / 100);
}

// Reads the type id from spawn.txt (a plain number); 520 (a 5.9 m Titan) if missing.
// An optional second number is the spawn distance in metres (default 18).
static int ReadSpawnType() {
    int type = 741;
    g_spawnGapM = 50.f;
    g_spawnGroup = 0;
    FILE* f = nullptr;
    if (fopen_s(&f, kSpawnPath, "r") == 0 && f) {
        int v = 0, grp = 0;
        float gm = 0;
        int n = fscanf_s(f, "%d %f %d", &v, &gm, &grp);
        if (n >= 1) type = v;
        if (n >= 2 && gm >= 5.f && gm <= 500.f) g_spawnGapM = gm;
        if (n >= 3 && grp >= 1 && grp < 500) g_spawnGroup = grp;
        fclose(f);
    }
    if (g_shifterType) { type = (int)g_shifterType; g_spawnGroup = NativeGroup(type); }          // a shifter chosen with "shifter <name>" / F11 overrides spawn.txt
    return type;
}

static void LogDetail(const char* when, uint8_t* c) {
    __try {
        Char ch;
        if (!ReadChar(c, &ch)) { Log("  %s: %p is not a readable character", when, c); return; }
        Log("  %s: %p type %u kind %u body %u ids +4c %u +4e %u idx %u team %u hp %u/%u height %.0f flags 0x%llx pos (%.0f, %.0f, %.0f) ctl 0x%x rec 0x%x",
            when, c, *(uint16_t*)(c + 0x44), *(uint16_t*)(c + 0x46), *(uint16_t*)(c + 0x48), *(uint16_t*)(c + 0x4c),
            *(uint16_t*)(c + 0x4e), *(uint16_t*)(c + 0xb48),
            ch.team, ch.hp, ch.maxHp, ch.height, (unsigned long long)ch.flags, ch.pos[0], ch.pos[1], ch.pos[2], ch.ctlVt, ch.recVt);
    } __except (EXCEPTION_EXECUTE_HANDLER) { Log("  %s: fault reading %p", when, c); }
}

static void* PoolOf(uint8_t* character) {
    __try { return *(void**)(character + 0xae0); } __except (EXCEPTION_EXECUTE_HANDLER) { return nullptr; }
}

static void LogPoolCounts(const char* when, void* pool) {
    __try {
        uint8_t* l0 = *(uint8_t**)pool;
        uint8_t* l1 = *(uint8_t**)((uint8_t*)pool + 8);
        Log("  %s: character lists %llu + %llu", when, (unsigned long long)*(uint64_t*)(l0 + 0xaf0),
            (unsigned long long)*(uint64_t*)(l1 + 0xaf0));
    } __except (EXCEPTION_EXECUTE_HANDLER) { Log("  %s: fault reading the pool", when); }
}

// Creates one character of the type in spawn.txt in front of you, through the game's own spawn calls.
static bool g_spawnSameFacing = false;
static float g_gapOverrideM = -1.f;                  // >0: spawn this many metres in front of the player instead of spawn.txt's gap (transformation)
static void SpawnTest(bool quiet = false) {
    const int type = ReadSpawnType();
    if (g_gapOverrideM > 0.f) g_spawnGapM = g_gapOverrideM;
    if (type < 0 || type >= 0x47e) { Log("spawn: type %d is outside the type table", type); return; }
    if (!g_poolHooked) { Log("spawn: the spawner hook is not installed"); return; }
    std::vector<Char> v = Collect();
    const Char* p = FindPlayer(v);
    if (!p) { Log("spawn: no player found (%zu characters updating)", v.size()); return; }

    float fx = p->face[0], fz = p->face[2];
    float len = sqrtf(fx * fx + fz * fz);
    if (len < 0.1f) { fx = 0; fz = 1; len = 1; }
    fx /= len; fz /= len;
    const float gap = g_spawnGapM * 100.f;  // distance in front of you (default 18 m, from spawn.txt)
    g_spawnPos[0] = p->pos[0] + fx * gap; g_spawnPos[1] = p->pos[1] + 300.f;
    g_spawnPos[2] = p->pos[2] + fz * gap; g_spawnPos[3] = 1.f;
    const float sgn = g_spawnSameFacing ? 1.f : -1.f;    // spawn tests face the player; a transformation faces the way the Scout looks
    g_spawnFace[0] = sgn * fx; g_spawnFace[1] = 0; g_spawnFace[2] = sgn * fz; g_spawnFace[3] = 0;
    g_spawnType = (uint16_t)type;
    g_spawnPool = PoolOf(p->b);
    Log("spawn: type %d (type row group %u%s) at (%.0f, %.0f, %.0f), player at (%.0f, %.0f, %.0f), pool %p", type,
        (unsigned)TypeGroup((uint16_t)type), g_spawnGroup ? ", will be overridden" : "",
        g_spawnPos[0], g_spawnPos[1], g_spawnPos[2], p->pos[0], p->pos[1], p->pos[2], g_spawnPool);
    if (g_spawnGroup) Log("spawn: group override -> %d", (int)g_spawnGroup);
    LogPoolCounts("before", g_spawnPool);

    InterlockedExchange(&g_spawnState, 1);
    for (int i = 0; i < 300 && g_spawnState != 2; i++) Sleep(10);
    if (g_spawnState != 2) {
        InterlockedCompareExchange(&g_spawnState, 0, 1);
        Log("spawn: the game did not run the spawner tick within 3 s (state %ld), nothing created", g_spawnState);
        return;
    }
    InterlockedExchange(&g_spawnState, 0);
    Log("spawn: %s (reached stage %d of 5: 1 alloc, 2 fields, 3 set type, 4 finish)", g_spawnWhy, g_stage);
    if (g_excCode)
        Log("  exception 0x%08lx at %p (image+0x%llx), info 0x%llx 0x%llx", g_excCode, (void*)g_excAddr,
            (unsigned long long)(g_excAddr - g_base), (unsigned long long)g_excInfo[0], (unsigned long long)g_excInfo[1]);
    uint8_t* c = g_spawned;
    LogPoolCounts("after", g_spawnPool);
    if (!c) return;
    if (quiet) return;
    LogDetail("just created", c);
    Sleep(500);  LogDetail("after 0.5 s", c);
    Sleep(2000); LogDetail("after 2.5 s", c);
    // Is it being updated like the others?
    std::vector<Char> after = Collect();
    bool seen = false;
    for (const Char& ch : after) seen |= ch.b == c;
    Log("  %s by the game's character update (%zu characters updating); type row group now %u", seen ? "UPDATED" : "NOT updated",
        after.size(), (unsigned)TypeGroup(g_spawnType));
    Log("  guard: %ld null reads skipped so far at exe+0x%llx, %ld other access violations logged", g_guardHits,
        (unsigned long long)kGuardRva, g_vehUnknown);
}

// Registers and loads the profile of the type in spawn.txt, then reports what changed. Creates no character.
static void PreloadTest() {
    const int type = ReadSpawnType();
    if (type < 0 || type >= 0x47e) { Log("preload: type %d is outside the type table", type); return; }
    if (!g_poolHooked) { Log("preload: the spawner hook is not installed"); return; }
    uint8_t* rm = Manager();
    if (!rm) { Log("preload: no resource manager (not inside a mission?)"); return; }
    uint16_t profile = ProfileOfType((uint16_t)type);
    Log("preload: type %d -> profile %u", type, profile);
    if (profile >= 0x83d) return;
    // The blocking resolve livelocked the game thread for a Titan-body type (NOTES section 19). Refuse those.
    uint16_t body = 0xffff;
    __try {
        uint8_t* db = DbPtr();
        uint32_t ti = *(uint32_t*)(g_base + kRvaTypeTableIdx);
        uint8_t* data = *(uint8_t**)(*(uint8_t**)(db + 0xa40 + (uintptr_t)ti * 8) + 0x20);
        if (data) body = *(uint16_t*)(data + (uintptr_t)type * 0x24 + 0x0e);
    } __except (EXCEPTION_EXECUTE_HANDLER) { body = 0; }
    if (body < 0x456) {
        Log("preload: refused. Type %d has a Titan-sized body (id %u); the blocking resolve froze the game for these. Use the apreload event.",
            type, body);
        return;
    }
    LogRegistry("before", rm, profile);

    g_preType = (uint16_t)type;
    DWORD t0 = GetTickCount();
    InterlockedExchange(&g_preState, 1);
    // The resolve blocks the game thread while models load; give it up to 60 s.
    for (int i = 0; i < 6000 && g_preState != 2; i++) Sleep(10);
    if (g_preState != 2) {
        Log("preload: the game thread has not finished after 60 s (state %ld, stage %d). Not touching anything further.",
            g_preState, g_preStage);
        return;
    }
    InterlockedExchange(&g_preState, 0);
    Log("preload: %s (stage %d of 5: 1 lookup, 2 type preload, 3 register, 4 load, 5 done), took %lu ms", g_preWhy, g_preStage,
        GetTickCount() - t0);
    if (g_preExc)
        Log("  exception 0x%08lx at %p (image+0x%llx)", g_preExc, (void*)g_preExcAddr,
            (unsigned long long)(g_preExcAddr - g_base));
    LogRegistry("after", rm, profile);
}

// One line per profile in the set: registry state and the loader state of its model. Returns true when every
// model that exists is loaded (state 2). `line` receives a compact form used to log only changes.
static bool AsyncSnapshot(char* line, size_t n) {
    bool ready = true;
    size_t w = 0;
    line[0] = 0;
    uint8_t* rm = Manager();
    uint8_t* set = rm ? *(uint8_t**)(rm + 0x1b0) : nullptr;
    for (int i = 0; i < g_apIdN; i++) {
        const uint16_t p = g_apIds[i];
        Entry e = set ? FindEntry(set, p) : Entry{ false, 0, 0, nullptr };
        uint16_t m = 0;
        const bool hasModel = ModelOf(p, &m);
        int st = -1; bool res = false, fut = false;
        const bool ok = hasModel && LoaderEntry(m, &st, &res, &fut);
        if (hasModel && (!ok || st != 2)) ready = false;
        const uint8_t anim = AnimOf(p);
        int ast = -1, arefs = 0; bool ares = false;
        const bool aok = AnimEntry(anim, &ast, &ares, &arefs);
        if (!aok || ast != 2) ready = false;
        if (w < n)
            w += snprintf(line + w, n - w, " [p%u %s flag%u", p, e.found ? "reg" : "NOREG", e.loaded);
        if (w < n) {
            if (!hasModel) w += snprintf(line + w, n - w, " no-model");
            else if (!ok) w += snprintf(line + w, n - w, " m%u unreadable", m);
            else w += snprintf(line + w, n - w, " m%u state%d%s%s", m, st, res ? " result" : "", fut ? " future" : "");
        }
        if (w < n) {
            if (!aok) w += snprintf(line + w, n - w, " anim%u unreadable]", anim);
            else w += snprintf(line + w, n - w, " anim%u state%d refs%d%s]", anim, ast, arefs, ares ? " result" : "");
        }
    }
    return ready;
}

// Registers the profile of the type in spawn.txt through requests only, then watches the loader from this thread
// while the game keeps running. When every model is loaded it marks the profiles loaded. Creates no character.
static volatile LONG g_preloadOk = 0;                // set when the Eren's profiles are loaded and marked (async preload finished)
static bool SpawnerRuns() { const LONG a = g_poolTicks; for (int i = 0; i < 40; i++) { Sleep(10); if (g_poolTicks - a >= 2) return true; } return false; }
// The 3D models stream in on their own, later than the motion bank. A character created before that gets an instance without a body and stays invisible for good (NOTES 50).
// 2 = every model of the profile and its linked profiles is there, 1 = only his own, 0 = not even that.
static int ModelsReady(uint16_t profile) {
    uint16_t ids[8]; int n = 0; ids[n++] = profile; bool own = false, all = true;
    for (int i = 0; i < n; i++) {
        __try { uint8_t* row = ProfileRow(ids[i]); if (!row) continue; for (int k = 0; k < 4; k++) { const uint16_t l = *(uint16_t*)(row + 0x54 + k * 2); if (l >= 0x83d) continue; bool have = false; for (int j = 0; j < n; j++) have |= ids[j] == l; if (!have && n < 8) ids[n++] = l; } } __except (EXCEPTION_EXECUTE_HANDLER) {}
        uint16_t m = 0; int st = -1; bool res = false, fut = false; const bool ok = !ModelOf(ids[i], &m) || (LoaderEntry(m, &st, &res, &fut) && st == 2 && res);
        if (i == 0) own = ok; if (!ok) all = false;
    }
    return own ? (all ? 2 : 1) : 0;
}
static bool NativeLoad(int type, int group) {
    uint8_t* rm = Manager(); if (!rm || !g_poolHooked) return false;
    if (type == kTypeFalco) SetTypeGroup((uint16_t)type, (uint16_t)group); const uint16_t profile = ProfileOfType((uint16_t)type);
    Log("native load: type %d, own motion group %d (bank %s), profile %u, loader state 0x%02x", type, group, BankLoaded(group) ? "already loaded" : "not loaded", (unsigned)profile, (unsigned)*(rm + 0xb4));
    const DWORD t0 = GetTickCount();
    for (;;) {
        g_natType = (uint16_t)type; g_natGroup = (uint16_t)group;
        InterlockedExchange(&g_natState, 1);
        for (int i = 0; i < 300 && g_natState != 2; i++) Sleep(10);
        if (g_natState != 2) { InterlockedCompareExchange(&g_natState, 0, 1); Log("native load: the game tick did not run"); return false; }
        InterlockedExchange(&g_natState, 0);
        if (g_natStage != 0 || GetTickCount() - t0 > 10000 || strcmp(g_natWhy, "the loader is busy")) break;
        Sleep(250);
    }
    if (g_natStage != 5) { Log("native load: %s (stage %d, exception 0x%08lx at image+0x%llx)", g_natWhy, g_natStage, g_apExc, (unsigned long long)(g_apExc ? g_apExcAddr - g_base : 0)); return false; }
    bool ok = false; DWORD bankAt = 0;
    while (GetTickCount() - t0 < 45000) {
        Sleep(100);
        uint8_t* set = *(uint8_t**)(rm + 0x1b0);
        const Entry e = FindEntry(set, profile);
        if (!(*(rm + 0xb4) & 2) && BankLoaded(group) && e.found && e.loaded) {
            if (!bankAt) bankAt = GetTickCount(); const int mr = ModelsReady(profile);
            if (mr == 2 || (mr == 1 && GetTickCount() - bankAt > 6000)) { ok = true; break; }
            if (GetTickCount() - bankAt > 25000) { Log("native load: the 3D model of profile %u does not arrive", (unsigned)profile); break; }
        }
        if (!(*(rm + 0xb4) & 2) && GetTickCount() - t0 > 3000 && !BankLoaded(group)) break;
    }
    Log("native load: %s after %.1f s (the 3D model came %.1f s after the animations; bank %d %s, loader state 0x%02x)", ok ? "READY" : "FAILED", (GetTickCount() - t0) / 1000.0, bankAt ? (GetTickCount() - bankAt) / 1000.0 : 0.0, group, BankLoaded(group) ? "loaded" : "missing", (unsigned)*(rm + 0xb4));
    return ok;
}
static void AsyncPreloadTest() {
    const int type = ReadSpawnType();
    if (!SpawnerRuns()) { Log("preload: no battle is running (or the game is paused), game mode %d, nothing loaded", GameMode()); return; }
    if (g_shifterType && NativeGroup(type) != 101) {
        if (NativeLoad(type, NativeGroup(type))) { InterlockedExchange(&g_preloadOk, 1); return; }
        InterlockedExchange(&g_nativeBad, type);
        Log("native load: falling back to the ordinary Titan motion set for type %d", type);
    }
    if (type < 0 || type >= 0x47e) { Log("apreload: type %d is outside the type table", type); return; }
    if (!g_poolHooked) { Log("apreload: the spawner hook is not installed"); return; }
    uint8_t* rm = Manager();
    if (!rm) { Log("apreload: no resource manager (not inside a mission?)"); return; }
    const uint16_t profile = ProfileOfType((uint16_t)type);
    if (profile >= 0x83d) { Log("apreload: type %d has no profile", type); return; }
    BuildIdSet(profile);
    Log("apreload: type %d -> profile %u, %d profiles in the set (the profile and the ones linked to it)", type, profile, g_apIdN);
    char line[700], last[700];
    AsyncSnapshot(line, sizeof(line));
    Log("  before:%s", line);

    // 1. requests, on the game thread, inside the spawner tick (3 s to get there; the tick does not run while paused)
    g_apType = (uint16_t)type;
    InterlockedExchange(&g_animPump, 1);            // from now the tick also pumps the animation loader once a frame
    InterlockedExchange(&g_apState, 1);
    for (int i = 0; i < 300 && g_apState != 2; i++) Sleep(10);
    if (g_apState != 2) {
        InterlockedCompareExchange(&g_apState, 0, 1);
        InterlockedExchange(&g_animPump, 0);
        Log("apreload: the game did not run the spawner tick within 3 s (state %ld), nothing requested", g_apState);
        return;
    }
    InterlockedExchange(&g_apState, 0);
    Log("apreload: %s (stage %d of 5: 1 lookup, 2 type preload, 3 register, 4 animation sets, 5 done)", g_apWhy, g_apStage);
    if (g_apExc)
        Log("  exception 0x%08lx at %p (image+0x%llx)", g_apExc, (void*)g_apExcAddr, (unsigned long long)(g_apExcAddr - g_base));
    if (g_apStage != 5) { InterlockedExchange(&g_animPump, 0); return; }
    bool ready = AsyncSnapshot(line, sizeof(line));
    Log("  requested:%s", line);

    // 2. watch for up to 30 s; log only changes
    const DWORD t0 = GetTickCount();
    strcpy_s(last, line);
    while (!ready && GetTickCount() - t0 < 30000) {
        Sleep(200);
        ready = AsyncSnapshot(line, sizeof(line));
        if (strcmp(line, last) != 0) {
            Log("  +%.1f s:%s", (GetTickCount() - t0) / 1000.0, line);
            strcpy_s(last, line);
        }
    }
    InterlockedExchange(&g_animPump, 0);
    // The profiles may still carry a loaded flag from an earlier run: on failure take it away again, so the game keeps
    // discarding the type instead of keeping a character whose resources are not all there.
    g_markValue = ready ? 1 : 0;
    if (!ready) Log("apreload: not everything loaded after 30 s; clearing the loaded flags, nothing spawned. The game thread was never blocked.");
    else Log("apreload: every model and animation set is loaded after %.1f s", (GetTickCount() - t0) / 1000.0);

    // 3. set or clear the loaded flags, on the game thread
    InterlockedExchange(&g_markState, 1);
    for (int i = 0; i < 300 && g_markState != 2; i++) Sleep(10);
    if (g_markState != 2) {
        InterlockedCompareExchange(&g_markState, 0, 1);
        Log("apreload: the game did not run the spawner tick within 3 s, loaded flags not changed");
        return;
    }
    InterlockedExchange(&g_markState, 0);
    AsyncSnapshot(line, sizeof(line));
    Log("apreload: %s %d profiles:%s", ready ? "marked loaded" : "cleared", g_markCount, line);
    if (ready) { InterlockedExchange(&g_preloadOk, 1); Log("apreload: done. Send the spawn event now to create the character."); }
}

// ---------------------------------------------------------------- fault guard
//
// NOTES section 24: FUN_1429d6790 (exe+0x29d6790) reads *(uint*)(lVar7 + 0x80) where lVar7 = *(*(actor+0x2d0)+0x20). That is
// null for the Eren Titan and the game died on `mov eax,[r8+0x80]` at exe+0x29d68b7. This vectored handler lets exactly that
// instruction continue as if the read returned 0 (the flag it tests is then clear), and logs any other access violation
// inside the exe before the game's own handling takes over. It writes the log line without the log lock on purpose.
static PVOID g_veh = nullptr;

static LONG CALLBACK GuardVeh(EXCEPTION_POINTERS* ep) {
    const EXCEPTION_RECORD* r = ep->ExceptionRecord;
    if (r->ExceptionCode != EXCEPTION_ACCESS_VIOLATION) return EXCEPTION_CONTINUE_SEARCH;
    const uintptr_t ip = (uintptr_t)r->ExceptionAddress;
    if (ip == g_base + kGuardRva && r->NumberParameters >= 2 && r->ExceptionInformation[0] == 0 &&
        r->ExceptionInformation[1] == 0x80 && ep->ContextRecord->R8 == 0) {
        static const uint8_t expect[7] = { 0x41, 0x8b, 0x80, 0x80, 0x00, 0x00, 0x00 };   // mov eax, [r8+0x80]
        if (memcmp((const void*)ip, expect, 7) == 0) {
            ep->ContextRecord->Rax = 0;
            ep->ContextRecord->Rip += 7;
            InterlockedIncrement(&g_guardHits);
            return EXCEPTION_CONTINUE_EXECUTION;
        }
    }
    if (ip >= g_base && ip < g_base + 0x4400000 && g_vehUnknown < 20 && g_log != INVALID_HANDLE_VALUE) {
        InterlockedIncrement(&g_vehUnknown);
        const CONTEXT* c = ep->ContextRecord;
        char line[512]; SYSTEMTIME st; GetLocalTime(&st);
        int n = _snprintf_s(line, sizeof(line), _TRUNCATE,
            "[%02d:%02d:%02d.%03d] VEH: access violation (%s 0x%llx) at exe+0x%llx; rax=%llx rcx=%llx rdx=%llx rbx=%llx rsi=%llx rdi=%llx r8=%llx r9=%llx\r\n",
            st.wHour, st.wMinute, st.wSecond, st.wMilliseconds,
            r->NumberParameters > 0 && r->ExceptionInformation[0] == 1 ? "write" : "read",
            (unsigned long long)(r->NumberParameters > 1 ? r->ExceptionInformation[1] : 0), (unsigned long long)(ip - g_base),
            (unsigned long long)c->Rax, (unsigned long long)c->Rcx, (unsigned long long)c->Rdx, (unsigned long long)c->Rbx,
            (unsigned long long)c->Rsi, (unsigned long long)c->Rdi, (unsigned long long)c->R8, (unsigned long long)c->R9);
        if (n > 0) { DWORD w = 0; WriteFile(g_log, line, (DWORD)n, &w, nullptr); }
    }
    return EXCEPTION_CONTINUE_SEARCH;
}

// ---------------------------------------------------------------- virtual controller (NOTES sections 36 and 37)
//
// Every character's motion is chosen by the game's motion state machine from an INPUT OBJECT (pointer at controller+0x370): a movement direction,
// a stick strength and bit words. FUN_142aa0900(cmd, ctx) copies it into the command bits once per character per frame; ctx+0x10 is the controller
// and *(ctx+0x38) the input object. The AI writes that object before this point, so a hook on FUN_142aa0900 overwrites it after the AI and
// before the state machine reads it. Two controllers are touched, and only while drive mode is on: the driven Eren gets keyboard input (WASD relative
// to the camera, Shift = run), and the player's Scout gets its movement input cleared so it stands still.
static const uintptr_t kRvaInputRead = 0x2aa0900;
static bool GameHasFocus();

volatile LONG g_drive = 0;
static uint8_t* volatile g_driveCtl = nullptr;
static uint8_t* volatile g_playerCtl = nullptr;
static volatile uint16_t g_driveType = 0, g_playerType = 0;
static volatile LONG g_driveFrames = 0, g_freezeFrames = 0, g_inputFaults = 0;
static volatile LONG g_driveMoving = 0;

// Options for drive mode, read from mod\drive.txt when it is switched on: "<team> <pin>". team = the team value written into the Eren (255 = neutral,
// 0 = the Scouts' team, 1 = Titans, -1 = leave alone); pin = 1 keeps the Scout on the Eren's position and at full health, so the game keeps drawing and loading
// the world around the Eren and nothing the Titans do can end the mission (NOTES section 38).
#define kDrivePath DataPath("drive.txt")
static int g_driveTeam = 255;
static int g_drivePin = 1;
static uint8_t* volatile g_driveChar = nullptr;
static int g_savedTeam = -1;
static volatile LONG g_pinFrames = 0;
static volatile float g_parkOff[2] = { 0.f, 0.f };   // world offset (x, z) of the parked Scout from the Titan; set from the camera when the transformation starts
static float g_trail[512][3];                              // the driven Titan's footsteps (cm): the Scout stands on the ground where the Titan walked g_parkBack cm ago (NOTES 43c)
static int g_trailN = 0, g_trailHead = 0;
static float g_trailPrevY = 0.f;
static volatile LONG g_jumping = 0;                        // the form is in the air: no footsteps for the Scout to stand on
static volatile LONG g_hopFar = 7500;                      // cm: farther from the Titan than this and the Scout hops onto the trail (script "hop <cm>")
static volatile LONG g_trailLiftCm = 60;                  // the Scout stands this much above the Titan's footstep (the Titan's feet sit ~17 cm below the ground a human stands on; script "lift <cm>")
#define g_trailLift ((float)g_trailLiftCm)
static volatile LONG g_parkBack = 3500;                 // cm the Scout is parked behind the Titan, away from the camera's view direction (script command "park")
static volatile LONG g_hideDepth = 0;       // cm below the Eren at which the pinned Scout is kept, out of sight inside the ground (0 = on the Eren)

// Every change of the derived command bits (cmd+0x00 / +0x08 / +0x10, written by FUN_142aa0d60 just before the hook) and of the Eren's current motion is kept,
// so the log shows what made the AI start an attack.
struct CmdSample { DWORD tick; uint64_t b0, b1, b2, inst; LONG moving; uint32_t id; uint64_t tgt; };
static CmdSample g_ring[512];
static volatile LONG g_ringHead = 0;

static uint16_t CtlType(uint8_t* ctl) { return *(uint16_t*)(ctl + 0x36); }
static uint16_t CharType(uint8_t* b) {
    __try { return *(uint16_t*)(b + 0x44); } __except (EXCEPTION_EXECUTE_HANDLER) { return 0xffff; }
}
// Writes the team byte of a character (char+0x20B) and its controller's copy (ctl+0x90); returns the old value or -1.
static int SetTeam(uint8_t* ch, int team) {
    __try {
        const int old = *(ch + 0x20b);
        *(ch + 0x20b) = (uint8_t)team;
        uint8_t* ctl = *(uint8_t**)(ch + 0xb00);
        if (ctl) *(ctl + 0x90) = (uint8_t)team;
        return old;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return -1; }
}

// Leaves the AI's stick / bits alone except for what a keyboard would write; see section 36 for the layout.
static void WriteMove(uint8_t* inp, const float dir[2], float mag, bool moving) {
    for (int off : { 0x80, 0x88, 0x90, 0x98, 0xa0, 0xa8, 0xc8, 0xf8, 0x100 }) *(uint64_t*)(inp + off) = 0;
    const uint64_t kMoveBits = 0x1180;
    const uint64_t held = moving ? kMoveBits : 0;
    *(uint64_t*)(inp + 0x88) = held;
    *(uint64_t*)(inp + 0xe0) = ~held;
    *(uint64_t*)(inp + 0xe8) = ~held;
    *(uint64_t*)(inp + 0xf0) = ~(uint64_t)0;
    const float dv[4] = { dir[0], 0.f, dir[1], 0.f };
    const float sv[4] = { dir[0] * mag, 0.f, dir[1] * mag, 0.f };
    memcpy(inp + 0x30, dv, 16); memcpy(inp + 0x40, dv, 16); memcpy(inp + 0x70, dv, 16);
    memcpy(inp + 0x50, sv, 16); memcpy(inp + 0x60, sv, 16);
    ((float*)(inp + 0xd0))[0] = mag; ((float*)(inp + 0xd0))[1] = mag;
}

// Moves the Scout's motion record onto the Eren's, vectors +0x20..+0xD0 together (the same shift the Bring test uses), and refills the Scout's health.
static uint8_t* g_graceScout = nullptr; static int g_graceTeam = 0; static DWORD g_graceUntil = 0; static const DWORD kGraceMs = 4000;
// Controller of the horse the Scout sits on (char+0xB38, linked both ways), nullptr on foot. The horse carries him: moving only the Scout's own record does nothing while he rides.
static uint8_t* HorseCtl(uint8_t* scout) {
    __try {
        uint8_t* h = scout ? *(uint8_t**)(scout + 0xb38) : nullptr;
        if ((uintptr_t)h < 0x10000000000ull || (uintptr_t)h > 0x7ff000000000ull || *(uintptr_t*)(h + 0x8d0) != g_base + kRvaComponentVt || *(uint8_t**)(h + 0xb38) != scout) return nullptr;
        uint8_t* hc = *(uint8_t**)(h + 0xb00);
        return hc && *(uintptr_t*)hc == g_base + kRvaControllerVt ? hc : nullptr;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return nullptr; }
}
static void ShiftMotion(uint8_t* ctl, const float* d) {
    uint8_t* rec = *(uint8_t**)(ctl + 0x2f8);
    if (!rec || *(uintptr_t*)rec != g_base + kRvaMotionVt) return;
    for (int off = 0x20; off <= 0xd0; off += 0x10) { float* v = (float*)(rec + off); for (int i = 0; i < 3; i++) v[i] += d[i]; }
    float* m = (float*)(rec + 0x250); for (int i = 0; i < 3; i++) m[i] += d[i];   // world matrix translation, see ApplyMove
    ShiftRecordB(ctl, d);
}
static void PinScout(uint8_t* pctl) {
    uint8_t* ech = g_driveChar;
    uint8_t* ectl = ech ? *(uint8_t**)(ech + 0xb00) : nullptr;
    if (!ectl) return;
    uint8_t* erec = *(uint8_t**)(ectl + 0x2f8);
    uint8_t* prec = *(uint8_t**)(pctl + 0x2f8);
    if (!erec || !prec || *(uintptr_t*)erec != g_base + kRvaMotionVt || *(uintptr_t*)prec != g_base + kRvaMotionVt) return;
    const float* ep = (const float*)(erec + 0x20);
    float* pp = (float*)(prec + 0x20);
    {   // the Eren's record can hold stale coordinates (a new Titan's first frames, a deactivated one): only pin to a record that agrees with the character's own position
        const float* cp = (const float*)(ech + 0x60);
        if (fabsf(cp[0] - ep[0]) > 3000.f || fabsf(cp[2] - ep[2]) > 3000.f || fabsf(cp[1] - ep[1]) > 3000.f) return;
    }
    // Grounded parking (park <cm> with hide 0): the Scout keeps standing on the ground at a spot behind the Titan and only follows him horizontally. A Scout held in the AIR (even 15 m up)
    // is "falling" for the game (vertical velocity at terminal speed): after a few seconds the game fades the screen to black and respawns him hundreds of metres away (NOTES 43b).
    float d[3] = { 0.f, 0.f, 0.f };
    if (g_scoutSleep) {                                    // asleep he neither falls nor collides: he is simply where the Titan is (no leash, no streaming distance, nothing left behind)
        d[0] = ep[0] - pp[0]; d[1] = ep[1] - pp[1]; d[2] = ep[2] - pp[2];
        float* vel = (float*)(prec + 0x170); vel[0] = vel[1] = vel[2] = 0.f;
        if (uint8_t* rb = *(uint8_t**)(pctl + 0x390)) if (*(uintptr_t*)rb == g_base + kRvaMotionVt) { float* vb = (float*)(rb + 0x30); vb[0] = vb[1] = vb[2] = 0.f; }
    } else if (g_parkBack != 0 && g_hideDepth == 0) {
        // TRAIL PARKING: the Scout stands on real ground and is left to the physics in height (a Scout held in the air, or teleported to the Titan's own height every frame, is "falling" or "stuck"
        // for the game and gets respawned after a few seconds with a black screen, NOTES 43c). The Titan leaves footsteps; they are the places the Scout may stand on.
        const int last = (g_trailHead + 511) & 511;
        const bool settled = fabsf(ep[1] - g_trailPrevY) < 40.f;                          // not falling: a spawn in mid-air or a drop is no footstep
        g_trailPrevY = ep[1];
        if (settled && !g_jumping && (g_trailN == 0 || fabsf(g_trail[last][0] - ep[0]) + fabsf(g_trail[last][2] - ep[2]) > 150.f)) {
            g_trail[g_trailHead][0] = ep[0]; g_trail[g_trailHead][1] = ep[1]; g_trail[g_trailHead][2] = ep[2];
            g_trailHead = (g_trailHead + 1) & 511; if (g_trailN < 512) g_trailN++;
        }
        // The Scout follows horizontally on the footstep that is at least g_parkBack cm behind the Titan (the game pulls a Titan back when the Scout is more than ~45 m away, and a Scout
        // 35 m behind a Titan that is 22 m tall is behind the camera, so he is out of sight). Height is left to the physics: only a big mismatch (a ledge) puts him onto the footstep.
        const float need2 = (float)g_parkBack * (float)g_parkBack;
        const float* T = nullptr;
        for (int i = 0; i < g_trailN; i++) {
            const float* sp = g_trail[(g_trailHead + 511 - i) & 511];
            const float ddx = sp[0] - ep[0], ddz = sp[2] - ep[2];
            if (ddx * ddx + ddz * ddz >= need2) { T = sp; break; }
        }
        static float near_[3];
        if (!T) {                                          // no footsteps that far back yet: the momentum he had when the player transformed (swinging, riding) must not carry him off
            float* vel = (float*)(prec + 0x170); vel[0] = vel[2] = 0.f;
            const float ox = pp[0] - ep[0], oz = pp[2] - ep[2], od = sqrtf(ox * ox + oz * oz);
            if (od > (float)g_parkBack * 1.15f) { near_[0] = ep[0] + ox / od * (float)g_parkBack; near_[1] = ep[1]; near_[2] = ep[2] + oz / od * (float)g_parkBack; T = near_; }
        }
        if (T) {
            d[0] = T[0] - pp[0]; d[2] = T[2] - pp[2];
            float* vel = (float*)(prec + 0x170); vel[0] = vel[2] = 0.f;                    // no sliding
            if (fabsf(T[1] - pp[1]) > 300.f) {
                d[1] = T[1] + g_trailLift - pp[1];
                vel[1] = 0.f;
                if (uint8_t* rb = *(uint8_t**)(pctl + 0x390)) if (*(uintptr_t*)rb == g_base + kRvaMotionVt) { float* vb = (float*)(rb + 0x30); vb[0] = vb[1] = vb[2] = 0.f; }
            }
        }
    } else {
        d[0] = ep[0] + g_parkOff[0] - pp[0]; d[1] = ep[1] - (float)g_hideDepth - pp[1]; d[2] = ep[2] + g_parkOff[1] - pp[2];
    }
    if (g_hideDepth != 0) {                                // hidden: no motion of his own, so gravity and collisions cannot carry him anywhere
        float* vel = (float*)(prec + 0x170);
        vel[0] = vel[1] = vel[2] = 0.f;
        if (uint8_t* rb = *(uint8_t**)(pctl + 0x390)) if (*(uintptr_t*)rb == g_base + kRvaMotionVt) { float* vb = (float*)(rb + 0x30); vb[0] = vb[1] = vb[2] = 0.f; }
    }
    if (fabsf(d[0]) + fabsf(d[1]) + fabsf(d[2]) > 5.f) {
        ShiftMotion(pctl, d);
        if (uint8_t* hc = HorseCtl(g_playerChar)) {
            ShiftMotion(hc, d);
            if (uint8_t* hr = *(uint8_t**)(hc + 0x2f8)) { float* hv = (float*)(hr + 0x170); hv[0] = hv[2] = 0.f; if (fabsf(d[1]) > 0.f) hv[1] = 0.f; }
        }
        InterlockedIncrement(&g_pinFrames);
    }
    uint8_t* pc = g_playerChar;
    if (pc && *(uint8_t**)(pc + 0xb00) == pctl) {
        *(uint32_t*)(pc + 0xc8) = *(uint32_t*)(pc + 0xd0);
        // The character's hp is only a copy: every frame the game rebuilds it from the record's current-hp float (+0x3c; max at +0x38) when the two differ.
        *(float*)(prec + 0x3c) = *(float*)(prec + 0x38);
    }
}

// Script input (mod\script.txt, see the worker): world heading in degrees (0 = +X, 90 = +Z), run flag, and whether a step is supplying it.
static volatile LONG g_scrOn = 0, g_scrMove = 0, g_scrRun = 0;
static volatile LONG g_boostCmS = 450;                     // extra speed (cm/s) added to a running (Shift) Titan: the walk animation alone moves him only ~4 m/s (script "boost <cm/s>")
static volatile LONG g_freezeCmd = 1;               // the frozen Scout's derived command bits are cleared (releases the ODM hooks)
static volatile LONG g_driveClear = 1;              // script command "clear on|off": forget the AI target every input frame
static volatile LONG g_driveMode = 0;               // char+0x204 written while driven (0 = leave alone; script command "mode <n>"); it is only a mirror, section 39
static volatile uint64_t g_atkB0 = 0xd026ull, g_atkB1 = 0x0000050000000000ull, g_atkB2 = 0x0000009000050000ull;   // derived command bits OR-ed in while the Eren fights (the AI's own attack state, from the command log; script command "abits")
static bool KillChar(uint8_t* ch);
extern volatile LONG g_scrAttack;
static DWORD g_strikeAt = 0;                                // tick of the next blow while the Eren stands at his target
static volatile uint64_t g_forceT = 0;                      // motion transition object to start on the driven Titan (script command "force <hex>"; written into slot 0's pending-request field)
static volatile LONG g_strikeMs = 450;                      // wind-up before the first blow (script command "strike <ms>")
static volatile LONG g_atkAnimId = 2010125;                 // motion node played for every blow (the ordinary Titan's forward reach and grab; 2010131 / 2010128 / 2010134 are its siblings; 0 = no animation; script "atkanim <id>")
static volatile LONG g_atkBitsOn = 0;                       // 1 = also OR the AI attack bits in while fighting (the old way, script "abitson 1")
static volatile LONG g_atkSwing = 0;                        // the attack key is down but no Titan is in reach: swing at the air
static uint64_t g_animT = 0; static uint32_t g_animFor = 0; // cached transition object that leads to the node g_animFor (the bank is shared by all Titans of the group)
static DWORD g_swingAt = 0;

// Walks the motion graph from the Eren's current state (breadth first, <= 600 nodes) and returns the first transition object whose target node has the wanted id.
// Node: +0 u32 id, +0xD0 list struct (+8 begin, +0x10 end of an array of transition pointers); transition: +0xD8 target node.
static uint64_t FindTransitionTo(uint8_t* slot0, uint32_t want) {
    uint8_t* q[640]; int qn = 0, qh = 0;
    __try {
        uint8_t* start = *(uint8_t**)slot0; if (!start) return 0;
        q[qn++] = start;
        while (qh < qn) {
            uint8_t* n = q[qh++];
            uint8_t* lst = *(uint8_t**)(n + 0xd0); if (!lst) continue;
            uint8_t** b = *(uint8_t***)(lst + 8); uint8_t** e = *(uint8_t***)(lst + 0x10);
            if (!b || e < b || (size_t)(e - b) > 3000) continue;
            for (uint8_t** it = b; it != e; ++it) {
                uint8_t* t = *it; if (!t) continue;
                uint8_t* tg = *(uint8_t**)(t + 0xd8); if (!tg) continue;
                if (*(uint32_t*)tg == want) return (uint64_t)t;
                bool seen = false; for (int i = 0; i < qn; i++) if (q[i] == tg) { seen = true; break; }
                if (!seen && qn < 640) q[qn++] = tg;
            }
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    return 0;
}
static bool AnimTValid(uint64_t t, uint32_t want) {
    __try { uint8_t* tg = *(uint8_t**)(t + 0xd8); return tg && *(uint32_t*)tg == want; } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}
// Asks the driven Titan's motion machine for the attack animation (writes the pending-request field of layer slot 0, as the force hook does).
static bool StartAttackAnim(uint8_t* slot0) {
    const uint32_t want = (uint32_t)g_atkAnimId;
    if (!want) return false;
    uint64_t t = g_animT;
    if (!t || g_animFor != want || !AnimTValid(t, want)) {
        t = FindTransitionTo(slot0, want); g_animT = t; g_animFor = want;
        if (!t) { Log("attack animation: no transition to node %u found from the current state", want); return false; }
        Log("attack animation: node %u is reached by transition %llx", want, (unsigned long long)t);
    }
    *(uint64_t*)(slot0 + 0x98) = t;
    return true;
}
static volatile LONG g_atkRange = 1000;                      // cm: the driver walks the Eren to the Titan until he is this close, then the attack bits take over (script command "atkrange")
static volatile uint64_t g_driveSet = 0x800ull;             // derived command bits forced ON while the stick is held (script command "bset <hex>")
static volatile uint64_t g_driveMask = 0x0080000000009000ull;   // derived command bits cleared on the driven Eren (script command "mask <hex>")
static volatile float g_scrDeg = 0.f;

// ---------------------------------------------------------------- attacks with the form's own animations (NOTES 44)
// Every press of an attack key starts one of the form's own attack states at once. The state's hit window (node+0xF8 list, seconds at +0x24 / +0x28 of each entry) comes from the bank itself;
// in the middle of that window everything hostile in front of the Titan and within his reach is struck. One more press during a blow is remembered and follows it (combo).
struct AtkMove { int vk; const char* key; const char* name; int kind; uint32_t ids[6]; };
static const int kMoves = 20;
struct FormAtk { int type; float reach; AtkMove m[kMoves]; };
static const FormAtk kAtk[] = {
#include "attacks.inc"
};
// What a blow does when the bank does not say it (or not well enough), by clip so that the game's own weapon twins of a state are covered too. mode 0: whatever the body or the weapon sweeps, 1: a shot along the heading,
// 2: everything around. weapon / make: the clip forms this weapon from `make` s on unless it is in his hand already.
struct HitInfo { int type, clip; float w0, w1; int mode; float reach; int wpn; float make; int drop; };      // drop: weapons that leave his hands in this clip (1 hammer, 2 sword, 4 crossbow); the clips dissolve them, but only the AI's own script takes the flag away
static const HitInfo kHit[] = {
#include "hits.inc"
};
// A clip number is a place in the form's OWN animation set: 115985 is the War Hammer's leaping strike and the Female's punch. Builds 151-159 looked them up without the form, so every other form struck, and started its clips, at the War Hammer's times.
// A row may also name a state (its id) instead of a clip: the Beast's pick-ups and the throws they lead into carry the same clip number. w0 < 0: nothing is struck in this state, the blow comes in the one that follows it.
static const HitInfo* HitOf(int type, int clip, uint32_t id = 0) { const HitInfo* r = nullptr; for (const HitInfo& h : kHit) if (h.type == type) { if (id && (uint32_t)h.clip == id) return &h; if (h.clip == clip) r = &h; } return r; }
// The War Hammer Titan's weapon: the game keeps one flag byte per weapon in the character's effect record (controller+2E8h, +C2h + AAh hammer / ABh sword / ACh crossbow) and swaps stand, walk, fall.. for armed twins by it.
static volatile LONG g_wpn = 0;                             // 0 bare hands, 1 hammer, 2 sword, 3 crossbow
static void WpnTick(uint8_t* ctl, int type) {
    LONG w = 0; if (type == 780) { __try { const uint8_t* r = *(uint8_t**)(ctl + 0x2e8); if (r) w = r[0xc2 + 0xaa] ? 1 : r[0xc2 + 0xab] ? 2 : r[0xc2 + 0xac] ? 3 : 0; } __except (EXCEPTION_EXECUTE_HANDLER) {} }
    if (w != g_wpn) { static const char* nm[] = { "bare hands", "hammer", "sword", "crossbow" }; g_wpn = w; Log("weapon: %s", nm[w]); }
}
static void WpnDrop(uint8_t* me, int mask, int take) { __try { uint8_t* r = *(uint8_t**)(*(uint8_t**)(me + 0xb00) + 0x2e8); if (r) { for (int i = 0; i < 3; i++) if (mask & (1 << i)) r[0xc2 + 0xaa + i] = 0; if (take) r[0xc2 + 0xa9 + take] = 1; } } __except (EXCEPTION_EXECUTE_HANDLER) {} }
// The weapon he holds is an object of its own: FUN_142aea560(controller, number) finds it (1 sword, 2 hammer, 3 crossbow), FUN_142b317a0(weapon) lets it go. The game's clips do that 0.02 s after they begin; the mod begins
// them later than that so that a blow comes in time, and so the old weapon stayed in his hand (NOTES 57). Now it goes as soon as the next one is being made, and none stays that he does not hold any more.
static const uintptr_t kRvaWpnFind = 0x2aea560, kRvaWpnGone = 0x2b317a0; static const char kWpnNo[3] = { 2, 1, 3 };      // by bit of the mask: hammer, sword, crossbow
static bool WpnThere(uint8_t* ctl, int i, bool away) {
    __try { uint8_t* w = ((uint8_t * (*)(uint8_t*, char))(g_base + kRvaWpnFind))(ctl, kWpnNo[i]); if (w && away) ((void (*)(uint8_t*))(g_base + kRvaWpnGone))(w); return w != nullptr; } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}
static void WpnHide(uint8_t* ctl, int mask) { static const char* nm[] = { "hammer", "sword", "crossbow" }; for (int i = 0; i < 3; i++) if ((mask & (1 << i)) && WpnThere(ctl, i, true)) Log("weapon: the %s leaves his hands", nm[i]); }
static void WpnSync(uint8_t* ctl, int type, bool busy) {     // every frame: what he holds and what can be seen are the same
    static DWORD odd[3] = {}; const DWORD now = GetTickCount(); if (type != 780 || busy) { odd[0] = odd[1] = odd[2] = 0; return; }
    __try {
        uint8_t* r = *(uint8_t**)(ctl + 0x2e8); if (!r) return;
        for (int i = 0; i < 3; i++) {
            const bool has = r[0xc2 + 0xaa + i] != 0, seen = WpnThere(ctl, i, false);
            static bool was[3] = {}; if (seen != was[i]) { was[i] = seen; if (seen) Log("weapon: number %d exists; held list %02x %02x %02x %02x %02x", i + 1, ctl[0xa0], ctl[0xa1], ctl[0xa2], ctl[0xa3], ctl[0xa4]); }      // the list the game fills for War Hammer kinds only (WarHammerRows)
            if (has == seen) { odd[i] = 0; continue; }
            if (!odd[i]) odd[i] = now | 1; else if (now - odd[i] > (seen ? 250u : 1500u)) { odd[i] = 0; if (seen) WpnHide(ctl, 1 << i); else { r[0xc2 + 0xaa + i] = 0; Log("weapon: number %d is gone, he no longer holds it", i + 1); } }
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
static float FormH(); static uint8_t* volatile g_aimTgt = nullptr; static volatile LONG g_poiseT = 0;      // the Titan a blow is meant for; until when hits do not stagger the form
static void PoiseTick(int type) {                            // a real hit staggers him once, then he stands firm for a while; nothing interrupts a blow or a jump; the Armored and the Colossal Titan never flinch
    static LONG seen = 0; if (!g_hit) return; const LONG n = g_hit->n; if (n - seen > 32 || n < seen) seen = n; const LONG now = (LONG)GetTickCount();
    for (; seen < n; seen++) { const auto& r = g_hit->ring[seen & 31]; if (r.victim == (uint64_t)g_hit->form && !r.dropped && r.attacker) g_poiseT = now + 6500; }
    g_hit->poise = g_runOn || g_jumping || BaseOf(type) == 710 || BaseOf(type) == 700 || now - g_poiseT < 0;
}
static volatile LONG g_scrKey = 0;                          // script: 1.. = row of the form's move table (light / heavy / special = the first row of that kind, "ability <n>")
static volatile LONG g_atkForce = 0;                        // script "atkanim <id>": the next blow plays this state instead
static volatile LONG g_strikeOn = 1;                        // 0: only the game's own hit detection (script "strikes 0")
struct AtkRun { bool on; uint32_t id; DWORD t0; float w0, w1; bool hit; int kind; uint32_t seen; DWORD start; float virt, lastClip, still, stop; int total; bool froze; float near_, side; bool dropped, none, open, hid, roar; };      // none: nothing is struck in this state (picks something up, winds up)
static AtkRun g_run = {};
static int g_want = 0, g_comboIx[kMoves + 1] = {}; static volatile LONG g_moveHot = -1;      // row of the blow being played, for the controls panel

static bool g_winOpen = false;                               // the state NodeWindow looked at last strikes until it ends (charges, falls)
static bool NodeWindow(uint8_t* node, float* w0, float* w1) {
    g_winOpen = false;
    __try {
        uint8_t* l = *(uint8_t**)(node + 0xf8); if (!l) return false;
        uint8_t** b = *(uint8_t***)(l + 8); uint8_t** e = *(uint8_t***)(l + 0x10); if (!b || e <= b || e - b > 64) return false;
        float lo = 1e9f, hi = -1.f;
        for (; b != e; ++b) { const float a = *(float*)(*b + 0x24); float z = *(float*)(*b + 0x28); if (z - a > 5.f) z = -1.f; if (a >= 0.f && z < 0.f) g_winOpen = true; if (a >= 0.f && a < lo) lo = a; if (z > hi) hi = z; }
        if (lo > 1e8f) return false;
        *w0 = (std::max)(lo, 0.02f); *w1 = hi > lo ? hi : lo + 0.3f; return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}

// A real roar: action 0Fh of a state (the din that makes everybody cover his ears) says from when to when he roars. Every form has two: clip 115070 (its ordinary roar) and clip 116547 (the great one, with a shock wave).
static volatile LONG g_roarAsk = 0, g_roarOn = 1;            // state he roars in as soon as he is free to; script "roar 0|1": whether he roars by himself when he has come
static bool NodeRoar(uint8_t* node, float* w0, float* w1) {
    __try {
        const int clip = *(int*)(node + 4); if (clip != 115070 && clip != 116547) return false;
        uint8_t* l = *(uint8_t**)(node + 0x120); if (!l) return false; uint8_t** b = *(uint8_t***)(l + 8); uint8_t** e = *(uint8_t***)(l + 0x10); if (!b || e <= b || e - b > 400) return false;
        for (; b != e; ++b) if (*b && *(uint16_t*)(*b + 0x56) == 0x0f) { const float* w = (const float*)(*b + 4); if (w[0] > 0.5f && w[1] > w[0] + 0.5f && w[1] < 12.f) { *w0 = w[0]; *w1 = w[1]; return true; } }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    return false;
}
static uint8_t* BankNodes(int group, size_t* n);
static uint32_t RoarState(int group) {                       // the great roar of this form, if not there the ordinary one
    size_t n = 0; uint8_t* b = BankNodes(group, &n); uint32_t small_ = 0; if (!b) return 0;
    __try { for (size_t i = 0; i < n; i++) { const int c = *(int*)(b + i * 0x140 + 4); if (c == 116547) return *(uint32_t*)(b + i * 0x140); if (c == 115070 && !small_) small_ = *(uint32_t*)(b + i * 0x140); } } __except (EXCEPTION_EXECUTE_HANDLER) {}
    return small_;
}

// ---------------------------------------------------------------- what the form's blows do to a Titan: health and posture (this replaces BlowsToKill)
// A Titan the form strikes loses health (a share of his own maximum) and posture (a gauge from 0 to 100). When the posture is full he is STAGGERED for kStaggerMs: his AI is shut off (he forgets his target every frame,
// StaggerHold) and ANY blow that reaches him in that time brings him down. A Titan whose health is used up goes down as well, so a blow that is strong enough kills at once with no stagger at all (every blow of the
// Colossal Titan; the blast of his transformation is a kill of its own, strike.inc). TitanShift.ini scales both: DamageMultiplier and StunMultiplier (1 = 100 %, 0.5 = 50 %, 2 = 200 %).
// The game's own damage and stun numbers for these blows are NOT in reach of the mod: the form's blows are found by the mod (StrikeAround) and never resolved by the game, so there is no game number to read for them.
// The values in kPower are the mod's own, per form and kind of move; health is a share of the victim's OWN maximum, so a small Titan and a large one fall in the game's own proportion.
struct Power { int type; float dmg[3], stun[3]; };       // by kind of move: 1 light, 2 heavy, 3 special
static const Power kPower[] = {
    { 741, { 0.12f, 0.26f, 0.45f }, { 34.f, 60.f, 100.f } },     // Attack Titan: three light blows or two heavy ones break the posture, one special blow does
    { 710, { 0.15f, 0.32f, 0.55f }, { 40.f, 70.f, 100.f } },     // Armored: heavier
    { 700, { 2.f, 2.f, 2.f }, { 100.f, 100.f, 100.f } },         // Colossal: every blow is worth more than any Titan's health, he never needs a stagger
    { 720, { 0.11f, 0.24f, 0.42f }, { 34.f, 58.f, 100.f } },     // Female
    { 730, { 0.12f, 0.26f, 0.48f }, { 34.f, 60.f, 100.f } },     // Beast
    { 750, { 0.09f, 0.20f, 0.36f }, { 30.f, 52.f, 90.f } },      // Ymir
    { 760, { 0.08f, 0.18f, 0.32f }, { 28.f, 50.f, 85.f } },      // Cart
    { 780, { 0.13f, 0.28f, 0.50f }, { 36.f, 62.f, 100.f } },     // War Hammer
    { 790, { 0.09f, 0.20f, 0.36f }, { 30.f, 52.f, 90.f } },      // Jaw
};
static void BlowPower(uint8_t* me, float* dmg, float* stun) {        // the blow that is being played: its health and posture value before the multipliers
    const int ty = BaseOf((int)*(uint16_t*)(me + 0x44)), k = (std::max)(1, (std::min)(3, (int)g_run.kind)) - 1;
    const Power* p = &kPower[0]; for (const Power& q : kPower) if (q.type == ty) p = &q;
    *dmg = p->dmg[k]; *stun = p->stun[k];
}
static const DWORD kStaggerMs = 8000;                          // how long a broken posture lasts
static const float kPostureHold = 3.f, kPostureRecover = 20.f; // posture stays as it is for 3 s after a blow, then recovers 20 points a second
struct Posture { uint8_t* c; uint16_t type; LONG blow; float stun; DWORD hitAt, until; };
static Posture g_post[32]; static volatile DWORD g_stgAny = 0; // g_stgAny: until when some Titan is staggered (the hook of every character looks only while that lasts)
static Posture* PostureOf(uint8_t* c) {                        // the posture record of this Titan (a new one if he has none; records of Titans left alone for 20 s are free again)
    const DWORD now = GetTickCount(); const uint16_t ty = *(uint16_t*)(c + 0x44); Posture* spare = nullptr;
    for (Posture& p : g_post) {
        const bool live = p.c && ((DWORD)(now - p.hitAt) < 20000u || (LONG)(p.until - now) > 0);
        if (live && p.c == c && p.type == ty) return &p;
        if (!live && !spare) spare = &p;
    }
    static unsigned next = 0; if (!spare) spare = &g_post[next++ % 32u];      // all in use: one gives way
    spare->c = c; spare->type = ty; spare->blow = -1; spare->stun = 0.f; spare->hitAt = now; spare->until = 0; return spare;
}
static bool Staggered(uint8_t* c) {
    const DWORD now = GetTickCount(); const uint16_t ty = *(uint16_t*)(c + 0x44);
    for (const Posture& p : g_post) if (p.c == c && p.type == ty && (LONG)(p.until - now) > 0) return true;
    return false;
}
static void StaggerHold(uint8_t* ch) {                         // before the game's own update of every character: a staggered Titan has no target, so he starts no blow and walks at nobody
    if ((LONG)(g_stgAny - GetTickCount()) <= 0) return;
    if (Staggered(ch)) ClearTarget(ch);
}
// The game's own health of a character: the gauge of the ones that have one (ctl+0x1F4 bit 11), else the record at ctl+0x2F0 (+0x3C now, +0x38 full): the same sources HealthTick and KillChar use.
static bool HpOf(uint8_t* c, float** cur, float** mx) {
    __try {
        uint8_t* ctl = *(uint8_t**)(c + 0xb00); if (!ctl) return false;
        if (*(uint32_t*)(ctl + 0x1f4) & 0x800) {
            uint8_t* g = *(uint8_t**)(ctl + 0x360); if (!g) return false;
            for (int i = 0; i < 10; i++) if (*(g + 0x1ce8 + i * 0x2c) == 0) { *cur = (float*)(g + 0x1cc0 + i * 0x2c); *mx = (float*)(g + 0x1cc4 + i * 0x2c); return **mx > 1.f && **cur > 0.f; }
            return false;
        }
        uint8_t* rec = *(uint8_t**)(ctl + 0x2f0); if (!rec) return false;
        *cur = (float*)(rec + 0x3c); *mx = (float*)(rec + 0x38); return **mx > 1.f && **cur > 0.f;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}
static bool CanFall(uint8_t* c) {                              // false: one the game does not let die (Slay refuses him as well): his blows do nothing to him, no health, no posture
    __try { uint8_t* ctl = *(uint8_t**)(c + 0xb00); uint8_t* rec = ctl ? *(uint8_t**)(ctl + 0x2f0) : nullptr; return rec && !(*(uint32_t*)(rec + 0xb8) & 0x100); } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}
// One blow on one Titan. once: a blow strikes on every frame of its window, so only the first frame of a blow counts for him. Returns 0 nothing (cannot be hurt, or this blow has counted already), 1 hurt,
// 2 posture broken (staggered now), 3 goes down. *share = the part of his maximum health the blow took (1 when he goes down).
static int HitTitan(uint8_t* c, float dmg, float stun, bool once, float* share) {
    *share = 0.f;
    if (!CanFall(c)) return 0;
    const DWORD now = GetTickCount(); Posture* p = PostureOf(c);
    if (once) { if (p->blow == g_blowId) return 0; p->blow = g_blowId; }
    if ((LONG)(p->until - now) > 0) { if (SlayByForm(c)) { p->c = nullptr; *share = 1.f; return 3; } return 0; }      // posture broken: any blow brings him down
    float* cur = nullptr; float* mx = nullptr; bool lethal = false;
    if (HpOf(c, &cur, &mx)) {
        const float d = dmg * g_dmgMul, left = *cur / *mx;
        __try { if (left - d <= 0.01f) lethal = true; else { *cur = (left - d) * *mx; *share = d; } } __except (EXCEPTION_EXECUTE_HANDLER) {}
    }
    if (lethal) { if (SlayByForm(c)) { p->c = nullptr; *share = 1.f; return 3; } return 0; }                          // health used up: he goes down without any stagger
    const float idle = (now - p->hitAt) * 0.001f - kPostureHold; if (idle > 0.f) p->stun = (std::max)(0.f, p->stun - idle * kPostureRecover);
    p->hitAt = now; p->stun += stun * g_stunMul;
    if (p->stun >= 100.f) { p->stun = 0.f; p->until = now + kStaggerMs; g_stgAny = p->until; return 2; }
    return 1;
}
static void StaggerFx(uint8_t* c) {                            // the look of a broken posture: a flash at his head and steam rising along his body (the game's own effects, as at the end of a transformation)
    __try {
        const float* p = (const float*)(c + 0x60); float h = *(float*)(c + 0x30); if (!(h > 300.f && h < 20000.f)) h = 1500.f; const float S = h / 2200.f; static const int steam[3] = { 1031, 1033, 1034 };
        EffAsk(1083, p[0], p[1] + 0.85f * h, p[2], 0.f, 1.0f * S, 0, 5000);
        for (int i = 0; i < 3; i++) EffAsk(steam[i], p[0] + StR(-0.10f, 0.10f) * h, p[1] + h * (0.30f + 0.25f * i), p[2] + StR(-0.10f, 0.10f) * h, StR(0.f, 6.f), 0.55f * S, (DWORD)(i * 120), 3000);
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
// What one blow (or one throw, on arrival) does to one Titan, with its show and its line in the log. Returns true when it counted.
static bool BlowOn(uint8_t* me, uint8_t* c, const float (*by)[3], int bn, float big, float dist, const char* what, float dmg, float stun, bool once) {
    float share = 0.f; const uint32_t hp = *(uint32_t*)(c + 0xc8); const int r = HitTitan(c, dmg, stun, once, &share);
    if (r == 0) return false;
    HitShow(c, by, bn, r == 3 ? big : (std::max)(0.7f, big * 0.8f), share > 0.f ? share : 0.12f);
    if (r == 2) StaggerFx(c);
    Log("attack: %s - Titan %p (type %u, hp %u) %.0f m away: %s", what, c, (unsigned)*(uint16_t*)(c + 0x44), hp, dist / 100.f, r == 3 ? "goes down" : r == 2 ? "posture broken, staggered" : "hurt");
    return true;
}
// What was thrown needs its time to get there: the Titan it is meant for takes the blow when it arrives (health and posture as any blow, see above).
struct Fly { uint8_t* c; DWORD at; uint16_t type; float d, dmg, stun; }; static Fly g_fly[32] = {}; static int g_flyN = 0;
static bool FlyAdd(uint8_t* c, float d, float dmg, float stun) { for (int i = 0; i < g_flyN; i++) if (g_fly[i].c == c) return false; if (g_flyN >= 32) return false; g_fly[g_flyN++] = { c, GetTickCount() + (DWORD)(std::min)(2000.f, d / 14.f), *(uint16_t*)(c + 0x44), d, dmg, stun }; return true; }      // 140 m/s
static void FlyTick(uint8_t* me) {
    if (!g_flyN) return; const DWORD now = GetTickCount();
    for (int k = 0; k < g_flyN; ) {
        if ((int)(now - g_fly[k].at) < 0) { k++; continue; }
        const Fly f = g_fly[k]; g_fly[k] = g_fly[--g_flyN];
        __try {                                                 // only if he still stands in one of the game's lists
            uint8_t* pool = *(uint8_t**)(me + 0xae0);
            for (int li = 0; pool && li < 2; li++) { uint8_t* l = *(uint8_t**)(pool + 8 * li); if (!l) continue; const uint64_t cnt = *(uint64_t*)(l + 0xaf0); if (cnt > 350) continue;
                for (uint64_t i = 0; i < cnt; i++) if (*(uint8_t**)(l + 8 * i) == f.c) { uint8_t* ctl = *(uint8_t**)(f.c + 0xb00); if (*(uint16_t*)(f.c + 0x44) == f.type && ctl && *(uintptr_t*)ctl == g_base + kRvaControllerVt && *(f.c + 0x20b) == 1) BlowOn(me, f.c, nullptr, 0, FormH() / 1500.f, f.d, "the throw arrives", f.dmg, f.stun, false); li = 2; break; } }
        } __except (EXCEPTION_EXECUTE_HANDLER) {}
    }
}
// Strikes what a blow reaches at this moment; called on every frame of its hit window, so a Titan he runs or swings past is hit too. Returns how many went down.
// mode 0: in front of him within reach, or touched by a hand or a foot; 1: the first Titan along the heading; 2: everything around him; 3: a hail of stones, everything in a wedge along the heading; 4: as 1, but thrown (it flies there).
static int StrikeAround(uint8_t* me, float reach, int mode, const float* head) {
    int n = 0; const float big = FormH() / 1500.f; float bone[4][3]; int bn = 0; float pd = 0.f, ps = 0.f; BlowPower(me, &pd, &ps);      // pd / ps: the health and posture this blow takes (kPower)
    __try {
        const float* mp = (const float*)(me + 0x60); const float* mf = (const float*)(me + 0x70);
        float fx = mf[0], fz = mf[2]; const float fl = sqrtf(fx * fx + fz * fz); if (fl > 0.01f) { fx /= fl; fz /= fl; }
        if (mode == 1 || mode == 3 || mode == 4) { fx = head[0]; fz = head[1]; } if (mode == 0) { uint8_t* mc = *(uint8_t**)(me + 0xb00); for (int sl : { 16, 17, 26, 27 }) if (BoneAt(mc, sl, bone[bn])) bn++; }
        uint8_t* pool = *(uint8_t**)(me + 0xae0); if (!pool) return 0; uint8_t* first = nullptr; float firstD = 1e9f; g_run.near_ = 1e9f;
        for (int li = 0; li < 2; li++) {
            uint8_t* l = *(uint8_t**)(pool + 8 * li); if (!l) continue;
            const uint64_t cnt = *(uint64_t*)(l + 0xaf0); if (cnt > 350) continue;
            for (uint64_t i = 0; i < cnt; i++) {
                uint8_t* c = *(uint8_t**)(l + 8 * i);
                if (!c || c == me || (*(uint64_t*)(c + 0x90) & 2)) continue;
                uint8_t* ctl = *(uint8_t**)(c + 0xb00);
                if (!ctl || *(uintptr_t*)ctl != g_base + kRvaControllerVt || Dying(ctl) || *(c + 0x20b) != 1) continue;
                const float tx = *(float*)(c + 0x60), ty = *(float*)(c + 0x64), tz = *(float*)(c + 0x68), dx = tx - mp[0], dy = ty - mp[1], dz = tz - mp[2];
                const float d = sqrtf(dx * dx + dz * dz), co = d > 1.f ? (dx * fx + dz * fz) / d : 1.f; if (d < g_run.near_) { g_run.near_ = d; g_run.side = co; }
                bool hit = false;
                if (mode == 2) hit = d <= reach && fabsf(dy) < 4000.f;
                else if (mode == 3) hit = d < reach && fabsf(dy) < 4000.f && co > 0.f && fabsf(dx * fz - dz * fx) < 900.f + d * 0.40f;
                else if (mode == 1 || mode == 4) { if (co > 0.f && d < reach && fabsf(dx * fz - dz * fx) < 350.f + d * 0.05f && d < firstD) { first = c; firstD = d; } }
                else {
                    hit = d <= reach && fabsf(dy) < 2500.f && (d <= reach * 0.45f || co >= 0.2f);
                    for (int k = 0; k < bn && !hit; k++) { const float bx = bone[k][0] - tx, bz = bone[k][2] - tz, by = bone[k][1] - ty, r = 450.f * big; hit = bx * bx + bz * bz < r * r && by > -400.f && by < 1700.f; }
                }
                if (hit && mode == 3) { if (FlyAdd(c, d, pd, ps)) { n++; Log("attack: thrown at Titan %p (type %u) %.0f m away", c, (unsigned)*(uint16_t*)(c + 0x44), d / 100.f); } }
                else if (hit) { if (BlowOn(me, c, bn ? bone : nullptr, bn, big, d, "hit", pd, ps, true)) n++; }
            }
        }
        if (first && mode == 4) { if (FlyAdd(first, firstD, pd, ps)) { n++; Log("attack: thrown at Titan %p (type %u) %.0f m away", first, (unsigned)*(uint16_t*)(first + 0x44), firstD / 100.f); } }
        else if (first) { if (BlowOn(me, first, nullptr, 0, big, firstD, "shot", pd, ps, true)) n++; }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    return n;
}

// The heading of a blow (NOTES 45). It is chosen once, when the button is pressed: the held movement keys, else straight ahead. Only a Titan that already stands roughly in that direction bends it.
// The game is never given a target: it would drag and spin the form towards it all through the blow.
static float g_stick[2] = { 0.f, 0.f };                     // held movement keys as a world direction (unit length), 0,0 = none
static float g_head[2] = { 0.f, 1.f };                      // where this blow goes
static bool g_headDone = true; static volatile float g_assistDeg = 35.f;      // script "assist <degrees>": how far a blow may bend towards a Titan (0 = never)
static bool Facing(uint8_t* me, float* f) {
    __try {
        uint8_t* ctl = *(uint8_t**)(me + 0xb00); uint8_t* rec = ctl ? *(uint8_t**)(ctl + 0x2f8) : nullptr; if (!rec || *(uintptr_t*)rec != g_base + kRvaMotionVt) return false;
        const float x = *(float*)(rec + 0xe0), z = *(float*)(rec + 0xe8), l = sqrtf(x * x + z * z); if (!(l > 0.3f && l < 2.f)) return false;
        f[0] = x / l; f[1] = z / l; return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}
static bool PickTitan(uint8_t* me, float hx, float hz, float deg, float range, float* out) {      // the Titan that lies best in this direction
    float best = 1e9f; bool got = false; uint8_t* who = nullptr;
    __try {
        const float* mp = (const float*)(me + 0x60); const float lim = cosf(deg * 0.01745329f);
        uint8_t* pool = *(uint8_t**)(me + 0xae0);
        for (int li = 0; pool && li < 2; li++) {
            uint8_t* l = *(uint8_t**)(pool + 8 * li); if (!l) continue;
            const uint64_t cnt = *(uint64_t*)(l + 0xaf0); if (cnt > 350) continue;
            for (uint64_t i = 0; i < cnt; i++) {
                uint8_t* c = *(uint8_t**)(l + 8 * i);
                if (!c || c == me || (*(uint64_t*)(c + 0x90) & 2)) continue;
                uint8_t* ctl = *(uint8_t**)(c + 0xb00);
                if (!ctl || *(uintptr_t*)ctl != g_base + kRvaControllerVt || Dying(ctl) || *(c + 0x20b) != 1) continue;
                const float dx = *(float*)(c + 0x60) - mp[0], dz = *(float*)(c + 0x68) - mp[2], d = sqrtf(dx * dx + dz * dz);
                if (d < 100.f || d > range) continue;
                const float co = (dx * hx + dz * hz) / d; if (co < lim) continue;
                const float score = d * (2.f - co); if (score < best) { best = score; out[0] = dx / d; out[1] = dz / d; who = c; got = true; }
            }
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) { got = false; }
    if (got) g_aimTgt = who; return got;
}
// Held keys first, then where the camera looks, then where he faces, then whoever stands close. shot: without a Titan in sight it goes where the camera looks.
static bool ChooseHeading(uint8_t* me, float range, bool shot = false) {        // returns true when a Titan bent it
    float h[2] = { 0.f, 1.f }, t[2]; Facing(me, h); const float f[2] = { h[0], h[1] }; const bool stick = g_stick[0] != 0.f || g_stick[1] != 0.f, cam = g_camOk && !g_scrOn; if (stick) { h[0] = g_stick[0]; h[1] = g_stick[1]; } else if (shot && cam) { h[0] = g_camFwd[0]; h[1] = g_camFwd[1]; }
    g_aimTgt = nullptr; const float a = g_assistDeg; bool got = false;
    if (a > 0.f && range > 0.f) {
        got = stick ? PickTitan(me, h[0], h[1], a + 5.f, range, t) : (cam && PickTitan(me, g_camFwd[0], g_camFwd[1], shot ? 14.f : a, range, t)) || PickTitan(me, f[0], f[1], shot ? 14.f : a + 15.f, range, t);
        if (!got && !shot) got = PickTitan(me, h[0], h[1], stick ? 80.f : 110.f, range * 0.55f, t);
        if (got) { h[0] = t[0]; h[1] = t[1]; }
    }
    g_head[0] = h[0]; g_head[1] = h[1]; g_headDone = false;
    return got;
}

// Ask the motion machine for a transition. A closed one (see LocoStart) is opened for the moment it is used and closed again as soon as the machine has taken it.
static const float kShut0 = 900001.f, kShut1 = 900002.f;
static float* g_openW = nullptr; static DWORD g_openT = 0; static uint32_t g_openId = 0;
static float g_openSave[2] = { -1.f, -1.f }; static uint64_t g_openFlags = 0; static uint16_t g_openEv = 0xffff; static float g_openStart = -1.f, g_askStart = -1.f;      // +0xc0 of a transition = clip time the new state begins at (-1 = its own)
// The machine's check (FUN_142abf430) refuses a pending request whose transition is marked "only at the end of the clip" (+0x20 bits 1, 10, 32: they are meant for its other request slot) or bound to an
// event window of the clip (+0xb8 = event number, 0xffff = none). Both are lifted together with the time window (+0x14 / +0x18) for the moment of use. This is why the Colossus never stood still again and why
// walking on after a landing took two seconds.
static const uint64_t kEndOnly = 0x100000402ull;
static void AskShut() { uint8_t* t = (uint8_t*)g_openW - 0x14; g_openW[0] = g_openSave[0]; g_openW[1] = g_openSave[1]; *(uint64_t*)(t + 0x20) = (*(uint64_t*)(t + 0x20) & ~kEndOnly) | (g_openFlags & kEndOnly); *(uint16_t*)(t + 0xb8) = g_openEv; *(float*)(t + 0xc0) = g_openStart; g_openW = nullptr; }
static void AskT(uint8_t* slot0, uint64_t t) {
    __try {
        if (g_openW) AskShut();
        float* w = (float*)(t + 0x14);
        g_openSave[0] = w[0]; g_openSave[1] = w[1]; w[0] = -1.f; w[1] = -1.f; g_openFlags = *(uint64_t*)(t + 0x20); *(uint64_t*)(t + 0x20) = g_openFlags & ~kEndOnly; g_openEv = *(uint16_t*)(t + 0xb8); *(uint16_t*)(t + 0xb8) = 0xffff; g_openStart = *(float*)(t + 0xc0); if (g_askStart >= 0.f) *(float*)(t + 0xc0) = g_askStart; g_askStart = -1.f; g_openW = w; g_openT = GetTickCount(); g_openId = *(uint32_t*)*(uint8_t**)(t + 0xd8);   // also for a transition with a window of its own: a run asked for in the middle of the first step used to be refused until the step was over
        *(uint64_t*)(slot0 + 0x98) = t;
    } __except (EXCEPTION_EXECUTE_HANDLER) { g_openW = nullptr; }
}
// He falls with the blow. Left alone he first finishes what he was doing (1.2 s later, measured). Every state of the Titans has two transitions into the death state that are open at any time; nothing in the bank is touched.
static void FallNow(uint8_t* ctl) {
    __try {
        uint8_t* comp = *(uint8_t**)(ctl + 0x2d0); uint8_t* slot0 = comp ? comp + 0x20 : nullptr; uint8_t* node = slot0 ? *(uint8_t**)slot0 : nullptr; if (!node) return;
        uint8_t* lst = *(uint8_t**)(node + 0xd0); if (!lst) return; uint8_t** b = *(uint8_t***)(lst + 8); uint8_t** e = *(uint8_t***)(lst + 0x10); if (!b || e < b || e - b > 5000) return; uint64_t best = 0;
        for (; b != e; ++b) {
            uint8_t* t = *b; uint8_t* tg = t ? *(uint8_t**)(t + 0xd8) : nullptr; if (!tg || *(uint32_t*)tg != 2010170 || (*(uint64_t*)(t + 0x20) & kEndOnly) || *(float*)(t + 0x14) > 0.f) continue;
            best = (uint64_t)t; if (*(uint16_t*)(t + 0xb8) == 0xffff) break;
        }
        if (best) *(uint64_t*)(slot0 + 0x98) = best;
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
static void AskDone(uint8_t* slot0, bool force) {          // every frame: the request was taken (or has been waiting too long) -> close it again
    if (!g_openW) return;
    __try {
        const bool taken = slot0 && *(uint64_t*)(slot0 + 0x98) == 0;
        if (!force && !taken && GetTickCount() - g_openT < 400) return;
        if (!taken && slot0) { *(uint64_t*)(slot0 + 0x98) = 0; static int told = 0; if (told < 60) { told++; Log("request for state %u was ignored in state %u (clock %.2f)", g_openId, *(uint8_t**)slot0 ? **(uint32_t**)slot0 : 0, *(float*)(slot0 + 0x80)); } }
        AskShut();
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    g_openW = nullptr;
}

// Turns the form towards a point while a blow winds up: every direction vector of the motion record (facing copies, side vector, world matrix rows) is rotated by the same step.
static volatile float g_turnDeg = 230.f;                    // degrees per second (script "turnspeed")
static bool TurnForm(uint8_t* me, float dx, float dz, float step) {       // true when he faces it
    const float l = sqrtf(dx * dx + dz * dz); if (!(l > 1e-3f)) return true;
    uint8_t* ctl = *(uint8_t**)(me + 0xb00); uint8_t* rec = ctl ? *(uint8_t**)(ctl + 0x2f8) : nullptr;
    if (!rec || *(uintptr_t*)rec != g_base + kRvaMotionVt) return true;
    const float* f = (const float*)(rec + 0xe0);
    const float fl = sqrtf(f[0] * f[0] + f[2] * f[2]); if (!(fl > 0.5f && fl < 1.5f)) return true;
    float a = atan2f(dx / l, dz / l) - atan2f(f[0], f[2]);
    while (a > 3.14159265f) a -= 6.2831853f; while (a < -3.14159265f) a += 6.2831853f;
    const bool done = fabsf(a) <= step;
    if (fabsf(a) < 0.01f) return true;
    if (!done) a = a > 0.f ? step : -step;
    const float c = cosf(a), sn = sinf(a);
    for (int off : { 0xe0, 0xf0, 0x100, 0x110, 0x120, 0x140, 0x200, 0x210, 0x220, 0x240, 0x2b0, 0x370 }) {
        float* v = (float*)(rec + off); const float x = v[0], z = v[2];
        if (!(fabsf(x) < 1.6f && fabsf(z) < 1.6f)) continue;
        v[0] = x * c + z * sn; v[2] = z * c - x * sn;        // yaw (atan2(x, z)) grows by a
    }
    return done;
}
static void AimFrame(uint8_t* me, float dt) {              // while the blow winds up: turn smoothly onto its heading, then leave the form alone; the held keys may still steer it a little
    __try {
        if (g_stick[0] != 0.f || g_stick[1] != 0.f) {
            float a = atan2f(g_stick[0], g_stick[1]) - atan2f(g_head[0], g_head[1]); while (a > 3.14159265f) a -= 6.2831853f; while (a < -3.14159265f) a += 6.2831853f;
            if (fabsf(a) > 0.6f) {                              // clearly another direction than at the press
                const float m = 90.f * 0.01745329f * dt; a = a > m ? m : a < -m ? -m : a; const float c = cosf(a), sn = sinf(a), x = g_head[0], z = g_head[1];
                g_head[0] = x * c + z * sn; g_head[1] = z * c - x * sn; g_headDone = false;
            }
        }
        if (!g_headDone && TurnForm(me, g_head[0], g_head[1], g_turnDeg * 0.01745329f * dt)) g_headDone = true;
    } __except (EXCEPTION_EXECUTE_HANDLER) { g_headDone = true; }
}
// Every Titan has a home: the place where he was made (character +0 and +10h, a copy behind +980h -> +328h at +20h / +30h). When that part of the map is put to sleep, about 500 m away, the game takes him back there and switches him off
// (seen twice on 2026-12-11: the transformation ended in the middle of a run). So his home comes along.
static void HomeFollow(uint8_t* c) {
    __try {
        float *h = (float*)c; const float* p = (const float*)(c + 0x60); const float dx = p[0] - h[0], dz = p[2] - h[2]; if (dx * dx + dz * dz < 2000.f * 2000.f) return;
        const float old[3] = { h[0], h[1], h[2] }; memcpy(h, p, 12); memcpy(h + 4, p, 12);
        uint8_t* a = *(uint8_t**)(c + 0x980); uint8_t* r = a ? *(uint8_t**)(a + 0x328) : nullptr; if (!r) return;
        for (int o = 0x20; o <= 0x30; o += 0x10) { float* q = (float*)(r + o); if (fabsf(q[0] - old[0]) < 50.f && fabsf(q[2] - old[2]) < 50.f) memcpy(q, p, 12); }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
static volatile DWORD g_drivenAt = 0; static volatile float g_lunge; static float g_speedNow = 0.f;
static float g_vel[2] = {}, g_holdV[2] = {}, g_glide[2] = {}, g_glideT = 9.f; static DWORD g_holdT = 0;      // ground speed the body really has (cm/s); a speed kept through a landing; the run-up that fades into a blow
// Tempo (NOTES 45): slot+0x80 = clock of the current clip in clip seconds (0 at every new state), slot+0x54 = playback speed (slot+0x48 is only the result the game derives from it), rewritten every frame while a form is driven. The clips were made for an AI
// whose victims need time to dodge; a player needs the blow soon after the button. Root motion runs along with the clip.
static float g_pace = 1.f; static uint8_t* g_paceSlot = nullptr; static volatile float g_tempo = 1.f;      // script "tempo <factor>": scales every speed-up (0 = the clips' own speed)
static float ClipT(uint8_t* slot0) { __try { const float t = *(float*)(slot0 + 0x80); return t >= 0.f && t < 600.f ? t : 0.f; } __except (EXCEPTION_EXECUTE_HANDLER) { return 0.f; } }
static float FormH() { return g_camH > 0.f ? g_camH : 2200.f; }
// The clip clock does not always run at the speed that is set: the game multiplies it again (wind-ups of several blows 0.3, recoveries 0.8, and everything 0.8 at low frame rates). What counts for the player is the real
// rate, so the factor is measured every frame from the clock itself, remembered per state and clip time, and divided out. g_pace is the real rate that is wanted.
struct RateMem { uint32_t id; uint8_t f[64]; };              // factor * 100 per 0.05 s of clip time, 0 = not seen yet
static RateMem g_rates[160] = {}; static int g_rateN = 0; static float g_rateReal = 1.f, g_rateF = 1.f; static volatile LONG g_rateOn = 1;      // script "rate 0|1"
static RateMem* RateOf(uint32_t id) {
    for (int i = 0; i < g_rateN; i++) if (g_rates[i].id == id) return &g_rates[i];
    if (g_rateN >= 160) g_rateN = 0; RateMem& m = g_rates[g_rateN++]; m = {}; m.id = id; return &m;
}
static void PaceWrite(uint8_t* slot0, float dt) {
    static uint32_t lid = 0; static float lclk = 0.f, lset = 1.f; static int odd = 0;
    float k = (1.f + (g_pace - 1.f) * g_tempo) * BerserkSpeed(); k = k < 0.02f ? 0.02f : k > 5.f ? 5.f : k; const float want = k;
    __try {
        uint8_t* node = *(uint8_t**)slot0; const uint32_t id = node ? *(uint32_t*)node : 0; const float clk = ClipT(slot0);
        if (id != lid) { lid = id; g_rateF = 1.f; odd = 0; }
        else if (dt > 0.004f && dt < 0.08f && lset > 0.2f && clk > lclk) {
            const float real = (clk - lclk) / dt, f = real / lset; g_rateReal += (real - g_rateReal) * 0.3f;
            if (f > 0.12f && f < 1.5f) {
                if (fabsf(f - g_rateF) > 0.22f) { if (++odd >= 2) { g_rateF = f; odd = 0; } } else { odd = 0; g_rateF += (f - g_rateF) * 0.15f; }
                const int b = (int)(lclk * 20.f); if (!odd && b >= 0 && b < 64) { const float q = fabsf(g_rateF - 1.f) < 0.07f ? 1.f : g_rateF; RateOf(id)->f[b] = (uint8_t)(q * 100.f + 0.5f); }
            }
        }
        lclk = clk;
        if (g_rateOn) {
            const int b = (int)((clk + 0.01f) * 20.f); const uint8_t r = b >= 0 && b < 64 ? RateOf(id)->f[b] : 0; float f = r ? r * 0.01f : g_rateF; if (fabsf(f - 1.f) < 0.07f) f = 1.f; if (f < 0.25f) f = 0.25f;
            k = want / f; if (k > 7.f) k = 7.f;
        }
        *(float*)(slot0 + 0x54) = k; lset = k; g_paceSlot = slot0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
static float WindPace(int type, int kind, float w0, float w1, bool whole = false) {          // speed that brings the blow down after a fixed time
    const float at = w0 + (w1 - w0) * 0.35f; const bool col = BaseOf(type) == 700;
    if (kind == 4) return 1.0f; if (kind == 5) return 2.4f; if (type == 780) { const float want = kind == 1 ? 0.42f : kind == 2 ? 0.75f : 0.95f, k = at / want; return k < 1.f ? 1.f : k > 2.1f ? 2.1f : k; }
    const float want = col ? (kind == 1 ? 3.0f : 4.0f) : kind == 1 ? 0.60f : kind == 2 ? 0.95f : 1.30f, k = at / want, top = col ? 2.6f : whole ? (std::max)(1.35f, (std::min)(2.2f, at / 2.6f)) : kind == 1 ? 1.45f : 1.35f;      // whole: a state that cannot begin late (the throw after a pick-up)
    return k < 1.f ? 1.f : k > top ? top : k;
}
static const FormAtk* AtkOf(int type) { int t = BaseOf(type); if (t == 780 && g_wpn) t = 7800 + (int)g_wpn; for (const FormAtk& f : kAtk) if (f.type == t) return &f; return nullptr; }

struct WinPatch { float* w; float a, b; };
static std::vector<WinPatch> g_barPatch;                     // also in g_gravPatch, which puts everything back at the end
static void BarsOn(bool on) { for (const WinPatch& p : g_barPatch) __try { p.w[0] = on ? p.a : 1e9f; p.w[1] = on ? p.b : 1e9f; } __except (EXCEPTION_EXECUTE_HANDLER) {} } static volatile LONG g_barsOn = 0;
static bool AttackStart(uint8_t* slot0, uint8_t* me, int kind) {                  // kind: 1.. = row of the move table
    const int type = BaseOf((int)*(uint16_t*)(me + 0x44));
    const FormAtk* f = NativeGroup(type) != 101 ? AtkOf(type) : nullptr;
    uint32_t id = (uint32_t)g_atkForce; const int row = kind - 1; kind = 1; const bool first = row < 0 && g_roarAsk; if (first) { id = (uint32_t)InterlockedExchange(&g_roarAsk, 0); kind = 4; }
    if (f && row >= 0 && row < kMoves && f->m[row].ids[0]) {
        const AtkMove& m = f->m[row]; kind = m.kind; int n = 0; while (n < 6 && m.ids[n]) n++;
        static DWORD last[kMoves] = {}; if (GetTickCount() - last[row] > 2500) g_comboIx[row] = 0; last[row] = GetTickCount();          // a combo starts with its first blow again after a pause
        if (!id) id = m.ids[g_comboIx[row]++ % n];
    }
    if (!id) { if (f || first) return false; id = 2010125; }                                // ordinary Titan set: reach and grab
    const uint64_t t = FindTransitionTo(slot0, id);
    if (!t) { Log("attack: no way into state %u from here", id); return false; }
    if (f && row >= 0 && row < kMoves && !strcmp(f->m[row].name, "Berserk")) BerserkStart();
    float w0 = 0.45f, w1 = 0.9f; const HitInfo* hi = nullptr; __try { hi = HitOf(type, *(int*)(*(uint8_t**)(t + 0xd8) + 4), id); } __except (EXCEPTION_EXECUTE_HANDLER) {}
    bool none = false; if (hi) { w0 = hi->w0; w1 = hi->w1; none = w0 < 0.f; } else if (!NodeWindow(*(uint8_t**)(t + 0xd8), &w0, &w1)) none = f && kind < 4; if (none) { w0 = 1.5f; w1 = 1.6f; }
    float r0 = 0.f, r1 = 0.f; const bool roar = kind == 4 && NodeRoar(*(uint8_t**)(t + 0xd8), &r0, &r1); if (roar) { w0 = r0; w1 = r1; none = false; if (type != 780 && r0 > 1.45f) g_askStart = r0 - 1.35f; }      // he breathes in for a good second, no longer (the War Hammer Titan makes her weapon first)
    if (w0 > (BaseOf(type) == 700 ? 40.f : 12.f)) { w0 = 0.6f; w1 = 1.2f; }
    if (kind == 5) g_askStart = w0 - 2.35f;                                         // a weapon forms: from the first spark on
    else if (BaseOf(type) != 700 && !g_atkForce && kind != 4 && !none) {                                  // very long wind-ups (the War Hammer's special strikes 5.8 s into its clip): begin late enough that the blow lands in time
        const bool wh = type == 780; const float at = w0 + (w1 - w0) * 0.35f, want = wh ? (kind == 1 ? 0.55f : kind == 2 ? 0.90f : 1.25f) : kind == 1 ? 1.0f : kind == 2 ? 1.6f : 2.6f, full = at - want * (wh ? 2.1f : 1.35f), late = hi && hi->make > 0.f && g_wpn != hi->wpn ? (std::min)(full, hi->make) : full; if (late > 0.15f) g_askStart = late;
    }
    if (first) { BarsOn(true); g_barsOn = 1; } else if (g_barsOn) { g_barsOn = 0; BarsOn(false); }
    AskT(slot0, t);
    g_run = { true, id, GetTickCount(), w0, w1, false, kind, 0, GetTickCount(), 0.f, -1.f, 0.f, 0.f }; g_run.none = none; g_run.open = !hi && !none && !roar && g_winOpen; g_run.roar = roar; g_runOn = 1; InterlockedIncrement(&g_blowId); g_pace = none ? 1.6f : roar && type == 780 ? 1.7f : WindPace(type, kind, w0, w1); g_moveHot = row;
    g_glide[0] = g_vel[0]; g_glide[1] = g_vel[1]; g_glideT = 0.f;
    g_atkActive = 1; g_atkSavedTeam = -1;                                              // he is the Titans' enemy all the time (DriveOn)
    const bool shot = hi && (hi->mode == 1 || hi->mode >= 3), aim = ChooseHeading(me, kind >= 4 || (hi && hi->mode == 2) ? 0.f : shot ? 25000.f : (hi ? hi->reach : f ? f->reach : 1500.f) * 1.5f, shot); g_lunge = kind >= 4 || none || hi && hi->mode ? 0.f : (f ? f->reach : 1500.f) * (g_camRun || g_speedNow > 1500.f ? 0.85f : 0.50f);
    Log(none ? "attack: %s, state %u, the blow follows later (%.1f, %.1f), speed %.2f%s" : "attack: %s, state %u, hit window %.2f - %.2f s, speed %.2f%s", row >= 0 && row < kMoves && f && f->m[row].ids[0] && !g_atkForce ? f->m[row].name : roar ? "Roar" : "test", id, w0, w1, g_pace, aim ? ", aimed at a Titan" : "");
    return true;
}
static bool g_locoBreak = false;                             // the recovery after a blow may be cut short by walking off
static int g_redoN = 0; static volatile DWORD g_redoT = 0;      // a weapon change that a fall broke off (the old weapon is dissolved, the new one not made yet) begins again as soon as he stands; at most twice (NOTES 57)
static void AttackEnd(uint8_t* me) {
    if (g_barsOn) { g_barsOn = 0; BarsOn(false); }
    if (g_run.on && g_run.kind == 5) { if (g_run.hit) g_redoN = 0; else if (g_run.seen && g_redoN < 2) { g_redoN++; g_redoT = GetTickCount() + 2500; } }
    g_run.on = false; g_runOn = 0; g_pace = 1.f; g_headDone = true; g_moveHot = -1;
    if (g_atkActive) {                                          // the Scout always stands on the same side as his Titan: the blows of the form really hurt everything on the other side
        g_atkActive = 0; ClearTarget(me);
        if (g_atkSavedTeam >= 0) { SetTeam(me, g_atkSavedTeam); if (g_playerChar) SetTeam(g_playerChar, g_atkSavedTeam); }
        g_atkSavedTeam = -1;
    }
}
// Once per frame for the driven Titan. Returns true while a blow is being played (the stick is ignored then).
static bool AttackFrame(uint8_t* slot0, uint8_t* me, float dt, bool moveHeld) {
    FlyTick(me);
    static uint32_t was = 0; uint32_t down = 0; const bool focus = GameHasFocus(), kl = g_scrAttack != 0; uint32_t pad = PadDown(); if (pad & PB_L3) pad = 0;
    if (const FormAtk* f = AtkOf((int)*(uint16_t*)(me + 0x44))) for (int i = 0; i < kMoves && f->m[i].vk; i++) { const bool kb = focus && (GetAsyncKeyState(LayoutVk(f->m[i].vk)) & 0x8000); if (kb || PadHit(pad, f->m[i].vk) || (i == 0 && kl)) { if (kb) g_padUi = 0; down |= 1u << i; if (!(was & (1u << i))) g_want = i + 1; } }
    was = down;
    const LONG sk = InterlockedExchange(&g_scrKey, 0); if (sk > 0) g_want = (int)sk; else if (sk < 0) { const FormAtk* f = AtkOf((int)*(uint16_t*)(me + 0x44)); for (int i = 0; f && i < kMoves && f->m[i].vk; i++) if (f->m[i].kind == -sk) { g_want = i + 1; break; } if (!f) g_want = 1; }
    if (g_jumping) { if (g_run.on) AttackEnd(me); return false; }                       // a blow asked for in the air follows the landing
    if (!g_run.on) {
        if (g_roarAsk) return AttackStart(slot0, me, 0);
        if (g_redoT && !g_want) {
            uint8_t* n0 = *(uint8_t**)slot0; const int c0 = n0 ? *(int*)(n0 + 4) : 5050; if ((int)(GetTickCount() - g_redoT) > 0) g_redoT = 0;
            else if (c0 != 5050 && !((c0 == 5055 || c0 == 5065) && ClipT(slot0) < 0.3f)) { g_redoT = 0; if (const FormAtk* f = AtkOf((int)*(uint16_t*)(me + 0x44))) for (int i = 0; i < kMoves && f->m[i].vk; i++) if (f->m[i].kind == 5) { g_want = i + 1; Log("weapon: the change was broken off, he does it again"); break; } }
        } else if (g_want) g_redoT = 0;
        if (!g_want) { if (kl && g_scrAttack) g_want = 1; else return false; }
        const int k = g_want; g_want = 0;
        return AttackStart(slot0, me, k);
    }
    uint32_t cur = 0; int clip = 0; uint8_t* nd = nullptr;
    __try { nd = *(uint8_t**)slot0; if (nd) { cur = *(uint32_t*)nd; clip = *(int*)(nd + 4); } } __except (EXCEPTION_EXECUTE_HANDLER) { nd = nullptr; }
    const bool pending = g_openW != nullptr; const int type = BaseOf((int)*(uint16_t*)(me + 0x44)); const FormAtk* ff = AtkOf(type);
    const float all = (GetTickCount() - g_run.start) / 1000.f;
    bool land = false;
    if (nd && !pending && cur != g_run.seen) {
        const bool rest = clip >= 5000 && clip < 6000;
        if (!g_run.seen && cur != g_run.id && rest) { if (all > 0.7f) { Log("attack: state %u was not taken (still in %u)", g_run.id, cur); AttackEnd(me); return false; } return true; }
        if (g_run.seen && !g_run.hit && !g_run.none && g_run.lastClip >= g_run.w0) land = true;         // the clip ended inside its hit window: the blow counts now
        const HitInfo* hf = cur != g_run.id && !rest ? HitOf(type, clip, cur) : nullptr;
        if (hf && (uint32_t)hf->clip == cur) {                                          // the state the pick-up leads into: the throw itself
            g_run.none = hf->w0 < 0.f; g_run.open = false; g_run.w0 = g_run.none ? 1.5f : hf->w0; g_run.w1 = g_run.none ? 1.6f : hf->w1; g_run.hit = false; g_run.stop = 0.f; g_run.froze = false; InterlockedIncrement(&g_blowId); g_pace = g_run.none ? 1.6f : WindPace(type, g_run.kind, g_run.w0, g_run.w1, true);
            if (hf->mode) { ChooseHeading(me, hf->mode == 2 ? 0.f : hf->reach, hf->mode != 2); g_lunge = 0.f; } Log("attack: goes on in state %u, hit window %.2f - %.2f s, speed %.2f", cur, g_run.w0, g_run.w1, g_pace);
        } else if (cur != g_run.id && !rest && !hf) {                                  // a follow-up state: with a hit window of its own it lands its own blow (some blows start in an empty state that leads on at once)
            float w0, w1; const float gone = (std::max)(0.f, g_run.lastClip);
            if (NodeWindow(nd, &w0, &w1) && w0 < (BaseOf(type) == 700 ? 40.f : 12.f)) { const bool combo = g_run.hit || land; g_run.w0 = w0; g_run.w1 = w1; g_run.hit = false; g_run.none = false; g_run.open = g_winOpen; g_run.stop = 0.f; InterlockedIncrement(&g_blowId); g_pace = WindPace(type, g_run.kind, w0, w1, true); if (combo) { ChooseHeading(me, (ff ? ff->reach : 1500.f) * 1.5f); g_lunge = (ff ? ff->reach : 1500.f) * 0.45f; } }
            else if (!g_run.none) { g_run.w0 = (std::max)(0.05f, g_run.w0 - gone); g_run.w1 = (std::max)(0.05f, g_run.w1 - gone); if (g_run.hit || land) g_run.w1 = 0.f; }
        }
        g_run.seen = cur; g_run.virt = 0.f; g_run.lastClip = -1.f; g_run.still = 0.f;
    }
    if (!g_run.hit) AimFrame(me, dt);
    float t = 0.f;
    if (g_run.seen) {                                                                   // time inside the clip; should its clock stand still, the time that ought to have passed
        const float ct = ClipT(slot0); g_run.virt += dt * g_pace * BerserkSpeed(); g_run.still = ct == g_run.lastClip ? g_run.still + dt : 0.f; g_run.lastClip = ct;
        t = g_run.still > 0.35f ? (std::max)(ct, g_run.virt) : ct;
    }
    if (g_run.stop > 0.f) { g_run.stop -= dt; if (g_run.stop <= 0.f) g_pace = !g_run.hit ? WindPace(type, g_run.kind, g_run.w0, g_run.w1) : BaseOf(type) == 700 ? 2.2f : 1.3f; }         // end of the short freeze on impact: recover briskly
    const bool out = clip >= 5000 && clip < 6000 && g_run.seen && all > 0.25f;          // back in a standing / walking state: the blow is over (or was knocked out of him)
    if (!out && g_run.seen && !g_run.hit && !g_run.none && t >= g_run.w0 + (g_run.w1 - g_run.w0) * 0.35f) { g_run.hit = true; land = true; }
    // the new weapon is there: now, not earlier, the flags of the old ones go (while the game dissolves their models it still looks at them), and the new one counts at once instead of at the end of the clip
    if (g_run.seen && !g_run.hid && type == 780) if (const HitInfo* hd = HitOf(type, clip, cur)) if (hd->drop) { g_run.hid = true; WpnHide(*(uint8_t**)(me + 0xb00), hd->drop & ~(hd->wpn ? 1 << (hd->wpn - 1) : 0)); }
    if (g_run.seen && !g_run.dropped && type == 780) if (const HitInfo* hd = HitOf(type, clip, cur)) if (hd->drop && t >= (hd->make > 0.f ? hd->make + 1.30f : hd->w1 + 0.05f)) { g_run.dropped = true; WpnDrop(me, hd->drop, hd->wpn); }
    {   const HitInfo* hi = HitOf(type, clip, cur); const int mode = hi ? hi->mode : 0; const float reach = (hi ? hi->reach : ff ? ff->reach : 1500.f) * BerserkReach() * g_atkReach; const bool blow = g_strikeOn && g_run.kind < 4 && !g_run.none, sweep = blow && (mode == 0 || mode == 2) && !out && g_run.seen && t >= g_run.w0 - 0.10f && (g_run.open || t <= g_run.w1 + 0.15f);
        const int n = (sweep || (blow && land)) ? StrikeAround(me, reach, mode, g_head) : 0; g_run.total += n;
        if (n && !g_run.froze && mode != 3 && mode != 4) { g_run.froze = true; g_run.stop = g_run.kind == 1 ? 0.06f : 0.10f; g_pace = 0.06f; Shake(FormH() * (g_run.kind == 1 ? 0.010f : 0.018f)); }
        if (land) {
            if (!g_run.total && blow && g_run.near_ < 6000.f) Log("attack: blow lands %.2f s after the button (0 hit; the nearest Titan is %.1f m away, %.0f degrees off)", all, g_run.near_ / 100.f, acosf((std::max)(-1.f, (std::min)(1.f, g_run.side))) * 57.3f); else Log("attack: blow lands %.2f s after the button (%d hit)", all, g_run.total);
            if (!g_run.froze) { g_pace = g_run.kind == 4 ? 1.15f : BaseOf(type) == 700 ? 2.2f : 1.3f; Shake(FormH() * (g_run.kind == 1 || g_run.kind == 5 ? 0.002f : g_run.kind == 4 ? 0.012f : 0.005f)); }
        }
    }
    if (g_run.roar && g_run.seen && !out) { if (t >= g_run.w0 && t < g_run.w1) Shake(FormH() * 0.007f); if (t >= g_run.w0 - 0.15f) g_pace = 1.f; }
    const bool done = g_run.hit && (g_run.kind != 4 || g_run.roar) && g_run.stop <= 0.f && t > g_run.w1 + 0.10f;           // from here on the next blow, a step or a jump may cut the recovery short
    if (g_want && (out || done)) { const int k = g_want; g_want = 0; if (AttackStart(slot0, me, k)) return true; }
    if (out || (!g_run.none && t > g_run.w1 + 6.f) || all > 25.f) { AttackEnd(me); g_locoBreak = false; return false; }
    if (!done) return true;
    g_locoBreak = moveHeld; return false;
}

// ---------------------------------------------------------------- locomotion with the form's own walk / run states (NOTES 44)
// The game's Titan AI never stops thinking for the driven Titan: it keeps asking its motion machine for steps, turns and attacks (transition categories 97 / 7 / 19 / 137 / 135 / 96), and it ends a
// walk whenever its own move order is done. While a form is driven those transitions are closed in the form's own motion bank (an impossible time window); the mod then starts every state itself
// through slot+0x98, which does not look at windows or conditions. LocoRestore puts every window back.
struct LocoDef { int type; uint32_t idle, wStart, wLoop, wStop, rStart, rLoop, rStop, wLoop2, wStop2; };      // wLoop2 / wStop2: the Colossus walks in two separate steps that follow each other (NOTES 50)
static const LocoDef kLoco[] = {
#include "loco.inc"
};
static const LocoDef* g_loco = nullptr;
// Many states exist twice: the game swaps a stand, a walk or a run for a twin with the same clip when the form holds a weapon, is hurt.. (list node+E8h: conditions, +B8h the twin). A twin has an id of its own; taken for an
// unknown state, it could neither be turned nor stopped: he walked on in one direction whatever the keys said. Here every twin counts as the state it stands in for.
static uint32_t CanonId(const LocoDef* d, const uint8_t* node) {
    const uint32_t id = *(const uint32_t*)node; if (!d || id == d->idle || id == d->wStart || id == d->wLoop || id == d->wStop || id == d->rStart || id == d->rLoop || id == d->rStop || id == d->wLoop2 || id == d->wStop2) return id;
    uint32_t m = 0; switch (*(const int*)(node + 4)) { case 5000: m = d->idle; break; case 5350: m = d->wStart; break; case 5354: m = d->wLoop; break; case 5357: m = d->wStop; break; case 5370: m = d->rStart; break; case 5374: m = d->rLoop; break; case 5377: m = d->rStop; break; }
    return m ? m : id;
}
static volatile LONG g_locoOn = 0;
static std::vector<WinPatch> g_winPatch, g_gravPatch; extern std::vector<uint8_t*> g_pairPatch;
static int g_winGroup = -1; static uint64_t g_winNodes = 0;
static uint8_t* BankNodes(int group, size_t* n) {          // node array of a loaded bank (0x140 bytes each)
    *n = 0;
    __try {
        uint8_t* m = *(uint8_t**)(g_base + kRvaBankMgr); if (!m) return nullptr;
        uint8_t* obj = *(uint8_t**)(m + (uintptr_t)group * 0xa8 + 8); if (!obj) return nullptr;
        uint8_t* v = *(uint8_t**)(obj + 8); if (!v) return nullptr;
        uint8_t* b = *(uint8_t**)v; uint8_t* e = *(uint8_t**)(v + 8);
        if (!b || e <= b || (size_t)(e - b) > 0x140 * 2000) return nullptr;
        *n = (size_t)(e - b) / 0x140; return b;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return nullptr; }
}
#include "play.inc"
static bool ShutT(uint32_t from, uint32_t to, uint16_t cat, const LocoDef& d) {
    if (cat == 97 || cat == 7 || cat == 19 || cat == 137 || cat == 135 || cat == 96 || cat == 76) return true;
    if (cat != 65535) return false;
    if (from == d.wStart) return to != d.wLoop;
    if (d.wLoop2 && from == d.wLoop) return to != d.wLoop2;
    if (d.wLoop2 && from == d.wLoop2) return to != d.wLoop;
    if (from == d.wLoop && d.wLoop) return to != d.wLoop;
    if (from == d.rStart && d.rStart) return to != d.rLoop;
    if (from == d.rLoop && d.rLoop) return to != d.rLoop;
    return false;
}
static int ShutNode(uint8_t* node, const LocoDef& d, WinPatch* out, int cap) {      // returns how many windows of this node were closed
    int n = 0;
    __try {
        uint8_t* lst = *(uint8_t**)(node + 0xd0); if (!lst) return 0;
        uint8_t** b = *(uint8_t***)(lst + 8); uint8_t** e = *(uint8_t***)(lst + 0x10);
        if (!b || e < b || (size_t)(e - b) > 5000) return 0;
        for (; b != e && n < cap; ++b) {
            uint8_t* t = *b; if (!t) continue;
            uint8_t* tg = *(uint8_t**)(t + 0xd8); if (!tg) continue;
            if (!ShutT(CanonId(&d, node), CanonId(&d, tg), *(uint16_t*)(t + 0xe8), d)) continue;
            float* w = (float*)(t + 0x14); if (w[0] == kShut0) continue;
            out[n].w = w; out[n].a = w[0]; out[n].b = w[1]; n++; w[0] = kShut0; w[1] = kShut1;
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    return n;
}
static void OpenWin(const WinPatch& p) { __try { if (p.w[0] == kShut0 && p.w[1] == kShut1) { p.w[0] = p.a; p.w[1] = p.b; } } __except (EXCEPTION_EXECUTE_HANDLER) {} }
// ---------------------------------------------------------------- the Scout's models (NOTES 44)
// controller+0x308 = visual component (vtable exe+0x3b20a98, +8 = the controller). Body model: *(*(*(vis+0x40)+0xE0)+0x28); gear models: the references at vis+0x278.. (each reference: +0x28 = model).
// Model+0x114 bit 31 is the game's own "draw nothing" switch (FUN_142b411a0 mode 1).
static const uintptr_t kRvaVisualVt = 0x3b20a98, kRvaModelVt = 0x3571350;
static volatile LONG g_hideModels = 1;
static uint8_t* g_hidden[40]; static uint32_t g_hiddenMask[40][3]; static int g_hiddenN = 0;   // model + its three draw-pass masks (+0x380 / +0x384 / +0x388, FUN_1402af2d0); all three 0 = in no pass, shadow included
static void HideRef(uint8_t* ref) {
    if ((uintptr_t)ref < 0x10000000000ull || (uintptr_t)ref > 0x7ff000000000ull || ((uintptr_t)ref & 7)) return;
    __try {
        uint8_t* m = *(uint8_t**)(ref + 0x28);
        if ((uintptr_t)m < 0x10000000000ull || (uintptr_t)m > 0x7ff000000000ull || ((uintptr_t)m & 7) || *(uintptr_t*)m != g_base + kRvaModelVt) return;
        uint32_t* f = (uint32_t*)(m + 0x114); uint32_t* k = (uint32_t*)(m + 0x380);
        int i = 0; while (i < g_hiddenN && g_hidden[i] != m) i++;
        if (i == g_hiddenN) { if (g_hiddenN >= 40) return; for (int j = 0; j < 3; j++) g_hiddenMask[i][j] = k[j] ? k[j] : 0xffffffffu; g_hidden[g_hiddenN++] = m; }
        k[0] = k[1] = k[2] = 0;
        *f |= 0x80000000u;
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
// Display record *(instance+0x190): +0x14 bit 0x10 = body not drawn (FUN_1434537c0 turns it into the model bit every frame), bit 0x20 = the gear update returns at once, so our model bits on the gear stay.
struct HidRec { uint8_t* rec; uint32_t had; };
static HidRec g_hidRec[4]; static int g_hidRecN = 0;
static void HideVisual(uint8_t* ctl) {
    __try {
        uint8_t* vis = *(uint8_t**)(ctl + 0x308);
        if (!vis || *(uintptr_t*)vis != g_base + kRvaVisualVt || *(uint8_t**)(vis + 8) != ctl) return;
        uint8_t* inst = *(uint8_t**)(vis + 0x40);
        if (!inst) return;
        uint8_t* rec = *(uint8_t**)(inst + 0x190);
        if ((uintptr_t)rec > 0x10000000000ull && (uintptr_t)rec < 0x7ff000000000ull) {
            uint32_t* f = (uint32_t*)(rec + 0x14);
            int i = 0; while (i < g_hidRecN && g_hidRec[i].rec != rec) i++;
            if (i == g_hidRecN && g_hidRecN < 4) { g_hidRec[g_hidRecN].rec = rec; g_hidRec[g_hidRecN++].had = *f & 0x30; }
            if (i < g_hidRecN && (*f & 0x30) != 0x30) *f |= 0x30;
            // opacity = [+0x1C] * [+0x20] * [+0x28]; +0x28 is the game's own fade factor with its speeds at +0x2C (in) / +0x30 (out) and the end value +0x34
            if (i < g_hidRecN) { *(float*)(rec + 0x28) = 0.f; *(float*)(rec + 0x2c) = 0.f; *(float*)(rec + 0x30) = 0.f; }
        }
        HideRef(*(uint8_t**)(inst + 0xe0)); HideRef(*(uint8_t**)(inst + 0xe8));
        for (int o = 0x278; o <= 0x3f8; o += 8) HideRef(*(uint8_t**)(vis + o));
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
static uint8_t* g_hideOwner = nullptr;                    // the Scout whose models are hidden
static void HideScout(uint8_t* ctl, uint8_t* scout) {     // every frame while transformed (the game may swap gear models); his horse (char+0xB38, linked both ways) too
    if (!g_hideModels) return;
    g_hideOwner = scout;
    HideVisual(ctl);
    __try {
        uint8_t* horse = *(uint8_t**)(scout + 0xb38);
        if ((uintptr_t)horse > 0x10000000000ull && (uintptr_t)horse < 0x7ff000000000ull && *(uintptr_t*)(horse + 0x8d0) == g_base + kRvaComponentVt && *(uint8_t**)(horse + 0xb38) == scout) {
            uint8_t* hc = *(uint8_t**)(horse + 0xb00);
            if (hc) HideVisual(hc);
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
static void ShowScout() {
    int n = 0, r = 0;
    for (int i = 0; i < g_hidRecN; i++) { __try { uint32_t* f = (uint32_t*)(g_hidRec[i].rec + 0x14); *f = (*f & ~0x30u) | g_hidRec[i].had; *(float*)(g_hidRec[i].rec + 0x2c) = 0.f; *(float*)(g_hidRec[i].rec + 0x30) = 0.f; *(float*)(g_hidRec[i].rec + 0x28) = 1.f; r++; } __except (EXCEPTION_EXECUTE_HANDLER) {} }
    for (int i = 0; i < g_hiddenN; i++) { __try { uint8_t* m = g_hidden[i]; if (*(uintptr_t*)m == g_base + kRvaModelVt) { *(uint32_t*)(m + 0x114) &= 0x7fffffffu; for (int j = 0; j < 3; j++) ((uint32_t*)(m + 0x380))[j] = g_hiddenMask[i][j]; n++; } } __except (EXCEPTION_EXECUTE_HANDLER) {} }
    if (g_hiddenN || g_hidRecN) Log("scout: %d of %d hidden models and %d of %d display records are back", n, g_hiddenN, r, g_hidRecN);
    g_hiddenN = 0; g_hidRecN = 0;
}
// The game's update gate, controller+0xb8: bit 56 = skip the whole controller this frame (set every second frame for characters far from the player: that is why a form's animation stuttered when the Scout
// had drifted away), bit 27 = never skip. The form always gets bit 27. The Scout gets bit 56 for as long as the player is a Titan: no aiming, no lock-on, no hooks, no falling - he is only carried along.
static volatile LONG g_sleepN = 0, g_awakeN = 0;
static void GateSleep(uint8_t* ctl) { g_sleepCtl = ctl; if (g_sleepSlot) *g_sleepSlot = ctl; }
static void WakeScout() {
    g_rootRec = nullptr; HullTick(nullptr, 0.f); if (g_wall) g_wall->form = nullptr;
    uint8_t* c = (uint8_t*)InterlockedExchangePointer((void* volatile*)&g_sleepCtl, nullptr); if (!c) return;
    if (g_aimSlot) *g_aimSlot = nullptr; if (g_sleepSlot) *g_sleepSlot = nullptr; if (g_pureSlot) *g_pureSlot = nullptr; if (g_camSlot) *g_camSlot = nullptr; if (g_hit) { g_hit->form = nullptr; g_hit->scout = nullptr; } if (g_carry) { g_carry->ctl = nullptr; g_carry->on = 0; g_carry->hold = 0; g_carry->mul = 0.f; }
    __try { if (*(uintptr_t*)c == g_base + kRvaControllerVt) { Log("scout: awake again (slept %ld frames, %ld slipped through; %ld camera requests of his attacks dropped)", g_sleepN, g_awakeN, g_camSlot ? (long)InterlockedExchange((volatile LONG*)((uint8_t*)g_camSlot + 8), 0) : 0L); } } __except (EXCEPTION_EXECUTE_HANDLER) {}
    g_sleepN = g_awakeN = 0;
}
static volatile LONG g_pure = 1;                           // script "pure 0|1": the animation's own step only
static void GateTick(uint8_t* ch) {                        // before a character's update
    __try {
        uint8_t* ctl = *(uint8_t**)(ch + 0xb00); if (!ctl || *(uintptr_t*)ctl != g_base + kRvaControllerVt) return;
        if (ch == g_driveChar) { InterlockedOr64((volatile LONG64*)(ctl + 0xb8), 1ll << 27); InterlockedAnd64((volatile LONG64*)(ctl + 0xb8), ~(1ll << 56)); if (g_pureSlot) *g_pureSlot = g_pure ? ctl : nullptr; if (g_camSlot) *g_camSlot = ctl; if (g_hit) g_hit->form = ctl; if (g_aimSlot) *g_aimSlot = ch; if (g_carry) g_carry->ctl = ctl; }
        else if (ch == g_playerChar && g_scoutSleep && CtlType(ctl) == g_playerType) { if (g_hit) g_hit->scout = ctl; GateSleep(ctl); FeelNothing(ctl); InterlockedIncrement(&g_sleepN); if (g_drivePin) PinScout(ctl); HideScout(ctl, ch); }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
static void StepGate(uint8_t* node, const LocoDef* d, bool stop);
static void LocoRestore() {
    InterlockedExchange(&g_locoOn, 0);
    if (g_winPatch.empty() && g_gravPatch.empty() && g_pairPatch.empty()) return;
    size_t n = 0; const bool same = BankLoaded(g_winGroup) && (uint64_t)BankNodes(g_winGroup, &n) == g_winNodes;      // never write into a bank the game has unloaded meanwhile
    if (same) AskDone(nullptr, true); else g_openW = nullptr;
    if (same && g_loco && g_loco->wLoop2) { size_t m = 0; uint8_t* nodes = BankNodes(g_winGroup, &m); for (size_t i = 0; i < m; i++) StepGate(nodes + i * 0x140, g_loco, false); }      // loops open, stops closed: as the list below expects them
    if (same) for (const WinPatch& p : g_winPatch) OpenWin(p);
    if (same) for (const WinPatch& p : g_gravPatch) { __try { p.w[0] = p.a; p.w[1] = p.b; } __except (EXCEPTION_EXECUTE_HANDLER) {} }
    g_gravPatch.clear(); g_barPatch.clear();
    if (same) for (uint8_t* p : g_pairPatch) { __try { if (*p == 0x7f) *p = 2; } __except (EXCEPTION_EXECUTE_HANDLER) {} }
    g_pairPatch.clear();
    Log("walk control: %zu AI transitions of motion group %d %s", g_winPatch.size(), g_winGroup, same ? "open again" : "were unloaded by the game, nothing to restore");
    g_winPatch.clear(); g_winGroup = -1; g_winNodes = 0;
}
// The Colossus: 112587264 (from standing: left, right) -> 2354619520 (left step) <-> 2177690579 (right step), each by itself at the end of its clip; he stops through 4160570368 (after a left step) or 549314967
// (after a right one). Which way is open decides what happens at the end of the step he is in: the machine changes over on the exact frame, so nothing stalls.
static void StepGate(uint8_t* node, const LocoDef* d, bool stop) {
    __try {
        const uint32_t id = CanonId(d, node); if (id != d->wStart && id != d->wLoop && id != d->wLoop2) return;
        uint8_t* lst = *(uint8_t**)(node + 0xd0); if (!lst) return; uint8_t** b = *(uint8_t***)(lst + 8); uint8_t** e = *(uint8_t***)(lst + 0x10); if (!b || e < b || (size_t)(e - b) > 5000) return;
        for (; b != e; ++b) {
            uint8_t* t = *b; if (!t || *(uint16_t*)(t + 0xe8) != 65535) continue; uint8_t* tg = *(uint8_t**)(t + 0xd8); if (!tg) continue; const uint32_t to = *(uint32_t*)tg; float* w = (float*)(t + 0x14); if (w == g_openW) continue;
            const bool loop = to == d->wLoop || to == d->wLoop2, halt = to == d->wStop || to == d->wStop2; if (!loop && !halt) continue;
            if (loop != stop) { const bool mid = id == d->wStart && to == d->wStop; w[0] = mid ? 10.0333f : -1.f; w[1] = mid ? 10.3667f : -1.f; } else { w[0] = kShut0; w[1] = kShut1; }
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
static volatile LONG g_shutOn = 1;
static int MuteActs(uint8_t* node, uint16_t act) {          // a state's timed actions: list node+120h, entry +4 / +8 from / to (s), +56h what it does
    int k = 0;
    __try {
        uint8_t* l = *(uint8_t**)(node + 0x120); if (!l) return 0; uint8_t** b = *(uint8_t***)(l + 8); uint8_t** e = *(uint8_t***)(l + 0x10); if (!b || e <= b || e - b > 400) return 0;
        for (; b != e; ++b) if (*b && *(uint16_t*)(*b + 0x56) == act) { float* w = (float*)(*b + 4); if (w[0] < 1e8f) { g_gravPatch.push_back({ w, w[0], w[1] }); w[0] = 1e9f; w[1] = 1e9f; k++; } }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    return k;
}
// Paired animations: list node+128h, entry +8 (byte) = 2: the state at +10h is played by somebody else, the PLAYER. The steam of the Colossus puts him into "blown away, hanging on" (1077788848).
// (Tested: neither its camera nor the ring with the button come from here, see cams, SlowGate and NOTES 57.) Nothing a driven form does may move the sleeping Scout, so the type is set to one nobody knows.
std::vector<uint8_t*> g_pairPatch;
static int MutePairs(uint8_t* node) {
    int k = 0;
    __try {
        uint8_t* l = *(uint8_t**)(node + 0x128); if (!l) return 0; uint8_t** b = *(uint8_t***)(l + 8); uint8_t** e = *(uint8_t***)(l + 0x10); if (!b || e <= b || e - b > 400) return 0;
        for (; b != e; ++b) if (*b && *(*b + 8) == 2) { g_pairPatch.push_back(*b + 8); *(*b + 8) = 0x7f; k++; }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    return k;
}
// FUN_1429aac30 carries out the actions of objects a blow has created (steam clouds, stones). `cmp word [rdx+0Ah],56h / 57h`: slow motion for the player, with a mark (81h) on him. While he is a Titan the compare looks for a type that does not exist.
static void SlowGate(bool off) {
    static const struct { uint32_t rva; uint8_t act; } k[] = { { 0x29ab709, 0x56 }, { 0x29ab937, 0x57 } };
    for (const auto& s : k) { uint8_t* at = (uint8_t*)(g_base + s.rva); const uint8_t head[4] = { 0x66, 0x83, 0x7A, 0x0A }; if (memcmp(at, head, 4) || (at[4] != s.act && at[4] != 0xff)) { Log("slow gate: unexpected code at exe+0x%x", s.rva); continue; }
        DWORD old = 0; if (!VirtualProtect(at, 8, PAGE_EXECUTE_READWRITE, &old)) continue; at[4] = off ? 0xff : s.act; VirtualProtect(at, 8, old, &old); FlushInstructionCache(GetCurrentProcess(), at, 8); }
    // Some clips (the steam, the great blows of the bosses) carry a camera of their own. FUN_142995a00 reads it together with the bones and tells the camera manager: `mov cl,1 ; call FUN_1433e52c0` sets the flag +17F8h for this frame, and
    // sub-camera 15 takes over (the view swung round by up to 140 degrees). With `mov cl,0` nobody asks for it: the player keeps the camera.
    uint8_t* at = (uint8_t*)(g_base + 0x2996815); if (at[0] != 0xB1 || at[1] > 1 || at[2] != 0xE8) { Log("clip camera gate: unexpected code"); return; }
    DWORD old = 0; if (VirtualProtect(at, 3, PAGE_EXECUTE_READWRITE, &old)) { at[1] = off ? 0 : 1; VirtualProtect(at, 3, old, &old); FlushInstructionCache(GetCurrentProcess(), at, 3); }
}
static void ActsDump(int group, uint32_t state) {          // script "acts [state]": the timed actions of a state (default: the run and walk loops) of the form's motion bank
    size_t n = 0; uint8_t* b = BankNodes(group, &n); if (!b) { Log("acts: bank %d not there", group); return; }
    for (size_t i = 0; i < n; i++) {
        uint8_t* nd = b + i * 0x140;
        __try {
            const uint32_t id = *(uint32_t*)nd; if (state ? id != state : !(g_loco && (id == g_loco->rLoop || id == g_loco->wLoop || id == g_loco->rStart))) continue;
            uint8_t* l = *(uint8_t**)(nd + 0x120); uint8_t** a = l ? *(uint8_t***)(l + 8) : nullptr; uint8_t** e = l ? *(uint8_t***)(l + 0x10) : nullptr;
            Log("acts: state %u clip %d: %d actions", id, *(int*)(nd + 4), a && e > a ? (int)(e - a) : 0);
            for (; a && a < e; ++a) { const uint8_t* t = *a; if (!t) continue; char hx[200]; int k = 0; for (int j = 0x0c; j < 0x58 && k < 190; j += 2) k += _snprintf_s(hx + k, sizeof(hx) - k, _TRUNCATE, "%04x ", *(const uint16_t*)(t + j));
                Log("acts:   code %02x  %.3f - %.3f  %s", *(const uint16_t*)(t + 0x56), *(const float*)(t + 4), *(const float*)(t + 8), hx); }
        } __except (EXCEPTION_EXECUTE_HANDLER) {}
    }
}
static void MuteNow(uint16_t act) {                         // script "mute <hex>": one more kind of action off, for as long as this form is driven (tests)
    size_t n = 0; uint8_t* nodes = g_locoOn ? BankNodes(g_winGroup, &n) : nullptr; int k = 0; for (size_t i = 0; i < n; i++) k += MuteActs(nodes + i * 0x140, act); Log("mute: %d actions %02x are off", k, act);
}
static void LocoStart(int type) {
    LocoRestore(); SlowGate(false);
    g_loco = nullptr; for (const LocoDef& d : kLoco) if (d.type == BaseOf(type)) g_loco = &d;
    const int group = NativeGroup(type);
    if (!g_loco || group == 101) { g_loco = nullptr; Log("walk control: type %d uses the ordinary Titan set", type); return; }
    size_t n = 0; uint8_t* nodes = BankNodes(group, &n); if (!nodes) { g_loco = nullptr; return; }
    if (g_shutOn) {
        static WinPatch buf[6000];
        for (size_t i = 0; i < n; i++) { const int k = ShutNode(nodes + i * 0x140, *g_loco, buf, 6000); g_winPatch.insert(g_winPatch.end(), buf, buf + k); }
        // Fall gravity (node+0x70, and +0x74 next to it): every form falls with 1.0 / 0.86, only the Beast's fall state 430810 has 15 / 15 (the AI uses it to slam him down). In a jump that tore him out of the arc.
        int heavy = 0;
        for (size_t i = 0; i < n; i++) { uint8_t* nd = nodes + i * 0x140; float* g = (float*)(nd + 0x70); if (*(int*)(nd + 4) == 5050 && g[0] > 3.f && g[0] < 100.f) { g_gravPatch.push_back({ g, g[0], g[1] }); g[0] = 1.f; g[1] = 0.86f; heavy++; } }
        if (heavy) Log("walk control: %d fall states of this form had many times the normal gravity; normal while you drive", heavy);
        // Action E7h puts the button challenge of the real boss fight (ring on the screen, its own camera) on the PLAYER: 18 states of the Colossus carry it (all his steam), one of Eren's (NOTES 57). It never comes due while you drive.
        // Action 1Eh (value 8000) is the camera of the boss fight: it lays effect 73h on the player; 41 states of the Colossus and 3 of the Beast. 56h / 57h (slow motion) come with the objects a blow creates, see SlowGate.
        int qte = 0, cams = 0;
        for (size_t i = 0; i < n; i++) { qte += MuteActs(nodes + i * 0x140, 0xe7); cams += MuteActs(nodes + i * 0x140, 0x1e); }
        int pairs = 0; for (size_t i = 0; i < n; i++) pairs += MutePairs(nodes + i * 0x140);
        // Action 3Eh starts a screen effect by its number (21h in the great roar: streaks, colour fringes and dark edges), 25h (only in the great roar) the black bars without the HUD: boss presentation, shown to the PLAYER. The streaks never
        // come, the bars only with the roar of the arrival, where the camera scene runs anyway.
        int scr = 0; for (size_t i = 0; i < n; i++) { scr += MuteActs(nodes + i * 0x140, 0x3e); const size_t at = g_gravPatch.size(); MuteActs(nodes + i * 0x140, 0x25); g_barPatch.insert(g_barPatch.end(), g_gravPatch.begin() + at, g_gravPatch.end()); }
        if (scr) Log("walk control: %d screen effects of his moves are off, %d black bars only on arrival", scr, (int)g_barPatch.size());
        if (qte || pairs || cams) Log("walk control: %d button challenges, %d boss cameras and %d paired animations of the boss fight are off while you drive", qte, cams, pairs); SlowGate(true);
        // Action 05h is the game's camera jolt at a foot's impact, by distance from the camera. These forms are bosses, so it is strong; for the player the camera stands right beside him and every stride shook the whole picture (players:
        // "horrible screenshake" running as the Armored or the Female Titan). Off in the walking and running states unless StepShake=1; the Colossus keeps his. Blows and landings keep theirs.
        if (!g_stepShake && g_loco->type != 700 && g_loco->type != 770) {
            int jolt = 0;                                   // by clip number (node+4: walk 5350 / 5354 / 5357, run 5370 / 5374 / 5377), which also takes in the twins of these states (CanonId)
            for (size_t i = 0; i < n; i++) { const int clip = *(const int*)(nodes + i * 0x140 + 4); if (clip == 5350 || clip == 5354 || clip == 5357 || clip == 5370 || clip == 5374 || clip == 5377) jolt += MuteActs(nodes + i * 0x140, 0x05); }
            if (jolt) Log("walk control: %d footstep camera jolts of this form are off (StepShake=1 keeps them)", jolt);
        }
        g_winGroup = group; g_winNodes = (uint64_t)nodes;
    }
    InterlockedExchange(&g_locoOn, 1);
    Log("walk control: motion group %d, %zu states, %zu AI transitions closed while you drive", group, n, g_winPatch.size());
}
static uint64_t DirectT(uint8_t* node, uint32_t want) {     // the transition from this state to the wanted one, if there is one (it carries the right blend)
    __try {
        uint8_t* lst = *(uint8_t**)(node + 0xd0); if (!lst) return 0;
        uint8_t** b = *(uint8_t***)(lst + 8); uint8_t** e = *(uint8_t***)(lst + 0x10); if (!b || e < b || e - b > 5000) return 0;
        for (; b != e; ++b) { uint8_t* t = *b; if (!t) continue; uint8_t* tg = *(uint8_t**)(t + 0xd8); if (tg && *(uint32_t*)tg == want) return (uint64_t)t; }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    return 0;
}
static DWORD g_locoT = 0;
static void Go(uint8_t* slot0, uint8_t* node, uint32_t id, float start = -1.f) {
    if (!id || GetTickCount() - g_locoT < 90) return;
    if (start > 0.04f) g_askStart = start;                  // begin where the clip already has the speed the body has
    uint64_t t = DirectT(node, id); if (!t) t = FindTransitionTo(slot0, id);
    if (t) { AskT(slot0, t); g_locoT = GetTickCount(); }
}
static float StatOf(uint8_t* me, int off) { __try { uint8_t* st = *(uint8_t**)(*(uint8_t**)(me + 0xb00) + 0x2f0); const float v = st ? *(float*)(st + off) : 0.f; return v > 0.5f && v < 400.f ? v * 60.f : 0.f; } __except (EXCEPTION_EXECUTE_HANDLER) { return 0.f; } }      // stats are cm per 1/60 s: 18h walk, 1Ch run, 20h sprint; result in cm/s
static const float kRunRate = 1.40f, kWalkRate = 1.25f;       // the Female's run: stride 30 m/s at rate 1 -> 41 m/s; the body follows the planted foot, so legs and ground stay together at any rate
static volatile LONG g_carryOn = 1;                        // script "carry 0|1"
static volatile float g_stepTurn = 0.f;                     // degrees per second added to the form's own turning while it walks or runs (script "stepturn")
// ---- how fast a start clip moves by itself at every moment (m/s per clip second), learned from the clip's own root motion and kept in mod\pace.bin. With it the playback rate is lowered BEFORE the clip gets
// faster than the loop after it; reacting to the measured speed was 0.1 s late: 59 m/s, then 41 (NOTES 50).
struct NatCurve { uint32_t id; float v[72]; };             // bins of 0.05 s, cm/s; 0 = not seen yet
static NatCurve g_nat[40] = {}; static volatile LONG g_natDirty = 0; static bool g_natLoaded = false;
#define kNatFile DataPath("pace.bin")
static void NatLoad() { if (g_natLoaded) return; g_natLoaded = true; FILE* f = nullptr; if (!fopen_s(&f, kNatFile, "rb") && f) { if (fread(g_nat, 1, sizeof(g_nat), f) != sizeof(g_nat)) memset(g_nat, 0, sizeof(g_nat)); fclose(f); } }
static void NatSave() { if (!InterlockedExchange(&g_natDirty, 0)) return; FILE* f = nullptr; if (!fopen_s(&f, kNatFile, "wb") && f) { fwrite(g_nat, 1, sizeof(g_nat), f); fclose(f); } }
static NatCurve* NatOf(uint32_t id, bool make) { for (NatCurve& c : g_nat) { if (c.id == id) return &c; if (!c.id) { if (!make) return nullptr; c.id = id; return &c; } } return nullptr; }
static void NatLearn(uint32_t id, float ct, float own) {   // once per frame, after the step: own = the root motion of this frame, cm
    static uint32_t lid = 0; static float lct = 0.f; const float dc = ct - lct; const bool same = id == lid; lid = id; const float from = lct; lct = ct;
    if (!g_loco || (id != g_loco->rStart && id != g_loco->wStart) || !same || dc < 0.004f || dc > 0.2f || ct >= 3.55f) return;
    NatCurve* c = NatOf(id, true); if (!c) return; const float v = own / dc; if (!(v >= 0.f && v < 20000.f)) return;
    for (int b = (int)(from * 20.f); b <= (int)(ct * 20.f) && b < 72; b++) { float& q = c->v[b]; q = q > 0.f ? q + (v - q) * 0.35f : (std::max)(v, 1.f); } g_natDirty = 1;
}
// the highest speed of the clip between now and `ahead` clip seconds later; 0 = not known yet
static float NatPeak(uint32_t id, float ct, float ahead) {
    const NatCurve* c = NatOf(id, false); if (!c) return 0.f; float top = 0.f; const int a = (int)(ct * 20.f), z = (int)((ct + ahead) * 20.f);
    for (int b = a; b <= z && b < 72; b++) { float q = 0.f; int n = 0; for (int k = b - 1; k <= b + 1; k++) if (k >= 0 && k < 72 && c->v[k] > 0.f) { q += c->v[k]; n++; } if (!n) { if (b == a) return 0.f; break; } top = (std::max)(top, q / n); } return top;
}
// want: 0 stand, 1 walk, 2 run. Called every frame while no blow is being played.
static void LocoFrame(uint8_t* slot0, int want, uint8_t* me, const float* dir, float dt) {
    const LocoDef* d = g_loco; if (!d || !g_locoOn) { g_camRun = 0; return; }
    __try {
        uint8_t* node = *(uint8_t**)slot0; if (!node) return;
        const uint32_t id = CanonId(d, node); const int clip = *(int*)(node + 4); const float ct = ClipT(slot0); const bool col = BaseOf(d->type) == 700;
        const bool walking = id == d->wStart || id == d->wLoop || (d->wLoop2 && id == d->wLoop2), running = d->rStart && (id == d->rStart || id == d->rLoop), stopping = id == d->wStop || id == d->rStop || (d->wStop2 && id == d->wStop2), landing = clip == 5055 || clip == 5065;
        const bool standing = clip == 5000 || clip == 5005 || clip == 5006 || stopping || clip == 5351 || clip == 5352 || clip == 5992 || clip == 5387 || clip == 5391 || (landing && ct > 0.30f);
        if (!g_run.on) g_pace = col ? (walking ? (want == 1 ? 3.0f : 3.7f) : stopping ? 2.6f : 1.f) : running ? (id == d->rStart ? 1.85f : kRunRate) : walking ? (id == d->wStart ? 1.60f : kWalkRate) : stopping || landing ? 1.35f : 1.f;
        if (!g_run.on && !col && (id == d->rStart || id == d->wStart)) {                  // the start clip ends faster than the loop after it: from the moment it reaches the loop's speed, it is slowed so that the body keeps exactly that speed
            const float stride = StatOf(me, id == d->rStart ? 0x1c : 0x18), aim = stride * (id == d->rStart ? kRunRate : kWalkRate);
            static float nat = 0.f; static uint32_t nid = 0; const float sp = sqrtf(g_vel[0] * g_vel[0] + g_vel[1] * g_vel[1]), v = sp / (std::max)(g_rateReal, 0.3f); if (nid != id || ct < 0.1f) { nid = id; nat = 0.f; } nat += (v - nat) * 0.5f;
            const float peak = NatPeak(id, ct, 0.14f);
            if (aim > 100.f && peak > 0.f) g_pace = (std::min)(g_pace, (std::max)(0.85f, aim / peak)); else if (aim > 100.f && nat > 100.f) g_pace = (std::min)(g_pace, (std::max)(1.0f, aim / nat));
        }
        g_camRun = running && want == 2 ? 1 : 0;
        const float along = g_vel[0] * dir[0] + g_vel[1] * dir[1];
        if (g_carry) { if (g_carry->hold && GetTickCount() >= g_holdT) g_carry->hold = 0; const float sp = sqrtf(g_vel[0] * g_vel[0] + g_vel[1] * g_vel[1]), k = (sp > 5400.f ? 5400.f / sp : 1.f) / 60.f; g_carry->v[0] = g_vel[0] * k; g_carry->v[1] = 0.f; g_carry->v[2] = g_vel[1] * k; g_carry->v[3] = 0.f; g_carry->on = want != 0 && g_carryOn; }
        if (want && (walking || running)) TurnForm(me, dir[0], dir[1], (col ? 25.f : running ? g_stepTurn * 0.8f : g_stepTurn) * 0.01745329f * dt);
        {   // footsteps: the clip clock wraps once per cycle of two steps
            static uint32_t sid = 0; static float prev = 0.f, cyc = 0.f; static bool mid = false; const bool loop = (walking && id == d->wLoop) || (running && id == d->rLoop) || (col && walking);
            if (d->wLoop2 && walking) { const float a = id == d->wStart ? 7.1f : 3.9f, b = id == d->wStart ? 14.4f : 1e9f; if (id == sid && ((prev < a && ct >= a) || (prev < b && ct >= b))) { FrameStep(); if (g_stepShake) Shake(FormH() * 0.0060f); } sid = id; prev = ct; }      // the moments his feet touch the ground
            else if (id != sid) { sid = id; prev = ct; cyc = 0.f; mid = false; }
            else if (loop) { bool step = false; if (ct < prev - 0.15f) { cyc = prev; mid = false; step = true; } else if (cyc > 0.3f && !mid && ct > cyc * 0.5f) { mid = true; step = true; } if (step) { FrameStep(); if (g_stepShake || col) Shake(FormH() * (col ? 0.0045f : running ? 0.0050f : 0.0018f)); } prev = ct; }
        }
        {   // Nothing may hold him against the keys. In most states the game itself turns him towards the stick (the Attack Titan within a frame or two), but not with a weapon in his hand: the War Hammer Titan then kept his
            // direction whatever the keys said (NOTES 55). Where no turn comes from the game, he is turned here, quickly but as a movement one can see; and a state the mod does not know ends when the keys are held.
            static float odd = 0.f, own = 0.f, lastA = 0.f, mine = 0.f, wait = 0.f; static DWORD told = 0; float f[2];
            if (want && !g_run.on) {
                odd = !walking && !running && !standing && !landing ? odd + dt : 0.f;
                if ((walking || running) && Facing(me, f)) {
                    const float now = atan2f(f[0], f[1]); float d = atan2f(dir[0], dir[1]) - now, m = now - lastA - mine; while (d > 3.14159265f) d -= 6.2831853f; while (d < -3.14159265f) d += 6.2831853f; while (m > 3.14159265f) m -= 6.2831853f; while (m < -3.14159265f) m += 6.2831853f;
                    const bool game = fabsf(m) > 0.5f * dt; wait = game || fabsf(d) < 0.05f ? 0.f : wait + dt; mine = 0.f; lastA = now;
                    if (wait > 0.06f) {
                        const float top = (col ? 30.f : walking ? 240.f : 300.f) * 0.01745329f, need = (std::min)(top, fabsf(d) * 6.f + 0.3f); own += (need - own) * (std::min)(1.f, dt * 9.f); const float st = (std::min)(own * dt, fabsf(d)); mine = d > 0.f ? st : -st; TurnForm(me, dir[0], dir[1], st);
                        if (fabsf(d) > 0.5f && GetTickCount() - told > 20000) { told = GetTickCount(); Log("walk control: the game does not turn him in state %u (clip %d, weapon %ld, %.0f degrees off), the mod does", *(uint32_t*)node, clip, g_wpn, d * 57.3f); }
                    } else own = 0.f;
                } else { wait = own = mine = 0.f; if (Facing(me, f)) lastA = atan2f(f[0], f[1]); }
                if (odd > 0.9f) { odd = 0.f; Log("walk control: state %u (clip %d, %.2f s) held him although the keys are pressed, walking on", *(uint32_t*)node, clip, ct); Go(slot0, node, want == 2 && d->rStart ? d->rStart : d->wStart); return; }
            } else { odd = own = wait = mine = 0.f; if (Facing(me, f)) lastA = atan2f(f[0], f[1]); }
        }
        if (*(uint64_t*)(slot0 + 0x98)) return;
        if (!col && g_carryOn) {                                 // A step in the ground or a stone under the foot: the game sees no ground for a frame or two, lets him fall and plays the whole landing, 55 m/s -> 0 (NOTES 57).
            static float kv[2] = {}; static DWORD kt = 0; static uint8_t* kw = nullptr; const DWORD now = GetTickCount();      // While the keys are held he goes on running, with the speed he had, as after a jump of his own.
            if (walking || running) { const float sp = sqrtf(g_vel[0] * g_vel[0] + g_vel[1] * g_vel[1]), own = StatOf(me, running ? 0x1c : 0x18) * (running ? kRunRate : kWalkRate) * 1.1f; if (sp > 900.f) { (void)own; const float k = 1.f; kv[0] = g_vel[0] * k; kv[1] = g_vel[1] * k; kt = now; kw = me; } }      // as in build 179; the cap at 1.1 x his own speed (build 180: k = own > 900 && sp > own ? own / sp : 1) is not tested in the game yet
            else if (want && !g_run.on && kw == me && now - kt < 700 && !g_openW && (landing || clip == 5050)) {
                bool ground = landing; uint8_t* rec = *(uint8_t**)(*(uint8_t**)(me + 0xb00) + 0x2f8);
                if (!ground && rec) { const float* p = (const float*)(rec + 0x20); const float o[3] = { p[0], p[1] + 400.f, p[2] }, dn[3] = { 0.f, -1.f, 0.f }, r = RayDist(o, dn, 700.f, GroundMask()); ground = r >= 0.f; }      // still within 3 m of the ground
                const float hs = sqrtf(kv[0] * kv[0] + kv[1] * kv[1]); const uint32_t on = want == 2 && d->rLoop && hs > 1800.f ? d->rLoop : d->wLoop; const uint64_t t = ground && on ? FindTransitionTo(slot0, on) : 0;
                if (t) {
                    g_holdV[0] = kv[0]; g_holdV[1] = kv[1]; g_holdT = now + 220; memcpy(g_vel, g_holdV, 8); if (g_carry) { g_carry->v[0] = kv[0] / 60.f; g_carry->v[1] = 0.f; g_carry->v[2] = kv[1] / 60.f; g_carry->v[3] = 0.f; g_carry->on = 1; g_carry->hold = 1; }
                    AskT(slot0, t); g_pace = 1.f; Log("walk control: small drop (clip %d), he keeps on at %.0f m/s", clip, hs / 100.f); return;
                }
            }
        }
        if (col && want && !walking) g_askStart = 3.0f;      // his clip spends three seconds shifting weight before the leg swings: begin where it does
        const int raw = want; if (want == 2 && !d->rStart) want = 1; (void)raw;
        if (d->wLoop2 && walking) { StepGate(node, d, want == 0 && !g_run.on); if (want == 0 && !(id == d->wStart && ct < 4.6f)) return; }      // the step he is in is finished, then he stops; before the first foot has left the ground he may stop at once
        if (want == 0) { if (walking) Go(slot0, node, d->wLoop2 ? d->idle : d->wStop ? d->wStop : d->idle); else if (running) Go(slot0, node, d->rStop); return; }
        static float lastCt = 0.f, stuck = 0.f; stuck = ct == lastCt ? stuck + dt : 0.f; lastCt = ct;
        if (want && walking && !d->wLoop && stuck > 0.08f) { stuck = 0.f; Go(slot0, node, d->wStart); return; }
        if (want == 1) { if (walking) return; if (running) Go(slot0, node, d->wLoop ? d->wLoop : d->wStart); else if (standing || g_locoBreak) { if (g_carryOn && d->wLoop && along > 900.f) Go(slot0, node, d->wLoop); else Go(slot0, node, d->wStart); g_locoBreak = false; } return; }
        if (running) return; if (walking || standing || g_locoBreak) { if (g_carryOn && d->rLoop && along > 1800.f) Go(slot0, node, d->rLoop); else Go(slot0, node, d->rStart); g_locoBreak = false; }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}

// ---------------------------------------------------------------- jumping (NOTES 45)
// Space: the form leaves the ground on an arc of its own (the mod moves the motion records), in its own fall state, and comes down in its own landing state. The Colossal Titan has no such states and cannot jump.
struct JumpDef { int type; float height, air; uint32_t fall, fall2, land; };      // cm, seconds in the air on level ground, state ids
static const JumpDef kJump[] = {
    { 741, 1600.f, 1.40f, 1940133292u,  972238505u, 2198011993u }, { 710, 1100.f, 1.30f, 1839916850u, 2634751207u, 1644604739u }, { 720, 1800.f, 1.40f, 421130u, 766552149u, 421140u },
    { 730, 1400.f, 1.40f, 430810u, 430811u, 430820u }, { 750, 1500.f, 1.20f, 450810u, 450811u, 450820u }, { 760, 1300.f, 1.20f, 460810u, 460811u, 460820u },
    { 780, 1600.f, 1.40f, 1442885376u, 140641024u, 659114752u }, { 790, 2300.f, 1.40f, 480810u, 480811u, 480820u },
};
struct JumpRun { const JumpDef* d; int ph; float vy, g, h[2], t, y0, expY, v0, top; uint32_t from; bool down; };
static JumpRun g_jmp = {}; static volatile LONG g_scrJump = 0, g_jumpMode = 1, g_jumpLog = 0;       // g_jumpMode 1: positions are shifted; 0: only the vertical velocity is set (script "jumpmode")
static void JumpVel(uint8_t* ctl, float vy) {
    uint8_t* rec = *(uint8_t**)(ctl + 0x2f8); if (rec && *(uintptr_t*)rec == g_base + kRvaMotionVt) { float* v = (float*)(rec + 0x170); v[1] = vy; }
    uint8_t* rb = *(uint8_t**)(ctl + 0x390); if (rb && *(uintptr_t*)rb == g_base + kRvaMotionVt) { float* v = (float*)(rb + 0x30); v[1] = vy; }
}
// The ground ends in front of the feet (more than 4 m down, and not just a crack): the game would set him down there at once, 22 m in 0.2 s.
static bool LedgeAhead(const float* pos, float dt) {
    const float v = sqrtf(g_vel[0] * g_vel[0] + g_vel[1] * g_vel[1]); if (v < 300.f || v > 9000.f || !(dt > 0.001f)) return false;
    const float ux = g_vel[0] / v, uz = g_vel[1] / v, near_ = (std::max)(40.f, v * dt * 1.6f);
    for (int i = 0; i < 2; i++) { const float e = near_ + i * 400.f, o[3] = { pos[0] + ux * e, pos[1] + 300.f, pos[2] + uz * e }, dn[3] = { 0.f, -1.f, 0.f }; if (RayDist(o, dn, 700.f, GroundMask()) >= 0.f) return false; }
    return true;
}
// Once per frame. Returns true while the form is in the air or touching down (no walking then).
static bool JumpFrame(uint8_t* slot0, uint8_t* me, uint8_t* ctl, const float* dir, int want, float dt, bool free) {
    static bool was = false; static DWORD asked = 0; static float lastP[3] = {}, vdir[2] = {}; 
    const bool key = (GameHasFocus() && (GetAsyncKeyState(VK_SPACE) & 0x8000)) || (PadDown() & PB_A); if ((key && !was) || InterlockedExchange(&g_scrJump, 0)) asked = NowT(); was = key;
    __try {
        uint8_t* rec = *(uint8_t**)(ctl + 0x2f8); if (!rec || *(uintptr_t*)rec != g_base + kRvaMotionVt) return false;
        const float* pos = (const float*)(rec + 0x20);
        if (dt > 0.001f) { const float vx = (pos[0] - lastP[0]) / dt, vz = (pos[2] - lastP[2]) / dt, v = sqrtf(vx * vx + vz * vz); if (v < 12000.f) g_speedNow += (v - g_speedNow) * (std::min)(1.f, dt * 10.f); if (v > 150.f) { vdir[0] = vx / v; vdir[1] = vz / v; } } memcpy(lastP, pos, 12);
        uint8_t* node = *(uint8_t**)slot0; const uint32_t id = node ? *(uint32_t*)node : 0; JumpRun& J = g_jmp;
        if (J.ph == 0) {
            if (!asked) {
                if (!free || !g_loco || !node || g_openW || *(int*)(node + 4) == 5050 || !LedgeAhead(pos, dt)) return false;
                const JumpDef* jd = nullptr; for (const JumpDef& k : kJump) if (k.type == g_loco->type) jd = &k; if (!jd) return false;
                const uint64_t t = FindTransitionTo(slot0, jd->fall); if (!t) return false;
                J = {}; J.d = jd; J.ph = 1; J.vy = J.v0 = 0.f; J.g = 8.f * jd->height / (jd->air * jd->air); J.y0 = J.expY = J.top = pos[1]; J.from = id; J.h[0] = g_vel[0]; J.h[1] = g_vel[1];
                if (g_run.on) AttackEnd(me); InterlockedExchange(&g_jumping, 1); g_camAir = 1; g_camRun = 0; AskT(slot0, t); Log("jump: over the edge at %.0f m/s", sqrtf(g_vel[0] * g_vel[0] + g_vel[1] * g_vel[1]) / 100.f); return true;
            }
            if (GetTickCount() - asked > 450) { asked = 0; return false; }              // pressed at a moment when he could not jump: forget it soon
            if (!free || !g_loco || !node || g_openW) return false;
            const int clip = *(int*)(node + 4); if (clip == 5050) return false;         // already falling
            const JumpDef* jd = nullptr; for (const JumpDef& k : kJump) if (k.type == g_loco->type) jd = &k;
            asked = 0; if (!jd) { Log("jump: this form cannot jump"); return false; }
            const uint64_t t = FindTransitionTo(slot0, jd->fall); if (!t) { Log("jump: no way into state %u", jd->fall); return false; }
            J = {}; J.d = jd; J.ph = 1; J.vy = 4.f * jd->height / jd->air; J.g = 2.f * J.vy / jd->air; J.y0 = J.expY = J.top = pos[1]; J.v0 = J.vy; J.from = id;
            const float sp = want ? (std::min)(5200.f, (std::max)(want == 2 ? 2200.f : 1100.f, g_speedNow * 1.08f)) : 0.f; J.h[0] = dir[0] * sp; J.h[1] = dir[1] * sp;
            if (!want && g_speedNow > 250.f) { J.h[0] = vdir[0] * g_speedNow; J.h[1] = vdir[1] * g_speedNow; }      // the keys were let go just before: he keeps his momentum
            if (g_run.on) AttackEnd(me);
            InterlockedExchange(&g_jumping, 1); g_camAir = 1; g_camRun = 0; AskT(slot0, t); Shake(FormH() * 0.006f);
            Log("jump: up %.0f m/s, forward %.0f m/s (he was moving at %.0f m/s)", J.vy / 100.f, sp / 100.f, g_speedNow / 100.f);
        }
        J.t += dt;
        if (J.ph == 1) {
            const float over = pos[1] - J.expY; const bool falling = J.vy < 0.f; if (pos[1] > J.top) J.top = pos[1];
            if (J.vy > 0.f && over < -150.f) { J.y0 = pos[1] - (J.v0 * J.t - 0.5f * J.g * J.t * J.t); }                  // something above stopped him: go on from there         // where the game's own ground and wall checks left him, against where he was put
            if (g_jumpLog) Log("jump: t %.3f y %.0f (put %.0f) vy %.0f state %u clip %.2f", J.t, pos[1] - J.y0, J.expY - J.y0, J.vy, id, ClipT(slot0));
            if ((falling && J.t > 0.25f && (over > 12.f || J.down)) || J.t > 6.f) {                  // the ground pushed him up: landed
                const float air = J.t, hs = sqrtf(J.h[0] * J.h[0] + J.h[1] * J.h[1]); J.ph = 2; J.t = 0.f; JumpVel(ctl, 0.f);
                const uint32_t on = !g_carryOn || !want || hs < 900.f ? 0u : want == 2 && g_loco->rLoop && hs > 1800.f ? g_loco->rLoop : g_loco->wLoop;
                if (on) {                                                                // the movement keys are held: he comes down running and keeps his speed
                    const uint64_t t = FindTransitionTo(slot0, on);
                    if (t) {
                        g_holdV[0] = J.h[0]; g_holdV[1] = J.h[1]; g_holdT = GetTickCount() + 220; memcpy(g_vel, g_holdV, 8); if (g_carry) { g_carry->v[0] = J.h[0] / 60.f; g_carry->v[1] = 0.f; g_carry->v[2] = J.h[1] / 60.f; g_carry->v[3] = 0.f; g_carry->on = 1; g_carry->hold = 1; }
                        AskT(slot0, t); J.ph = 0; InterlockedExchange(&g_jumping, 0); g_camAir = 0; Shake(FormH() * 0.014f); g_pace = 1.f;
                        Log("jump: landed on the run after %.2f s, %.1f m high, %.0f m/s kept", air, (J.top - J.y0) / 100.f, hs / 100.f); return true;
                    }
                }
                const uint64_t t = FindTransitionTo(slot0, J.d->land); if (t) AskT(slot0, t);
                Shake(FormH() * 0.016f); Log("jump: landed after %.2f s (keys %d, speed %.0f m/s, way into the run %s), %.1f m high, %.1f m from the take-off height", air, want, hs / 100.f, on ? "missing" : "not asked", (J.top - J.y0) / 100.f, (pos[1] - J.y0) / 100.f);
            } else {
                if (id != J.d->fall && id != J.d->fall2 && !(node && *(int*)(node + 4) == 5050) && !g_openW && J.t > 0.1f) { const uint64_t t = FindTransitionTo(slot0, J.d->fall); if (t) AskT(slot0, t); }
                if (want) { const float k = (std::min)(1.f, dt * 2.5f), sp = (std::max)(1200.f, sqrtf(J.h[0] * J.h[0] + J.h[1] * J.h[1])); J.h[0] += (dir[0] * sp - J.h[0]) * k; J.h[1] += (dir[1] * sp - J.h[1]) * k; TurnForm(me, dir[0], dir[1], 120.f * 0.01745329f * dt); }      // a little control in the air
                const float nt = J.t + dt, nv = J.v0 - J.g * nt, aim = J.y0 + J.v0 * nt - 0.5f * J.g * nt * nt; float dy = aim - pos[1]; if (dy < -220.f) dy = -220.f; J.vy = nv;
                if (nv < 0.f && J.t > 0.2f) {                                            // where the ground is after this step: set him on it instead of into it (pushed out of the ground he lost most of his speed)
                    const float o[3] = { pos[0] + J.h[0] * dt, pos[1] + 500.f, pos[2] + J.h[1] * dt }, dn[3] = { 0.f, -1.f, 0.f }, r = RayDist(o, dn, 1500.f, GroundMask());
                    if (r >= 0.f) { const float gy = o[1] - r; if (pos[1] + dy <= gy + 8.f) { dy = (std::max)(-220.f, gy + 4.f - pos[1]); J.down = gy + 4.f - pos[1] >= -220.f; } }
                }
                     // the game pulls him down on its own as well: aim at the arc, not at a step
                if (g_jumpMode) { const float d[3] = { J.h[0] * dt, dy, J.h[1] * dt }; ShiftMotion(ctl, d); JumpVel(ctl, 0.f); J.expY = pos[1]; }
                else { JumpVel(ctl, nv); const float d[3] = { J.h[0] * dt, 0.f, J.h[1] * dt }; ShiftMotion(ctl, d); J.expY = pos[1] + dy; }
                g_pace = 1.f;
            }
        }
        if (J.ph == 2) {                                                               // touching down
            g_pace = 1.35f; const int clip = node ? *(int*)(node + 4) : 0; const bool down = clip == 5055 || clip == 5065;
            if (!g_openW && ((down && ClipT(slot0) > 0.28f) || (!down && J.t > 0.35f) || J.t > 1.5f)) { J.ph = 0; InterlockedExchange(&g_jumping, 0); g_camAir = 0; g_locoBreak = want != 0; return false; }
        }
        return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) { g_jmp.ph = 0; InterlockedExchange(&g_jumping, 0); g_camAir = 0; return false; }
}

// ---------------------------------------------------------------- the step of a frame (NOTES 47)
// Nothing here moves the form. In the start, stop and attack clips the game moves it by the clip's own root motion; the walk and run LOOPS only sway on the spot (movement kind 0x26) and the game adds its own
// speed for them, which follows the playback rate (Eren 16.8 / 27.5 m/s at rate 1). Build 115 took that speed away as "added by the game", so he ran on the spot after two seconds. What stays here: the arc of
// the mod's own jump, a refusal of sudden throws of more than 15 m, and the probe that tells what holds him up.
// Order inside a frame: input hook -> motion machine -> step (both gates above) -> camera -> character update (here) -> the record is copied to the character and drawn.
static volatile LONG g_govOn = 1;                             // script "govern 0|1"
static volatile LONG g_stepN = 0; static float g_stepOwn = 0.f, g_stepMade = 0.f;      // metres since the form was taken over, for the log
static void Govern(uint8_t* me) {
    static float last[3]; static LONGLONG lq = 0; static uint8_t* of = nullptr; static DWORD since = 0, toldAt = 0; static int held = 0;
    __try {
        uint8_t* ctl = *(uint8_t**)(me + 0xb00); uint8_t* rec = ctl ? *(uint8_t**)(ctl + 0x2f8) : nullptr; uint8_t* comp = ctl ? *(uint8_t**)(ctl + 0x2d0) : nullptr; if (!rec || !comp || *(uintptr_t*)rec != g_base + kRvaMotionVt) { of = nullptr; return; }
        LARGE_INTEGER q, f; QueryPerformanceCounter(&q); QueryPerformanceFrequency(&f); const float dt = lq ? (float)((double)(q.QuadPart - lq) / (double)f.QuadPart) : 1.f; lq = q.QuadPart;
        float* pos = (float*)(rec + 0x20);
        if (dt > 0.3f) g_vel[0] = g_vel[1] = 0.f;
        if (of != me) { of = me; since = GetTickCount(); g_govReset = 1; g_stepN = 0; g_stepOwn = g_stepMade = 0.f; }
        if (InterlockedExchange(&g_govReset, 0) || !g_govOn || dt > 0.3f || GetTickCount() - since < 900) { memcpy(last, pos, 12); held = 0; return; }
        if (dt < 0.0005f) return;
        const float dx = pos[0] - last[0], dy = pos[1] - last[1], dz = pos[2] - last[2], raw = sqrtf(dx * dx + dz * dz);
        if (g_jmp.ph == 1 && fabsf(dy) < 600.f) {                                       // in the air no foot stands on anything: the jump's own arc, not faster than it is meant to be
            const float top = (std::max)(sqrtf(g_jmp.h[0] * g_jmp.h[0] + g_jmp.h[1] * g_jmp.h[1]), 200.f) * dt; if (raw > top) { const float k = top / raw, c[3] = { dx * k - dx, 0.f, dz * k - dz }; ShiftMotion(ctl, c); }
            g_vel[0] = g_jmp.h[0]; g_vel[1] = g_jmp.h[1]; memcpy(last, pos, 12); return;
        }
        uint8_t* df = *(uint8_t**)(rec + 0x318); const bool hasClip = df && *(uint64_t*)(df + 0x18); const float ox = hasClip ? *(float*)(rec + 0x2d0) : 0.f, oz = hasClip ? *(float*)(rec + 0x2d8) : 0.f, own = sqrtf(ox * ox + oz * oz); uint8_t* nd = *(uint8_t**)(comp + 0x20); const uint32_t id = nd ? CanonId(g_loco, nd) : 0;
        if (hasClip && comp) NatLearn(id, *(float*)(comp + 0xa0), own);
        float nx = dx, ny = 0.f, nz = dz;
        if ((raw > 1500.f && raw > own * 1.5f + 300.f) || fabsf(dy) > 1500.f) {         // thrown somewhere else by the game's own area rules: stay here
            nx = nz = 0.f; ny = -dy; held++;
            if (GetTickCount() - toldAt > 2000) { toldAt = GetTickCount(); Log("step: refused a jump of %.0f m (height %.0f m) in state %u", raw / 100.f, dy / 100.f, id); }
            if (held > 90) { held = 0; memcpy(last, pos, 12); Log("step: the game insists on the new place, giving in"); return; }
        } else {                                                                        // everything else is the game's own movement and stays as it is: the clip's root motion in the start, stop and attack clips, the game's
            held = 0; InterlockedIncrement(&g_stepN); g_stepOwn += own / 100.f; g_stepMade += raw / 100.f;      // own speed in the walk and run loops (those clips only sway on the spot, movement kind 0x26, and the speed follows the playback rate)
        }
        if (g_run.on && g_glideT < 0.6f) {                                              // a blow out of a run: while the poses blend, the body keeps the part of its speed the blow's own motion does not supply yet
            g_glideT += dt; const float gs = sqrtf(g_glide[0] * g_glide[0] + g_glide[1] * g_glide[1]);
            if (gs > 300.f) { const float ux = g_glide[0] / gs, uz = g_glide[1] / gs, e = gs * expf(-g_glideT / 0.15f) * dt - (nx * ux + nz * uz); if (e > 0.f) { nx += ux * e; nz += uz * e; } }
        }
        if (g_run.on && !g_run.hit && g_run.kind < 4) if (uint8_t* tg = g_aimTgt) {     // the clips lunge up to 27 m: he stops in front of the Titan he is aiming at instead of running past him
            __try {
                const HitInfo* hi = nd ? HitOf(BaseOf((int)*(uint16_t*)(me + 0x44)), *(int*)(nd + 4), *(uint32_t*)nd) : nullptr; const FormAtk* ff = AtkOf((int)*(uint16_t*)(me + 0x44)); const float reach = hi ? hi->reach : ff ? ff->reach : 1500.f, tx = *(float*)(tg + 0x60) - last[0], tz = *(float*)(tg + 0x68) - last[2], d = sqrtf(tx * tx + tz * tz);
                uint8_t* tc = *(uint8_t**)(tg + 0xb00); if (tc && *(uintptr_t*)tc == g_base + kRvaControllerVt && d > 1.f && d < 12000.f && !(hi && hi->mode)) { const float go = (nx * tx + nz * tz) / d, room = (std::max)(0.f, d - reach * 0.42f); if (go > room) { const float cut = go - room; nx -= tx / d * cut; nz -= tz / d * cut; } }
            } __except (EXCEPTION_EXECUTE_HANDLER) { g_aimTgt = nullptr; }
        }
        if (GetTickCount() < g_holdT) { g_vel[0] = g_holdV[0]; g_vel[1] = g_holdV[1]; }
        else { const float k = (std::min)(1.f, dt * 30.f); g_vel[0] += (nx / dt - g_vel[0]) * k; g_vel[1] += (nz / dt - g_vel[1]) * k; }
        {   static float stood = 0.f; static DWORD toldP = 0; float fc[2] = { 0.f, 1.f }; Facing(me, fc); const bool pushing = g_driveMoving != 0 && !g_run.on && raw < 200.f * dt; stood = pushing ? stood + dt : 0.f;
            if (stood > 1.2f && GetTickCount() - toldP > 4000) { toldP = GetTickCount(); ProbeAhead(pos, fc, "he is held up"); }
        }
        const float c[3] = { nx - dx, ny, nz - dz }; if (fabsf(c[0]) + fabsf(c[1]) + fabsf(c[2]) > 0.01f) ShiftMotion(ctl, c);
        memcpy(last, pos, 12);
    } __except (EXCEPTION_EXECUTE_HANDLER) { of = nullptr; }
}

static volatile LONG g_holdOff = 0; static volatile float g_holdVal = 1.f;   // script "hold <hex offset in the motion component> <float>": test hook, written every frame for the driven form (0 = off)
static void InputHook(uint8_t* cmd, uint8_t* ctx) {
    if (g_watch) WatchLog(cmd, ctx);
    if (g_passive) {                                  // after the AI think of this frame, before the motion machine: no Eren keeps a target
        __try {
            uint8_t* c = *(uint8_t**)(ctx + 0x10);
            uint8_t* e = c ? ErenOfCtl(c) : nullptr;
            if (e && *(uint8_t**)(e + 0xb00) == c && !(e == g_atkEren && g_runOn)) { const uint16_t t = *(uint16_t*)(e + 0x44); if (IsShifterChar(e, t)) ClearTarget(e); }
        } __except (EXCEPTION_EXECUTE_HANDLER) {}
    }
    if (!g_drive) return;
    __try {
        uint8_t* ctl = *(uint8_t**)(ctx + 0x10);
        uint8_t* inp = *(uint8_t**)(ctx + 0x38);
        if (!ctl || !inp || *(uintptr_t*)inp != g_base + kRvaMotionVt) return;
        uint8_t* dch = g_driveChar; uint8_t* pch = g_playerChar;
        uint8_t* dctl = dch ? *(uint8_t**)(dch + 0xb00) : nullptr;      // the game may replace a character's controller; follow the character, not a cached pointer
        uint8_t* pctlNow = pch ? *(uint8_t**)(pch + 0xb00) : nullptr;
        if (ctl == dctl && CtlType(ctl) == g_driveType) {
            if (g_forceT) {                                               // test hook: ask the motion machine to start this transition (conditions are skipped)
                uint8_t* slot0 = cmd - 0x1520 + 0x20;
                const uint64_t t = g_forceT; g_forceT = 0;
                AskT(slot0, t);
                uint32_t cur = 0; if (*(uint8_t**)slot0) cur = **(uint32_t**)slot0;
                Log("force: transition %llx requested (state was %u)", (unsigned long long)t, cur);
            }
            HomeFollow(g_driveChar);
            g_drivenAt = GetTickCount(); if (g_traceCap) TraceAt('I', g_driveChar);
            AskDone(cmd - 0x1520 + 0x20, false);
            if (g_holdOff) *(float*)(cmd - 0x1520 + g_holdOff) = g_holdVal;
            static LONGLONG frameQ = 0; LARGE_INTEGER fqN, fqF; QueryPerformanceCounter(&fqN); QueryPerformanceFrequency(&fqF);
            float fdt = frameQ ? (float)((double)(fqN.QuadPart - frameQ) / (double)fqF.QuadPart) : 0.f; frameQ = fqN.QuadPart; if (!(fdt >= 0.f && fdt < 0.1f)) fdt = fdt > 0.f && fdt < 1.f ? 0.1f : 0.f;
            float mF = 0.f, mR = 0.f; bool mRun = false; const bool mKeys = MoveIn(&mF, &mR, &mRun), moveHeld = g_scrOn ? g_scrMove != 0 : mKeys;
            {
                float ax = 0.f, az = 0.f;
                if (g_scrOn) { if (g_scrMove) { const float a = g_scrDeg * 3.14159265f / 180.f; ax = cosf(a); az = sinf(a); } }
                else if (moveHeld && g_camOk) {
                    const float kf = mF, kr = mR;
                    ax = g_camFwd[0] * kf + g_camRight[0] * kr; az = g_camFwd[1] * kf + g_camRight[1] * kr;
                }
                const float l = sqrtf(ax * ax + az * az); g_stick[0] = l > 1e-3f ? ax / l : 0.f; g_stick[1] = l > 1e-3f ? az / l : 0.f;
            }
            WpnTick(ctl, BaseOf(g_driveType)); WpnSync(ctl, BaseOf(g_driveType), g_run.on); PoiseTick(BaseOf(g_driveType));
            const bool fighting = AttackFrame(cmd - 0x1520 + 0x20, g_driveChar, fdt, moveHeld);
            if (g_driveClear) ClearTarget(g_driveChar);   // the AI thinks before this point; forget whatever it just picked
            {
                static uint64_t l0 = ~0ull, l1 = 0, l2 = 0, l3 = 0; static LONG lm = -1;
                const uint64_t b0 = *(uint64_t*)cmd, b1 = *(uint64_t*)(cmd + 8), b2 = *(uint64_t*)(cmd + 0x10), inst = *(uint64_t*)(cmd - 0x1520 + 0x20);
                if (b0 != l0 || b1 != l1 || b2 != l2 || inst != l3 || g_driveMoving != lm) {
                    l0 = b0; l1 = b1; l2 = b2; l3 = inst; lm = g_driveMoving;
                    uint32_t id = 0;
                    if (inst) { __try { id = *(uint32_t*)inst; } __except (EXCEPTION_EXECUTE_HANDLER) { id = 0xdead; } }
                    const LONG i = (InterlockedIncrement(&g_ringHead) - 1) & 511;
                    g_ring[i] = { GetTickCount(), b0, b1, b2, inst, g_driveMoving, id, *(uint64_t*)(g_driveChar + 0xb10) };
                }
            }
            float F = 0.f, R = 0.f; bool run = false;
            float dir[2] = { 0.f, 0.f };
            bool moving = false;
            if (fighting) {}                              // the blow's own motion moves him, its heading was chosen at the button press
            else if (g_scrOn) {                           // a test script supplies the input (works while the game window is in the background)
                if (g_scrMove) {
                    const float a = g_scrDeg * 3.14159265f / 180.f;
                    dir[0] = cosf(a); dir[1] = sinf(a); moving = true; run = g_scrRun != 0;
                }
            } else {
                F = mF; R = mR; run = mRun;
                if ((F != 0.f || R != 0.f) && g_camOk) {
                    float dx = g_camFwd[0] * F + g_camRight[0] * R, dz = g_camFwd[1] * F + g_camRight[1] * R;
                    const float l = sqrtf(dx * dx + dz * dz);
                    if (l > 1e-3f) { dir[0] = dx / l; dir[1] = dz / l; moving = true; }
                }
            }
            const int wantMove = moving ? (run ? 2 : 1) : 0; 
            const bool inAir = JumpFrame(cmd - 0x1520 + 0x20, g_driveChar, ctl, dir, wantMove, fdt, !fighting);
            if (!fighting && !inAir) LocoFrame(cmd - 0x1520 + 0x20, wantMove, g_driveChar, dir, fdt); else g_camRun = 0;
            if (inAir) moving = false;
            PaceWrite(cmd - 0x1520 + 0x20, fdt); HullTick((const float*)(*(uint8_t**)(ctl + 0x2f8) + 0x20), 1200.f);
            if (fighting) { dir[0] = g_head[0]; dir[1] = g_head[1]; }
            else if (!moving) Facing(g_driveChar, dir);     // never an empty direction: the game reads (0, 0) as "turn to world north", and every blow and stop snapped him round
            WriteMove(inp, dir, !moving ? 0.f : run ? 1.0f : 0.5f, moving);      // no stick at all while idle: the forms' own banks start a step on any deflection
            {                                                                           // running: the walk animation's own speed is boosted by shifting the records a little further each frame
                static LONGLONG lastQ = 0; LARGE_INTEGER q, fq; QueryPerformanceCounter(&q); QueryPerformanceFrequency(&fq);
                const double dt = lastQ ? (double)(q.QuadPart - lastQ) / (double)fq.QuadPart : 0.0; lastQ = q.QuadPart;
                if (moving && run && !g_loco && g_boostCmS > 0 && dt > 0.0 && dt < 0.1 && !g_atkActive) {
                    uint8_t* rec = *(uint8_t**)(ctl + 0x2f8);
                    if (rec && *(uintptr_t*)rec == g_base + kRvaMotionVt) {
                        const float e = (float)(g_boostCmS * dt), dd[3] = { dir[0] * e, 0.f, dir[1] * e };
                        for (int off = 0x20; off <= 0xd0; off += 0x10) { float* v = (float*)(rec + off); for (int i = 0; i < 3; i++) v[i] += dd[i]; }
                        float* m = (float*)(rec + 0x250); for (int i = 0; i < 3; i++) m[i] += dd[i];
                        ShiftRecordB(ctl, dd);
                    }
                }
            }
            // The AI's own requests reach the motion machine as derived command bits 12..15 (from the AI flags object, ctx+0x60: bits 10 / 12 / 19 / 20);
            // with them set the machine drops from walk back to the stand state (NOTES section 39). The driver owns the movement, so they are cleared.
            if (g_driveMask) *(uint64_t*)cmd &= ~g_driveMask;
            if (moving && g_driveSet) *(uint64_t*)cmd |= g_driveSet;   // bits the walk transition wants (b0 bit 11 = the AI's move request, section 39)
            if (g_driveMode) *(g_driveChar + 0x204) = moving ? (uint8_t)g_driveMode : (uint8_t)(g_driveMode - 1);   // the AI's move mode byte (3 = moving, 2 = standing)
            g_driveMoving = moving ? (run ? 2 : 1) : 0;
            InterlockedIncrement(&g_driveFrames);
        } else if (ctl == pctlNow && CtlType(ctl) == g_playerType) {
            const float zero[2] = { 0.f, 0.f };
            WriteMove(inp, zero, 0.f, false);
            if (g_freezeCmd) { *(uint64_t*)cmd = 0; *(uint64_t*)(cmd + 8) = 0; *(uint64_t*)(cmd + 0x10) = 0; }   // no held button: lets go of ODM wires / gas
            if (g_drivePin) PinScout(ctl);
            HideScout(ctl, g_playerChar);
            InterlockedIncrement(&g_freezeFrames); if (g_scoutSleep) InterlockedIncrement(&g_awakeN);
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) { InterlockedIncrement(&g_inputFaults); }
}

static bool g_inputHooked = false;
static LONG64 g_inputOrigQ = 0;

static bool InputSiteOriginal() {
    static const uint8_t expect[7] = { 0x48, 0x8b, 0xc4, 0x48, 0x89, 0x58, 0x18 };   // mov rax,rsp ; mov [rax+18h],rbx
    return memcmp((const void*)(g_base + kRvaInputRead), expect, 7) == 0;
}

static bool InstallInputHook() {
    const uintptr_t site = g_base + kRvaInputRead;
    if (!InputSiteOriginal() || (site & 7) != 0) { Log("input hook NOT installed: unexpected code at exe+0x%llx", (unsigned long long)kRvaInputRead); return false; }
    uint8_t* stub = AllocNearPage();
    if (!stub) { Log("input hook NOT installed: no memory near the game"); return false; }
    uint8_t* p = stub;
    const uint8_t pre[] = { 0x51, 0x52, 0x48, 0x83, 0xEC, 0x28, 0x48, 0xB8 };     // push rcx; push rdx; sub rsp,28h; mov rax,imm64
    memcpy(p, pre, sizeof(pre)); p += sizeof(pre);
    const void* fn = (const void*)&InputHook; memcpy(p, &fn, 8); p += 8;
    const uint8_t post[] = { 0xFF, 0xD0, 0x48, 0x83, 0xC4, 0x28, 0x5A, 0x59 };    // call rax; add rsp,28h; pop rdx; pop rcx
    memcpy(p, post, sizeof(post)); p += sizeof(post);
    memcpy(p, (const void*)site, 7); p += 7;                                       // the two displaced instructions
    const uint8_t jmpAbs[6] = { 0xFF, 0x25, 0, 0, 0, 0 };
    memcpy(p, jmpAbs, 6); p += 6;
    const uintptr_t back = site + 7; memcpy(p, &back, 8); p += 8;
    FlushInstructionCache(GetCurrentProcess(), stub, (SIZE_T)(p - stub));

    const int64_t rel = (int64_t)((uintptr_t)stub - (site + 5));
    if (rel > INT32_MAX || rel < INT32_MIN) { Log("input hook NOT installed: stub out of range"); return false; }
    DWORD old = 0;
    if (!VirtualProtect((void*)site, 8, PAGE_EXECUTE_READWRITE, &old)) { Log("input hook NOT installed: VirtualProtect failed"); return false; }
    g_inputOrigQ = *(volatile LONG64*)site;
    LONG64 value = g_inputOrigQ;
    uint8_t* vb = (uint8_t*)&value;
    vb[0] = 0xE9; const int32_t rel32 = (int32_t)rel; memcpy(vb + 1, &rel32, 4);
    InterlockedExchange64((volatile LONG64*)site, value);
    VirtualProtect((void*)site, 8, old, &old);
    FlushInstructionCache(GetCurrentProcess(), (void*)site, 8);
    g_inputHooked = true;
    Log("input hook installed at exe+0x%llx (stub at 0x%llx)", (unsigned long long)kRvaInputRead, (unsigned long long)stub);
    return true;
}

static void RemoveInputHook() {
    InterlockedExchange(&g_drive, 0);
    if (g_inputHooked) {
        const uintptr_t site = g_base + kRvaInputRead;
        DWORD old = 0;
        if (VirtualProtect((void*)site, 8, PAGE_EXECUTE_READWRITE, &old)) {
            InterlockedExchange64((volatile LONG64*)site, g_inputOrigQ);
            VirtualProtect((void*)site, 8, old, &old);
            FlushInstructionCache(GetCurrentProcess(), (void*)site, 8);
        }
    }
    g_inputHooked = false;
    Log("input hook removed");
}

// Is this character standing in a state of that motion bank right now? (the node the character's motion machine is in lies inside the bank's node array)
static bool InBank(uint8_t* ch, uint8_t* nodes, size_t n) {
    __try {
        uint8_t* ctl = *(uint8_t**)(ch + 0xb00); uint8_t* comp = ctl ? *(uint8_t**)(ctl + 0x2d0) : nullptr; uint8_t* nd = comp ? *(uint8_t**)(comp + 0x20) : nullptr;
        return nd && nd >= nodes && nd < nodes + n * 0x140;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}
// Diagnostic only (changes nothing). LocoStart closes the AI's step / turn / attack transitions in the motion bank of the form's group while the form is driven. A bank belongs to the
// GROUP, not to one character: every other character that uses the same bank (the mission's own Eren, for one) has those transitions closed too, and so stands still until the form changes back.
// This writes down which other characters are in that bank at the start of a drive, so a report can tell whether that is what happens.
static void LogBankSharing(const std::vector<Char>& v, uint8_t* form) {
    const int group = g_winGroup; if (group < 0) return;                  // set by LocoStart only when it really closed transitions in a bank
    size_t n = 0; uint8_t* nodes = BankNodes(group, &n); if (!nodes || !n) return;
    int others = 0;
    for (const Char& c : v) {
        if (c.b == form || c.ctlVt != kRvaControllerVt || !InBank(c.b, nodes, n)) continue;
        others++; Log("walk control: %p (type %u, team %u) stands in the same motion bank (group %d): its AI transitions are closed while you drive", c.b, (unsigned)CharType(c.b), (unsigned)c.team, group);
    }
    if (!others) Log("walk control: no other character stands in motion group %d right now", group);
}

// Drive mode on: the newest type-741 Eren becomes the controlled character and the camera follows him.
static void DriveOn(uint8_t* only = nullptr) {
    if (!g_inputHooked) { Log("drive: the input hook is not installed"); return; }
    std::vector<Char> v = Collect();
    const Char* p = FindPlayer(v);
    if (!p) { Log("drive: no player found (%zu characters updating)", v.size()); return; }
    const Char* eren = nullptr;
    for (const Char& c : v) {
        if (!IsShifterKind(c.b, CharType(c.b)) || IsCorpse(c.b) || c.hp == 0 || c.ctlVt != kRvaControllerVt) continue;
        if (only && c.b != only) continue;
        if (!eren || c.b > eren->b) eren = &c;
    }
    if (!eren) { Log("drive: no Eren (type 741) with a controller among %zu characters", v.size()); return; }
    uint8_t* ectl = *(uint8_t**)(eren->b + 0xb00);
    uint8_t* pctl = *(uint8_t**)(p->b + 0xb00);
    if (!ectl || !pctl) { Log("drive: a controller is missing"); return; }
    g_driveTeam = -1; g_drivePin = 1;                 // defaults: team left alone; the Scout is pinned to the Eren so the game's 90 m leash / draw range follows him (section 39); drive.txt can change both
    FILE* f = nullptr;
    if (fopen_s(&f, kDrivePath, "r") == 0 && f) {
        int t = -1, pin = 0;
        const int n = fscanf_s(f, "%d %d", &t, &pin);
        if (n >= 1 && t >= -1 && t <= 255) g_driveTeam = t;
        if (n >= 2) g_drivePin = pin ? 1 : 0;
        fclose(f);
    }
    g_driveCtl = ectl; g_driveType = CtlType(ectl);
    g_playerCtl = pctl; g_playerType = CtlType(pctl);
    g_driveChar = eren->b; g_playerChar = p->b; g_atkEren = eren->b; g_atkTarget = nullptr; g_atkHeld = 0; g_atkActive = 0; g_atkSavedTeam = -1; g_run = {}; g_runOn = 0; g_want = 0;
    g_driveFrames = g_freezeFrames = g_inputFaults = g_pinFrames = 0;
    g_ringHead = 0;
    g_savedTeam = -1; g_wpn = 0; g_roarAsk = 0; g_poiseT = (LONG)GetTickCount(); g_aimTgt = nullptr; if (g_driveTeam < 0) g_driveTeam = 0;      // he belongs to the Scouts' side: the Titans fight him, his squad does not
    if (g_driveTeam >= 0) g_savedTeam = SetTeam(eren->b, g_driveTeam);
    g_follow = eren->b;
    LocoStart((int)CharType(eren->b));
    LogBankSharing(v, eren->b);
    InterlockedExchange(&g_drive, 1);
    Log("drive: ON. Eren %p (ctl %p type %u, team %d -> %d), Scout %p (ctl %p type %u) frozen%s, camera on Eren. WASD move, Shift run, F9 off",
        eren->b, ectl, (unsigned)g_driveType, g_savedTeam, g_driveTeam, p->b, pctl, (unsigned)g_playerType, g_drivePin ? ", pinned to the Eren" : "");
}

static void DriveOff() {
    InterlockedExchange(&g_drive, 0);
    LocoRestore(); SlowGate(false); Sleep(30); ShowScout(); WakeScout();
    if (g_paceSlot) { __try { *(float*)(g_paceSlot + 0x54) = 1.f; } __except (EXCEPTION_EXECUTE_HANDLER) {} } g_paceSlot = nullptr; g_pace = 1.f; g_jmp.ph = 0; g_jumping = 0; g_camRun = 0; g_camAir = 0; g_want = 0; g_run.on = false; g_runOn = 0;
    g_camH = 0.f;
    g_follow = nullptr;
    g_atkHeld = 0; g_atkTarget = nullptr;
    if (g_atkActive && g_atkSavedTeam >= 0 && g_driveChar) SetTeam(g_driveChar, g_atkSavedTeam);   // never leave the Eren on the Scouts' team
    g_atkActive = 0; g_atkSavedTeam = -1;
    if (g_savedTeam >= 0 && g_driveChar) SetTeam(g_driveChar, g_savedTeam);
    if (g_stepN) Log("step: %ld frames, root motion of the clips %.1f m, moved %.1f m", g_stepN, g_stepOwn, g_stepMade);
    Log("drive: OFF. frames driven %ld, Scout frames frozen %ld, Scout moved %ld times, faults %ld, team restored to %d", g_driveFrames, g_freezeFrames, g_pinFrames, g_inputFaults, g_savedTeam);
    g_savedTeam = -1;
}


// ---------------------------------------------------------------- the transformation (NOTES section 40)
// F10 (or event Local\aot3titan_transform): the Scout becomes the Eren. An Eren (type 741, group 101) is created right next to the Scout, drive mode takes over him
// (camera, WASD, the Scout pinned to him and frozen) and the Titan keeps no target, so he never attacks. Pressing F10 again reverts: drive mode ends,
// the Scout is put on the ground in front of the Eren and the Eren is killed (hp 0; if he is still there after 6 s he is moved far away).
static volatile LONG g_tfBusy = 0, g_autoPreload = 1;
// Is this character a Titan form that THE MOD made (and so may make passive)? It is tied to the life of the form and to nothing older: the game hands out character slots again,
// so a pointer remembered from an earlier transformation (g_spawned, g_atkEren, g_driveChar are never cleared) can end up being the mission's own Eren later on.
//   g_tfEren while a transformation is building him, running or ending (g_tfBusy / g_transformed): set when he has a controller, cleared whenever he is gone (TransformOff / TransformLost / TransformAbort).
//     A failed start leaves g_tfEren behind, so it only counts while one of the two flags is up.
//   g_spawned while a transformation is being built (g_tfBusy): the new character from the moment it is allocated until g_tfEren takes over
//   the driven form while drive mode is on (the development keys can drive any Eren)
//   the body left behind after changing back (corpse.inc)
static bool ModOwns(uint8_t* ch) {
    if (!ch) return false;
    if (ch == g_tfEren && (g_transformed || g_tfBusy)) return true;
    if (g_tfBusy && ch == g_spawned) return true;
    if (g_drive && (ch == g_driveChar || ch == g_atkEren)) return true;
    return IsCorpse(ch);
}
// The Scout may not die while he is parked behind his Titan: from the first second of a transformation (the bite, the light) until he is back on the ground. As a human he is an ordinary soldier.
static bool ScoutShielded() { return g_tfBusy || g_transformed || g_drive; }
static LONG g_hideDefault = 0;                       // cm below the Titan for the parked Scout (0 = on the ground; script command hide <cm>). Held in the AIR he counts as falling and the game blacks the screen out and respawns him far away (NOTES 43b)
static int g_scoutTeamSaved = -1;                    // the Scout's team before the transformation (he joins the Titans' team meanwhile, so nothing attacks him)
static uint8_t* g_plSeen = nullptr;
static DWORD g_plSince = 0, g_plTry = 0;

static bool ErenAlive(uint8_t* e) {
    __try {
        return e && *(uintptr_t*)(e + 0x8d0) == g_base + kRvaComponentVt && *(uint8_t**)(e + 0xb00) && *(uint32_t*)(e + 0xc8) > 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}

// The Eren still exists as a character (the game rebuilds his controller about 20-30 s after the spawn: ctl is 0 for a few seconds, then a new one appears).
static bool ErenPresent(uint8_t* e) {
    __try {
        return e && *(uintptr_t*)(e + 0x8d0) == g_base + kRvaComponentVt && *(uint32_t*)(e + 0xc8) > 0 && IsShifterKind(e, *(uint16_t*)(e + 0x44)) && !(*(uint64_t*)(e + 0x90) >> 63);
    } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}

// Kills a Titan the way damage does: the game rebuilds char+0xC8 every frame from its source (the gauge entry whose flag byte is 0 for gauge characters like the
// Eren, whose ctl+0x1F4 has bit 11; otherwise the record's current-hp float), so writing +0xC8 alone is undone at once (the Eren stayed at 700 hp).
static bool KillChar(uint8_t* ch) {
    __try {
        uint8_t* ctl = *(uint8_t**)(ch + 0xb00);
        if (!ctl) return false;
        if (*(uint32_t*)(ctl + 0x1f4) & 0x800) {
            uint8_t* g = *(uint8_t**)(ctl + 0x360);
            if (g) for (int i = 0; i < 10; i++) if (*(g + 0x1ce8 + i * 0x2c) == 0) { *(float*)(g + 0x1cc0 + i * 0x2c) = 0.f; break; }
        } else {
            uint8_t* rec = *(uint8_t**)(ctl + 0x2f0);
            if (rec) *(float*)(rec + 0x3c) = 0.f;
        }
        *(uint32_t*)(ch + 0xc8) = 0;
        return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}

// Put a character on a world position through the game thread (UpdateHook applies g_target to g_pending). Returns when applied or after 0.5 s.
static void MoveCharTo(uint8_t* ch, float x, float y, float z) {
    g_target[0] = x; g_target[1] = y; g_target[2] = z;
    InterlockedExchangePointer(&g_pending, ch);
    for (int i = 0; i < 50 && g_pending; i++) Sleep(10);
}

static void Cue(int kind, int ix = 0, const char* title = nullptr);   // audible + window-title feedback (defined with the window helpers)
// Choose the shifter the next transformation creates ("eren", "armored", ...; "next" cycles). Not while transformed.
static void Card(const char* title, const char* sub, int ix, int n, DWORD ms);
// the titles are in kShifters
static volatile LONG g_cardWait = 0; static char g_hintBuf[48];
static void ArmScript(int mode) { if (g_armMode) Log("arm: mode %ld had %ld frames, %ld faults", g_armMode, g_armFrames, g_armFaults); if (mode <= 0) { g_armMode = 0; return; } std::vector<Char> v = Collect(); const Char* p = FindPlayer(v); if (p) ArmStart(p->b, mode); Log("arm: mode %d", mode); }
static void FaceCam(bool on) { std::vector<Char> v = Collect(); const Char* p = FindPlayer(v); if (on && p) SceneGo(1, p->b, 741, 1500.f); else SceneEnd(); }
static void FormSave(const char* name) {                     // the form picked is kept in TitanShift.ini (key Form) for the next start of the game
    char ini[MAX_PATH + 40]; strcpy_s(ini, DataPath("TitanShift.ini"));
    if (!WritePrivateProfileStringA("TitanShift", "Form", name, ini)) Log("settings: could not save the form to %s", ini);
}
static void SelectShifter(const char* name) {
    if (g_transformed) { Log("shifter: change back first (F10)"); char t[96]; _snprintf_s(t, sizeof(t), _TRUNCATE, "Press %s, then %s picks another Titan", g_keyTfN, g_keyNxN); Card("CHANGE BACK FIRST", g_padUi ? "Press both sticks in, then pick another Titan" : t, 0, 0, 1800); return; }
    const int n = (int)(sizeof(kShifters) / sizeof(kShifters[0]));
    int ix = -1;
    if (!_stricmp(name, "next") || !_stricmp(name, "prev")) { for (int i = 0; i < n; i++) if (kShifters[i].type == (g_shifterType ? g_shifterType : 741)) ix = (i + (name[0] == 'p' ? n - 1 : 1)) % n; if (ix < 0) ix = 0; }
    else for (int i = 0; i < n; i++) if (!_stricmp(name, kShifters[i].name)) ix = i;
    if (ix < 0) { Log("shifter: unknown name '%s'", name); return; }
    g_shifterType = kShifters[ix].type; FormSave(kShifters[ix].name);
    InterlockedExchange(&g_preloadOk, 0); g_plTry = 0;           // the new form's models and animation sets have to be loaded
    Log("shifter: the next transformation creates the %s (type %d). Its resources load in the background (about 10 s).", kShifters[ix].name, (int)g_shifterType);
    char t[160]; _snprintf_s(t, sizeof(t), _TRUNCATE, "Titan mod: %s becomes the %s (%s = next form)", g_keyTfN, kShifters[ix].name, g_keyNxN); Cue(0, ix, t);
    g_cardWait = 1; Card(kShifters[ix].title, "Getting ready...", ix, n, 6000);
}

static bool HasBody(uint8_t* ch) {                        // controller+0x308 visual, +0x40 instance, +0xe0 body reference
    __try { uint8_t* ctl = *(uint8_t**)(ch + 0xb00); if (!ctl) return false; uint8_t* vis = *(uint8_t**)(ctl + 0x308); if (!vis) return false; uint8_t* inst = *(uint8_t**)(vis + 0x40); return inst && *(uint64_t*)(inst + 0xe0) != 0; } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}
#include "strike.inc"
#include "corpse.inc"
// The Scout brings his hand to his mouth and bites (NOTES 54): a move of the human motion bank, played only while he stands on the ground; then sparks on the hand, then the strike.
static volatile LONG g_biteState = 0, g_biteAt = 620; static volatile float g_biteFrom = -1.f;          // script "bite <state> <ms until the teeth are there> [start s]"
static bool ScoutStands(uint8_t* sc) { __try { const float* p = (const float*)(sc + 0x60); const float q[3] = { p[0], p[1] + 60.f, p[2] }, dn[3] = { 0.f, -1.f, 0.f }; const float k = RayDist(q, dn, 400.f, GroundMask()); return k >= 0.f && k < 130.f; } __except (EXCEPTION_EXECUTE_HANDLER) { return false; } }
static volatile LONG g_thumb = 1;                           // script "thumb 0|1": the thumb bite (pose.inc); works in any state, also in the air
static void BiteAndWait(uint8_t* sc) {
    const bool clip = g_biteState && sc && ScoutStands(sc); if (clip) { g_scChar = sc; g_scBlend = 0.12f; g_scStart = g_biteFrom; InterlockedExchange(&g_scPlay, g_biteState); }
    const bool thumb = !clip && g_thumb && sc; if (thumb) { g_armFix = -1.f; g_armLen[2] = 6.f; ArmStart(sc, 1); }      // the hand stays at the mouth until the Titan stands there
    if (!clip && !thumb && !g_scene) return; Sleep(clip || thumb ? (DWORD)g_biteAt : 330); StrikeHand(sc); Sleep(400);
    if (thumb && !g_armFrames) Log("bite: this body has another skeleton, no thumb bite");
}
static int CooldownLeft() { if (!g_cdUntil) return 0; const LONG d = (LONG)(g_cdUntil - GetTickCount()); return d > 0 ? (int)((d + 999) / 1000) : 0; }
static void TransformOn() {
    if (g_transformed) return;
    if (const int left = CooldownLeft()) { char t[64]; _snprintf_s(t, sizeof(t), _TRUNCATE, "Transform again in %d s", left); Card("STILL RECOVERING", t, 0, 0, 1400); return; }
    if (InterlockedCompareExchange(&g_tfBusy, 1, 0) != 0) return;
    Log("transform: START");
    { std::vector<Char> v0 = Collect(); const Char* p0 = FindPlayer(v0); if (!p0) { Log("transform: no player found, nothing started"); Card("NOT RIGHT NOW", "Titans can only appear while you are out on a mission", 0, 0, 2500); InterlockedExchange(&g_tfBusy, 0); return; } g_anchorTall = 190.f; g_anchorChar = p0 ? p0->b : nullptr; }
    const ShifterDef* me = kShifters; for (const ShifterDef& d : kShifters) if (d.type == (g_shifterType ? g_shifterType : 741)) me = &d;
    if (!g_preloadOk) {                                        // chosen only a moment ago: his model and animations first, then the bite, so that the light never has to wait for them
        Log("transform: the resources of this Titan are not there yet, loading them before anything is shown"); Card(me->title, "Getting ready..", 0, 0, 12000); AsyncPreloadTest();
        if (!g_preloadOk) { Log("transform: preload failed, nothing created"); Card(me->title, "He could not be loaded here, try again", 0, 0, 2500); InterlockedExchange(&g_tfBusy, 0); return; }
        Card(me->title, "", 0, 0, 1); std::vector<Char> v1 = Collect(); const Char* p1 = FindPlayer(v1); if (!p1) { Log("transform: the player is gone"); InterlockedExchange(&g_tfBusy, 0); return; } g_anchorChar = p1->b;
    }
    TfMarkOn(); if (g_plain) { static bool told = false; if (!told) { told = true; Card(me->title, "Plain transformation (safe mode)", 0, 0, 3500); } }
    g_tcUntil = 0; g_tcOn = 1; SlowGate(true);                 // the game's slow motion (objects of blows) is shut from the first second of the transformation, not only once he is driven
    SceneGo(1, g_anchorChar, me->type, me->camH); BiteAndWait(g_anchorChar);
    StrikeLead(g_anchorChar, me->camH, me->type); SceneGo(2, g_anchorChar, me->type, me->camH); Shake(0.012f * me->camH); Sleep(700);
    do {
        std::vector<Char> v = Collect();
        const Char* p = FindPlayer(v);
        for (DWORD t0 = GetTickCount(); !p && GetTickCount() - t0 < 10000; v = Collect(), p = FindPlayer(v)) {      // a long stall of the game (slow loading) is waited out; its cause is written down for reports
            Log("transform: the game stands still (%zu characters updating, its own thread last ran %lu ms ago, the mod's step on it: %ld effect %ld), waiting", v.size(), GetTickCount() - g_beatAt, (long)g_noteStep, (long)g_noteArg); Sleep(700); }
        if (!p) { Log("transform: no player found (%zu characters updating)", v.size()); break; }
        if (!g_preloadOk) { Log("transform: the Eren's resources are not preloaded yet, loading them now"); AsyncPreloadTest(); }
        if (!g_preloadOk) { Log("transform: preload failed, nothing created"); break; }
        g_spawned = nullptr;
        g_gapOverrideM = 1.f; g_spawnSameFacing = true;
        SpawnTest(true);
        g_gapOverrideM = -1.f; g_spawnSameFacing = false;
        uint8_t* e = g_spawned;
        if (!e) { Log("transform: the spawn produced no character"); break; }
        bool body = false; for (int i = 0; i < 120 && !(body = HasBody(e)); i++) Sleep(25);
        if (!body) {
            Log("transform: the new Titan has no body (his 3D model was not there yet); taking him back and trying once more"); RequestDespawn(e); g_spawned = nullptr; Sleep(400);
            InterlockedExchange(&g_preloadOk, 0); AsyncPreloadTest(); if (!g_preloadOk) { Log("transform: preload failed, nothing created"); break; }
            g_gapOverrideM = 1.f; g_spawnSameFacing = true; SpawnTest(true); g_gapOverrideM = -1.f; g_spawnSameFacing = false; e = g_spawned; if (!e) { Log("transform: the spawn produced no character"); break; }
            for (int i = 0; i < 120 && !(body = HasBody(e)); i++) Sleep(25); Log("transform: second try, body %s", body ? "there" : "still missing");
        }
        for (int i = 0; i < 150; i++) {                  // wait (4.5 s at most) until the game has given him a controller
            if (ErenAlive(e)) { uint8_t* ctl = *(uint8_t**)(e + 0xb00); if (*(uintptr_t*)ctl == g_base + kRvaControllerVt) break; }
            Sleep(30);
        }
        if (!ErenAlive(e)) { Log("transform: the new Eren never became active"); break; }
        g_tfEren = e;
        InterlockedExchange(&g_hideDepth, g_hideDefault);
        g_parkOff[0] = g_parkOff[1] = 0.f; g_trailN = g_trailHead = 0; g_trailPrevY = 1e9f;       // trail parking: no offset, the footsteps start now
        DriveOn(e); for (int i = 0; i < 20 && !g_drive && ErenAlive(e); i++) { Sleep(100); DriveOn(e); }      // the game may need a moment until it moves the new Titan itself
        if (!g_drive) { InterlockedExchange(&g_hideDepth, 0); g_parkOff[0] = g_parkOff[1] = 0.f; Log("transform: drive mode did not start, the new Titan is taken back"); RequestDespawn(e); break; }
        g_camH = 0.f; { const uint16_t ty = *(uint16_t*)(e + 0x44); for (const ShifterDef& d : kShifters) if (d.type == (int)ty) g_camH = d.camH; }
        g_graceUntil = 0; g_graceScout = nullptr;
        if (g_playerChar) { SetTeam(g_playerChar, 1); g_scoutTeamSaved = 0; }   // the Titans no longer see the Scout as an enemy (the Scout is always team 0 in a normal mission, even if a copy of the mod that was swapped out left him on 1)
        Log("transform: the Scout follows the Titan's trail %ld cm behind, on the ground (hide %ld), his team %d -> 1", (long)g_parkBack, (long)-g_hideDepth, g_scoutTeamSaved);
        InterlockedExchange(&g_transformed, 1); g_hpFor = nullptr; g_hpRevertReq = 0; g_bUntil = 0;
        if (g_roarOn) { const uint32_t rs = RoarState(NativeGroup((int)*(uint16_t*)(e + 0x44))); InterlockedExchange(&g_roarAsk, (LONG)rs); Log(rs ? "transform: he roars as soon as he stands (state %u)" : "transform: no roar found for this form", rs); }
        g_anchorTall = 0.80f * (g_camH > 0.f ? g_camH : 2200.f); g_anchorChar = e;
        g_sceneLast[3] = 0.f; SceneGo(3, e, me->type, me->camH);
        if (BaseOf(me->type) == 700 && g_nukeM > 0) StrikeNuke(e, me->camH); else StrikeBody(e, me->camH, me->type); Shake(0.030f * (g_camH > 0.f ? g_camH : 2200.f));
        Log("transform: DONE. You are the %s (%p, type %u). F10 changes back.", g_shifterType && g_shifterType != 741 ? "Titan form" : "Eren", e, (unsigned)*(uint16_t*)(e + 0x44));
        { char t[160]; const char* nm = "Eren"; for (const ShifterDef& d : kShifters) if (d.type == (int)*(uint16_t*)(e + 0x44)) nm = d.name; _snprintf_s(t, sizeof(t), _TRUNCATE, "Titan mod: you are the %s - %s changes back", nm, g_keyTfN); Cue(1, 0, t); }
    } while (false);
    if (!g_transformed) { SceneEnd(); ArmRelease(); SlowGate(false); } else g_armMode = 0;
    g_tcUntil = GetTickCount() + 6000;
    TfMarkDone();
    InterlockedExchange(&g_tfBusy, 0);
}

static bool ReadPos(uint8_t* ch, float* out);
// The Scout is with the Eren when he is within 60 m horizontally and 65 m vertically of the position ep (the pin keeps him 12 m above the Eren's origin).
static bool ScoutWithEren(uint8_t* sc, const float* ep) {
    float sp[3];
    if (!sc || !ReadPos(sc, sp)) return false;
    const float dx = sp[0] - ep[0] - g_parkOff[0], dz = sp[2] - ep[2] - g_parkOff[1];
    return sqrtf(dx * dx + dz * dz) < (g_parkBack != 0 ? 13000.f : 6000.f) && fabsf(sp[1] - (ep[1] - (float)g_hideDepth)) < (g_parkBack != 0 ? 15000.f : 6500.f);
}

// For the first seconds after changing back the Titans still take the Scout for one of their own, so he is not grabbed the moment he steps out among them.
static void GraceTick(bool now) {
    if (!g_graceUntil || (!now && (LONG)(GetTickCount() - g_graceUntil) < 0)) return;
    g_graceUntil = 0;
    __try { if (g_graceScout && *(uintptr_t*)(g_graceScout + 0x8d0) == g_base + kRvaComponentVt && (*(uint64_t*)(g_graceScout + 0x90) & 2)) { SetTeam(g_graceScout, g_graceTeam); Log("transform: the Titans see the Scout again"); } } __except (EXCEPTION_EXECUTE_HANDLER) {}
    g_graceScout = nullptr;
}
static void TransformOff(bool scene = false) {      // scene: a cutscene or a loading screen takes over - no show, the Scout is left where the game has him, no wait before the next time
    if (!g_transformed || InterlockedCompareExchange(&g_tfBusy, 1, 0) != 0) return;
    Log("transform: REVERT");
    g_anchorTall = 0.80f * (g_camH > 0.f ? g_camH : 2200.f); g_anchorChar = g_tfEren;
    uint8_t* e = g_tfEren; const float H = g_camH > 0.f ? g_camH : 2200.f; uint16_t eType = 0; __try { if (e) eType = *(uint16_t*)(e + 0x44); } __except (EXCEPTION_EXECUTE_HANDLER) {}
    const bool stays = !scene && g_corpseOn && EffMgr() && ErenAlive(e);      // the body stays behind, falls and fades (corpse.inc)
    if (!scene) { StrikeOff(e, H, !stays); Sleep(90); }
    float ex = 0, ey = 0, ez = 0, fx = 0, fz = 1;
    __try {
        if (e) { memcpy(&ex, e + 0x60, 4); memcpy(&ey, e + 0x64, 4); memcpy(&ez, e + 0x68, 4); memcpy(&fx, e + 0x70, 4); memcpy(&fz, e + 0x78, 4); }
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
    float l = sqrtf(fx * fx + fz * fz); if (l < 0.1f) { fx = 0; fz = 1; l = 1; } fx /= l; fz /= l;
    uint8_t* sc = g_playerChar;
    const float eposOff[3] = { ex, ey, ez };
    const bool scoutWith = sc && ScoutWithEren(sc, eposOff);        // judged while the hide offset is still set
    InterlockedExchange(&g_hideDepth, 0); g_parkOff[0] = g_parkOff[1] = 0.f;
    DriveOff();
    if (sc && g_scoutTeamSaved >= 0) { g_graceScout = sc; g_graceTeam = g_scoutTeamSaved; g_graceUntil = (GetTickCount() + kGraceMs) | 1; }
    g_scoutTeamSaved = -1;
    if (scoutWith && !scene) {                             // the Scout steps out, on his horse if he rides: in front of a Titan that vanishes, behind one that falls on his face
        const float out = stays ? -(std::min)(1600.f, (std::max)(700.f, 0.36f * H)) : 900.f;
        if (uint8_t* hc = HorseCtl(sc)) { (void)hc; MoveCharTo(*(uint8_t**)(sc + 0xb38), ex + fx * out, ey + 100.f, ez + fz * out); }
        MoveCharTo(sc, ex + fx * out, ey + 100.f, ez + fz * out);
    }
    else if (sc && !scene) Log("transform: the Scout is not with the Eren, he stays where he is");
    if (sc && !scene && g_inMapSet && g_outAt && GetTickCount() - g_outAt < 2000) { MoveCharTo(sc, g_inMap[0], g_inMap[1] + 100.f, g_inMap[2]); Log("map: you changed back outside the map; the Scout is put where the game last accepted him"); }
    g_inMapSet = 0; g_outAt = 0;
    if (e && stays && CorpseStart(e, H, eType, NativeGroup(eType))) {}
    else if (e) {
        RequestDespawn(e);                                 // the Titan is removed by the game's own reaper
        const DWORD t0 = GetTickCount();
        while (GetTickCount() - t0 < 4000 && ErenAlive(e)) Sleep(50);
        if (ErenAlive(e)) { Log("transform: the Eren is still there after 4 s (despawn refused), moving him far away"); MoveCharTo(e, ex + 500000.f, ey, ez); }
        else Log("transform: the Eren was removed by the game (%.2f s)", (GetTickCount() - t0) / 1000.0);
    }
    g_tfEren = nullptr; g_hpFor = nullptr; g_bUntil = 0;
    InterlockedExchange(&g_transformed, 0);
    if (g_cdSec > 0 && !scene) g_cdUntil = (GetTickCount() + (DWORD)g_cdSec * 1000u) | 1u;
    InterlockedExchange(&g_tfBusy, 0);
    Log("transform: back to the Scout");
    if (!scene) { char t[120]; _snprintf_s(t, sizeof(t), _TRUNCATE, "Titan mod: you are the Scout again (%s transforms, %s picks the next form)", g_keyTfN, g_keyNxN); Cue(2, 0, t); }
}


static bool ReadPos(uint8_t* ch, float* out) {
    __try { memcpy(out, ch + 0x60, 12); return true; } __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}
volatile LONG g_scrAttack = 0;

// The transformation ends by itself when the Eren is gone (mission restarted, he was removed, he died): the driver stops, the Scout is on the ground where the Eren was.
static void TransformLost(float lx, float ly, float lz) {
    Log("transform: the Eren is gone (mission over, removed or killed); drive mode off");
    Cue(3, 0, "Titan mod: the Titan form is gone - you are the Scout again");
    uint8_t* sc = g_playerChar;
    const float lp[3] = { lx, ly, lz };
    const bool scoutWith = sc && (lx != 0.f || lz != 0.f) && ScoutWithEren(sc, lp);
    InterlockedExchange(&g_hideDepth, 0); g_parkOff[0] = g_parkOff[1] = 0.f;
    if (g_drive) DriveOff();
    if (sc && g_scoutTeamSaved >= 0) SetTeam(sc, g_scoutTeamSaved);
    g_scoutTeamSaved = -1;
    if (scoutWith) MoveCharTo(sc, lx, ly + 100.f, lz);
    g_tfEren = nullptr; g_hpFor = nullptr; g_bUntil = 0;
    InterlockedExchange(&g_transformed, 0);
    if (g_cdSec > 0) g_cdUntil = (GetTickCount() + (DWORD)g_cdSec * 1000u) | 1u;
}

// The Scout and the Eren drifted apart (the pin cannot hold: ODM wires, geometry, the game's own out-of-bounds return): give up cleanly, the Scout stays where the game put him.
static void TransformAbort(float dist) {
    Log("transform: the Scout is %.0f m away from the Eren and the pin cannot bring him back; transformation cancelled (try again on open ground)", dist / 100.f);
    Cue(3, 0, "Titan mod: transformation cancelled (the Scout drifted away) - try again on open ground");
    uint8_t* sc = g_playerChar; uint8_t* e = g_tfEren;
    InterlockedExchange(&g_hideDepth, 0); g_parkOff[0] = g_parkOff[1] = 0.f;
    if (g_drive) DriveOff();
    if (sc && g_scoutTeamSaved >= 0) SetTeam(sc, g_scoutTeamSaved);
    g_scoutTeamSaved = -1;
    if (e) RequestDespawn(e);
    g_tfEren = nullptr;
    InterlockedExchange(&g_transformed, 0);
}

// Called from the worker loop about every 2 s: get the Eren's resources loaded early, so the transformation is instant.
static void AutoPreloadTick() {
    TraceWrite(); NatLoad(); NatSave();
    if (!g_autoPreload || g_transformed || g_drive || g_tfBusy) return;
    const DWORD now = GetTickCount();
    std::vector<Char> v = Collect();
    const Char* p = FindPlayer(v);
    if (!p) { g_plSeen = nullptr; return; }
    if (p->team == 1 && !g_ssHid && !g_graceUntil) { SetTeam(p->b, 0); Log("the Scout %p was left on the Titans' team (an old copy of the mod was swapped out while transformed): back to team 0", p->b); }
    if (p->b != g_plSeen) { g_plSeen = p->b; g_plSince = now; g_preloadOk = 0; g_plTry = 0; g_nativeBad = 0; CorpseForget(); Log("auto preload: a new Scout %p, loading the Eren in 8 s", p->b); return; }
    if (g_preloadOk || now - g_plSince < 4000 || (g_plTry && now - g_plTry < 8000)) return;
    { static LONG lt = 0; const LONG t = g_poolTicks; const bool run = t != lt; lt = t; if (!run) return; }      // hub or pause: nothing to load into yet
    g_plTry = now;
    AsyncPreloadTest();
}

// ---------------------------------------------------------------- keep the game running in the background (test aid)
// The game stops updating its characters while its window is not in front. It imports no focus query, so it must learn that from window messages.
// With keep-alive on, the deactivation messages are rewritten to "still active", so tests can run with the game window in the background.
// The state lives in window properties, so a newer copy of this DLL shares it with the older copy that installed the procedure (DLLs are never unloaded).

static HWND g_gameWnd = nullptr;
static BOOL CALLBACK EnumWnd(HWND h, LPARAM) {
    DWORD pid = 0; GetWindowThreadProcessId(h, &pid);
    if (pid != GetCurrentProcessId() || !IsWindowVisible(h) || GetWindow(h, GW_OWNER)) return TRUE;
    RECT r; GetWindowRect(h, &r);
    if ((r.right - r.left) < 400 || (r.bottom - r.top) < 300) return TRUE;
    g_gameWnd = h;
    return FALSE;
}
static volatile LONG g_cues = 0;                           // beeps on (script command "cues off" silences the tests); the window title is always updated
static void Cue(int kind, int ix, const char* title) {
    if (!g_gameWnd || !IsWindow(g_gameWnd)) { g_gameWnd = nullptr; EnumWindows(EnumWnd, 0); }
    static char base[200] = "";
    if (g_gameWnd) {
        if (!base[0]) { GetWindowTextA(g_gameWnd, base, sizeof(base)); if (!base[0]) strcpy_s(base, "Attack on Titan 3"); }
        char t[420], rd[80]; _snprintf_s(t, sizeof(t), _TRUNCATE, "%s  |  %s", base, title ? title : (_snprintf_s(rd, sizeof(rd), _TRUNCATE, "Titan mod ready (%s transform, %s next form)", g_keyTfN, g_keyNxN), rd));
        SetWindowTextA(g_gameWnd, t);
    }
    if (!g_cues) return;
    switch (kind) {
    case 0: Beep(500 + 70 * ix, 110); break;                                   // a form was chosen: one beep, higher for later entries
    case 1: Beep(420, 70); Beep(640, 70); Beep(960, 130); break;               // transformed: rising
    case 2: Beep(960, 70); Beep(640, 70); Beep(420, 130); break;               // changed back: falling
    default: Beep(220, 350); break;                                            // the transformation ended by itself (cancelled / lost)
    }
}
// ---------------------------------------------------------------- name card and key list (small click-through windows over the game window)
static volatile LONG g_fxDump = 0;         // script "fxdump": writes them as BMP files into the mod folder
#include "fx.inc"
static bool FxDib(FxCtx& c, int w, int h) {
    if (c.px && c.w == w && c.h == h) return true;
    if (c.dc) { SelectObject(c.dc, c.old); DeleteObject(c.bmp); DeleteDC(c.dc); c.dc = nullptr; c.px = nullptr; }
    BITMAPINFO bi; memset(&bi, 0, sizeof(bi));
    bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER); bi.bmiHeader.biWidth = w; bi.bmiHeader.biHeight = -h; bi.bmiHeader.biPlanes = 1; bi.bmiHeader.biBitCount = 32; bi.bmiHeader.biCompression = BI_RGB;
    void* bits = nullptr;
    c.bmp = CreateDIBSection(nullptr, &bi, DIB_RGB_COLORS, &bits, nullptr, 0);
    if (!c.bmp || !bits) return false;
    c.dc = CreateCompatibleDC(nullptr); c.old = (HBITMAP)SelectObject(c.dc, c.bmp);
    c.px = (uint32_t*)bits; c.w = w; c.h = h; return true;
}
static void FxWriteBmp(const FxCtx& c, int n) {
    char nm[32]; _snprintf_s(nm, sizeof(nm), _TRUNCATE, "fx_%02d.bmp", n); const char* path = DataPath(nm);
    FILE* f = nullptr; if (fopen_s(&f, path, "wb") != 0 || !f) return;
    BITMAPFILEHEADER fh; memset(&fh, 0, sizeof(fh)); fh.bfType = 0x4D42; fh.bfOffBits = sizeof(fh) + sizeof(BITMAPINFOHEADER); fh.bfSize = fh.bfOffBits + (DWORD)((size_t)c.w * c.h * 4);
    BITMAPINFOHEADER ih; memset(&ih, 0, sizeof(ih)); ih.biSize = sizeof(ih); ih.biWidth = c.w; ih.biHeight = -c.h; ih.biPlanes = 1; ih.biBitCount = 32; ih.biCompression = BI_RGB;
    fwrite(&fh, sizeof(fh), 1, f); fwrite(&ih, sizeof(ih), 1, f); fwrite(c.px, 4, (size_t)c.w * c.h, f); fclose(f);
}
static bool FxGameInFront() {
    DWORD pid = 0; GetWindowThreadProcessId(GetForegroundWindow(), &pid);
    return pid == GetCurrentProcessId();
}
static bool FxTarget(int* W, int* H, POINT* org) {              // the game window's client area
    if (!g_gameWnd || !IsWindow(g_gameWnd)) { g_gameWnd = nullptr; EnumWindows(EnumWnd, 0); }
    if (!g_gameWnd || IsIconic(g_gameWnd)) return false;
    RECT cr; GetClientRect(g_gameWnd, &cr); org->x = org->y = 0; ClientToScreen(g_gameWnd, org);
    *W = cr.right; *H = cr.bottom; return *W >= 320 && *H >= 200 && *W <= 8192 && *H <= 8192;
}
// ---- name card (F11): own small window in the lower middle of the game picture
static char g_cardT[48] = "", g_cardS[96] = ""; static volatile LONG g_cardIx = 0, g_cardN = 0, g_cardSeq = 0; static volatile DWORD g_cardEnd = 0; static HANDLE g_cardEvent = nullptr, g_cardThread = nullptr;
// A thread that owns a window has to take its messages, or whoever sends one to that window waits for ever (NOTES 74).
static void PumpMsgs() { MSG msg; while (PeekMessageA(&msg, nullptr, 0, 0, PM_REMOVE)) { TranslateMessage(&msg); DispatchMessageA(&msg); } }
static DWORD WINAPI CardThread(LPVOID) {
    FxCtx c; c.wnd = CreateWindowExA(WS_EX_LAYERED | WS_EX_TRANSPARENT | WS_EX_TOPMOST | WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW, "STATIC", "", WS_POPUP, 0, 0, 16, 16, nullptr, nullptr, GetModuleHandleA(nullptr), nullptr);
    while (g_cardEvent) {
        PumpMsgs(); while (MsgWaitForMultipleObjects(1, &g_cardEvent, FALSE, INFINITE, QS_ALLINPUT) == WAIT_OBJECT_0 + 1) PumpMsgs();
        __try {
            float al = 0.f; LONG seq = -1; bool shown = false; int W = 0, H = 0; POINT org = { 0, 0 };
            for (;;) {
                if (seq != g_cardSeq) { seq = g_cardSeq; if (!FxTarget(&W, &H, &org) || !FxDib(c, (std::min)(W, (int)(H * 0.64f * g_uiScale)), (int)(H * 0.092f * g_uiScale))) break; CardDraw(c, g_cardT, g_cardS, (int)g_cardIx, (int)g_cardN); if (g_fxDump) FxWriteBmp(c, 90 + (int)(g_cardIx % 9)); }
                const bool out = (LONG)(GetTickCount() - g_cardEnd) > 0; al += out ? -0.06f : 0.14f; if (al > 1.f) al = 1.f; if (al <= 0.f && out) break;
                BLENDFUNCTION bf = { AC_SRC_OVER, 0, (BYTE)(255.f * (std::max)(0.f, al)), AC_SRC_ALPHA }; POINT dst = { org.x + (W - c.w) / 2, org.y + (int)(H * 0.76f + (out ? 0.f : (1.f - al) * H * 0.015f)) }, src = { 0, 0 }; SIZE sz = { c.w, c.h };
                if (FxGameInFront()) { UpdateLayeredWindow(c.wnd, nullptr, &dst, &sz, c.dc, &src, 0, &bf, ULW_ALPHA); if (!shown) { SetWindowPos(c.wnd, HWND_TOPMOST, dst.x, dst.y, c.w, c.h, SWP_NOACTIVATE | SWP_SHOWWINDOW); shown = true; } }
                else if (shown) { ShowWindow(c.wnd, SW_HIDE); shown = false; }
                PumpMsgs(); Sleep(16);
            }
        } __except (EXCEPTION_EXECUTE_HANDLER) { Log("card: fault"); }
        ShowWindow(c.wnd, SW_HIDE);
    }
    return 0;
}
static void Card(const char* title, const char* sub, int ix, int n, DWORD ms) {
    strcpy_s(g_cardT, title); strcpy_s(g_cardS, sub); g_cardIx = ix; g_cardN = n; g_cardEnd = GetTickCount() + ms; InterlockedIncrement(&g_cardSeq);
    if (!g_cardEvent) g_cardEvent = CreateEventA(nullptr, FALSE, FALSE, nullptr);
    if (!g_cardThread) g_cardThread = CreateThread(nullptr, 0, CardThread, nullptr, 0, nullptr);
    SetEvent(g_cardEvent);
}
// ---- Berserk (NOTES 62): he roars, and for g_bSec seconds he is in a rage: his body steams and crackles (the game's own 3D effects, in the world), he moves and strikes 1.25 times as fast, his blows reach a quarter further
// and he takes half the damage. The game has no model of its own for this: the "_D" models are empty death placeholders (second hash 0), so nothing is swapped.
static void BerserkStart() { g_bUntil = (GetTickCount() + (DWORD)g_bSec * 1000u) | 1u; g_bNext = 0; Log("berserk: on for %ld s", (long)g_bSec); Card("BERSERK", "The rage takes him", 0, 0, 2200); }
static void BerserkTick() {                                  // worker thread
    if (!g_bUntil) return; const DWORD now = GetTickCount();
    if (!g_transformed || !g_drive) { g_bUntil = 0; return; }
    if ((LONG)(now - g_bUntil) >= 0) { g_bUntil = 0; Log("berserk: over"); Card("BERSERK OVER", "The rage fades", 0, 0, 1800); return; }
    if ((LONG)(now - g_bNext) < 0) return; g_bNext = now + 420;
    const float H = g_camH > 0.f ? g_camH : 2200.f; if (!StrikeAt(g_tfEren, H)) return;
    const float S = H / 2200.f, T = 0.68f * H; const int steam[3] = { 1031, 1033, 1034 }; static int k = 0; k++;
    EffAsk(steam[k % 3], g_stP[0] + StR(-0.10f, 0.10f) * H, g_stP[1] + T * StR(0.30f, 0.85f), g_stP[2] + StR(-0.10f, 0.10f) * H, StR(0.f, 6.f), 0.55f * S, 0, 2600);
    if (k % 2 == 0) EffAsk(steam[(k + 1) % 3], g_stP[0] + StR(-0.10f, 0.10f) * H, g_stP[1] + T * StR(0.30f, 0.85f), g_stP[2] + StR(-0.10f, 0.10f) * H, StR(0.f, 6.f), 0.45f * S, 0, 2600);
    if (k % 3 == 0) StBolt(T * StR(0.2f, 0.95f), 0.12f * H, StR(1.2f, 2.4f) * S, 0);
}
// ---- controls panel (NOTES 48): the keys of the form that is being played and what they do, in its own small click-through window
static volatile LONG g_panelOn = 1; static HANDLE g_panelThread = nullptr;      // script "panel 0|1"
static const char* KeyName(const AtkMove& m) {             // the letter printed on the player's own keyboard for a move's key
    static char name[26][2]; if (m.key[0] < 'A' || m.key[0] > 'Z' || m.key[1]) return m.key;
    const int v = LayoutVk(m.vk); if (v < 'A' || v > 'Z') return m.key; name[v - 'A'][0] = (char)v; return name[v - 'A'];
}
static int PanelRows(int type, PanelRow* r, int cap, int fam, int* na) { type = BaseOf(type);       // fam: 0 keyboard, 1 Xbox, 2 PlayStation; *na = how many rows are moves, the rest are the keys every form has (jump, run, change back)
    int n = 0; const FormAtk* f = AtkOf(type); for (int i = 0; f && i < kMoves && f->m[i].vk && n < cap; i++) r[n++] = { fam ? PadName(PadOf(f->m[i].vk), fam) : KeyName(f->m[i]), f->m[i].name };
    *na = n; for (const JumpDef& k : kJump) if (k.type == type && n < cap) { r[n++] = { fam ? PadName(PB_A, fam) : "SPACE", "Jump" }; break; }
    if (BaseOf(type) != 700 && n < cap) r[n++] = { fam ? "STICK" : "SHIFT", fam ? "Run (full push)" : "Run" }; if (n < cap) r[n++] = { fam == 2 ? "L3+R3" : fam ? "LS+RS" : g_keyTfN, "Change back" }; return n;
}
static DWORD WINAPI PanelThread(LPVOID) {
    FxCtx c; c.wnd = CreateWindowExA(WS_EX_LAYERED | WS_EX_TRANSPARENT | WS_EX_TOPMOST | WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW, "STATIC", "", WS_POPUP, 0, 0, 16, 16, nullptr, nullptr, GetModuleHandleA(nullptr), nullptr);
    int type = 0, lw = 0, lh = 0, hot = -2, fam = 0, la = -1, lx = 0, ly = 0, lcw = 0, lch = 0, lhp = -1; bool redrew = true; LONG wpn = 0; float al = 0.f, dim = 1.f; bool shown = false; DWORD act = GetTickCount();      // dim: the panel stays quiet (60 %) while no move was played for a while
    while (!g_panelQuitReq) {
        PumpMsgs();
        __try {
            const bool on = g_panelOn && g_transformed && g_drive && GetTickCount() - g_drivenAt < 400 && (g_fxDump || FxGameInFront()); int W, H; POINT org;
            al += on ? 0.12f : -0.25f; al = al > 1.f ? 1.f : al < 0.f ? 0.f : al;
            if (al <= 0.f || !FxTarget(&W, &H, &org)) { if (shown) { ShowWindow(c.wnd, SW_HIDE); shown = false; } Sleep(120); continue; }
            uint8_t* me = g_driveChar; const int ty = me ? (int)*(uint16_t*)(me + 0x44) : type, ht = (int)g_moveHot;
            const int fm = (int)g_padUi; const LONG wp = g_wpn; const int hpc = g_hpOn ? (std::max)(0, (std::min)(100, (int)(g_hpFrac * 100.f + 0.5f))) : 100; /* a change of the health alone does not wake the panel from its quiet state (only a move, a form or a size does) */ const bool moved = ty != type || W != lw || H != lh || ht != hot || fm != fam || wp != wpn; if (moved || hpc != lhp) { wpn = wp;
                if (moved) act = GetTickCount(); PanelRow r[kMoves + 4]; int na = 0; const int n = PanelRows(ty, r, kMoves + 4, fm, &na); const char* nm = "TITAN"; for (int i = 0; i < (int)(sizeof(kShifters) / sizeof(kShifters[0])); i++) if (kShifters[i].type == ty) nm = kShifters[i].title;
                char hpTxt[24]; _snprintf_s(hpTxt, sizeof(hpTxt), _TRUNCATE, "TITAN HP:%d%%", hpc);
                PanelLay L; PanelLayout(H, nm, r, na, n - na, L, hpTxt); if (!FxDib(c, L.w, L.h)) { Sleep(500); continue; }
                PanelDraw(c, L, nm, r, na, n - na, ht, hpTxt); if (g_fxDump && (ty != type || fm != fam)) FxWriteBmp(c, 80 + ty / 10 % 10); type = ty; lw = W; lh = H; hot = ht; fam = fm; lhp = hpc; redrew = true;
            }
            dim += ((GetTickCount() - act > 9000 ? 0.6f : 1.f) - dim) * 0.08f; BLENDFUNCTION bf = { AC_SRC_OVER, 0, (BYTE)(255.f * al * dim), AC_SRC_ALPHA }; POINT dst = { org.x + (int)(W * 0.992f) - c.w, org.y + (int)(H * 0.975f) - c.h }, src = { 0, 0 }; SIZE sz = { c.w, c.h };
            { const int a8 = bf.SourceConstantAlpha; if (shown && !redrew && a8 == la && dst.x == lx && dst.y == ly && c.w == lcw && c.h == lch) { Sleep(40); continue; } la = a8; lx = dst.x; ly = dst.y; lcw = c.w; lch = c.h; redrew = false; }      // nothing changed: the window is not handed to the compositor again
            UpdateLayeredWindow(c.wnd, nullptr, &dst, &sz, c.dc, &src, 0, &bf, ULW_ALPHA); if (!shown) { SetWindowPos(c.wnd, HWND_TOPMOST, dst.x, dst.y, c.w, c.h, SWP_NOACTIVATE | SWP_SHOWWINDOW); shown = true; }
        } __except (EXCEPTION_EXECUTE_HANDLER) { Log("panel: fault"); Sleep(2000); }
        Sleep(al < 1.f ? 16 : 40);
    }
    if (c.wnd) DestroyWindow(c.wnd); return 0;
}
static LRESULT CALLBACK KeepProc(HWND h, UINT m, WPARAM w, LPARAM l) {
    WNDPROC old = (WNDPROC)GetPropA(h, "aot3_oldproc");
    if (GetPropA(h, "aot3_keep")) {
        if (m == WM_ACTIVATEAPP && w == 0) w = 1;
        else if (m == WM_ACTIVATE && LOWORD(w) == WA_INACTIVE) w = WA_ACTIVE;
        else if (m == WM_NCACTIVATE && w == 0) w = 1;
        else if (m == WM_KILLFOCUS) return 0;
    }
    return old ? CallWindowProcA(old, h, m, w, l) : DefWindowProcA(h, m, w, l);
}
// The game's main thread sits inside IDXGISwapChain::Present while its window is not in front (NOTES section 39), which freezes every character.
// Bringing the game's own window to the front is the only thing that releases it.
static void BringToFront() {
    if (!g_gameWnd || !IsWindow(g_gameWnd)) { g_gameWnd = nullptr; EnumWindows(EnumWnd, 0); }
    if (!g_gameWnd) { Log("front: the game window was not found"); return; }
    SwitchToThisWindow(g_gameWnd, TRUE);
    SetForegroundWindow(g_gameWnd);
    Log("front: asked Windows to put the game window in front (in front now: %s)", GameHasFocus() ? "yes" : "not yet");
}
// Not activated, only raised above every other window, so nothing covers the game and the swap chain keeps being presented.
static void SetTopmost(bool on) {
    if (!g_gameWnd || !IsWindow(g_gameWnd)) { g_gameWnd = nullptr; EnumWindows(EnumWnd, 0); }
    if (!g_gameWnd) { Log("topmost: the game window was not found"); return; }
    const BOOL ok = SetWindowPos(g_gameWnd, on ? HWND_TOPMOST : HWND_NOTOPMOST, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
    Log("topmost: %s (%s)", on ? "ON" : "OFF", ok ? "done" : "failed");
}
static void SetKeepAlive(bool on) {
    if (!g_gameWnd || !IsWindow(g_gameWnd)) { g_gameWnd = nullptr; EnumWindows(EnumWnd, 0); }
    if (!g_gameWnd) { Log("keep-alive: the game window was not found"); return; }
    if (!GetPropA(g_gameWnd, "aot3_oldproc")) {
        WNDPROC old = (WNDPROC)GetWindowLongPtrA(g_gameWnd, GWLP_WNDPROC);
        SetPropA(g_gameWnd, "aot3_oldproc", (HANDLE)old);
        SetWindowLongPtrA(g_gameWnd, GWLP_WNDPROC, (LONG_PTR)KeepProc);
        Log("keep-alive: window procedure replaced on window %p (old %p)", g_gameWnd, (void*)old);
    }
    if (on) SetPropA(g_gameWnd, "aot3_keep", (HANDLE)1); else RemovePropA(g_gameWnd, "aot3_keep");
    Log("keep-alive: %s", on ? "ON (the game keeps running without focus)" : "OFF");
    if (on) {
        // The game has usually been deactivated already; tell it that it is active again (messages to the game's own window only).
        DWORD_PTR res = 0;
        const LRESULT r1 = SendMessageTimeoutA(g_gameWnd, WM_ACTIVATEAPP, TRUE, 0, SMTO_ABORTIFHUNG, 1000, &res);
        const LRESULT r2 = SendMessageTimeoutA(g_gameWnd, WM_ACTIVATE, WA_ACTIVE, 0, SMTO_ABORTIFHUNG, 1000, &res);
        const LRESULT r3 = SendMessageTimeoutA(g_gameWnd, WM_SETFOCUS, 0, 0, SMTO_ABORTIFHUNG, 1000, &res);
        Log("keep-alive: activation messages sent (results %lld %lld %lld)", (long long)r1, (long long)r2, (long long)r3);
    }
}

// ---------------------------------------------------------------- test script
// mod\script.txt, run when the event Local\aot3titan_script is set. One command per line:
//   wait <ms> | move <heading deg> <run 0/1> <ms> | stop | drive on|off | keepalive on|off | passive on|off | protect on|off | state | report | log <text>
// Headings are world directions (0 = +X, 90 = +Z). While a script runs it replaces the keyboard for the driven Eren.
#define kScriptPath DataPath("script.txt")
struct Step { char op[16]; float a, b; int ms; char text[96]; };
static std::vector<Step> g_steps;
static size_t g_stepIdx = 0;
static DWORD g_stepEnd = 0;
static bool g_scriptRun = false;

static void LogState(const char* why) {
    __try {
        uint8_t* e = g_driveChar; uint8_t* p = g_playerChar;
        if (e) {
            uint8_t* ctl = *(uint8_t**)(e + 0xb00);
            uint8_t* comp = ctl ? *(uint8_t**)(ctl + 0x2d0) : nullptr;
            uint8_t* inst = comp ? *(uint8_t**)(comp + 0x20) : nullptr;
            Log("state[%s] Eren pos %.0f %.0f %.0f hp %u team %u flags %llx tgt %llx/%llx mode %u motion %u | passive %ld clears %ld faults %ld",
                why, ((float*)(e + 0x60))[0], ((float*)(e + 0x60))[1], ((float*)(e + 0x60))[2], *(uint32_t*)(e + 0xc8), (unsigned)*(e + 0x20b),
                (unsigned long long)*(uint64_t*)(e + 0x90), (unsigned long long)*(uint64_t*)(e + 0xb10), (unsigned long long)*(uint64_t*)(e + 0xb18),
                (unsigned)*(e + 0x204), inst ? *(uint32_t*)inst : 0u, g_passive, g_clears, g_clearFaults);
        }
        if (p) Log("state[%s] Scout pos %.0f %.0f %.0f hp %u flags %llx | refills %ld", why, ((float*)(p + 0x60))[0], ((float*)(p + 0x60))[1], ((float*)(p + 0x60))[2],
                   *(uint32_t*)(p + 0xc8), (unsigned long long)*(uint64_t*)(p + 0x90), g_refills);
    } __except (EXCEPTION_EXECUTE_HANDLER) { Log("state[%s]: unreadable", why); }
}


// ---- in-game screenshots (script "shotburst"): hooks IDXGISwapChain::Present / Present1 through the swap chain class's vtable; when asked, copies the game's own back buffer
// into a read-back buffer and writes a small cropped BMP. It never looks at the desktop or at other windows and works while the game window is covered.
typedef HRESULT (STDMETHODCALLTYPE *PresentFn)(IDXGISwapChain*, UINT, UINT);
typedef HRESULT (STDMETHODCALLTYPE *Present1Fn)(IDXGISwapChain1*, UINT, UINT, const DXGI_PRESENT_PARAMETERS*);
static PresentFn  g_origPresent = nullptr;
static Present1Fn g_origPresent1 = nullptr;
static void** g_slotPresent = nullptr;
static void** g_slotPresent1 = nullptr;
typedef void (STDMETHODCALLTYPE *ExecFn)(ID3D12CommandQueue*, UINT, ID3D12CommandList* const*);
static ExecFn g_origExec = nullptr;
static void** g_slotExec = nullptr;
struct QSeen { ID3D12CommandQueue* q; volatile LONG n; int type; };
static QSeen g_qs[32];
static volatile LONG g_qCount = 0;
static void STDMETHODCALLTYPE ExecHook(ID3D12CommandQueue* q, UINT n, ID3D12CommandList* const* l) {
    const LONG c = g_qCount;
    int i = 0;
    for (; i < c; i++) if (g_qs[i].q == q) break;
    if (i < c) InterlockedIncrement(&g_qs[i].n);
    else if (c < 32) {
        int type = -1; __try { D3D12_COMMAND_QUEUE_DESC d = q->GetDesc(); type = (int)d.Type; } __except (EXCEPTION_EXECUTE_HANDLER) {}
        g_qs[c].q = q; g_qs[c].n = 1; g_qs[c].type = type; MemoryBarrier(); InterlockedIncrement(&g_qCount);
    }
    g_origExec(q, n, l);
}
static ID3D12CommandQueue* BestQueue() {                       // the direct queue that has executed the most command lists = the one the game renders on
    ID3D12CommandQueue* best = nullptr; LONG bn = 0;
    for (int i = 0; i < g_qCount && i < 32; i++) if (g_qs[i].type == D3D12_COMMAND_LIST_TYPE_DIRECT && g_qs[i].n > bn) { bn = g_qs[i].n; best = g_qs[i].q; }
    return best;
}
static volatile LONG g_shotLeft = 0, g_shotGapMs = 300, g_shotIdx = 0, g_shotDiv = 6, g_shotFaults = 0; volatile LONG g_presentCalls = 0;
static volatile LONG g_shotX0 = 250, g_shotX1 = 750, g_shotY0 = 50, g_shotY1 = 1000;   // crop in thousandths of the back buffer
static DWORD g_shotNext = 0;
static char g_shotPrefix[240] = { 0 };

struct ShotRes {
    ID3D12Device* dev = nullptr; ID3D12CommandAllocator* al = nullptr; ID3D12GraphicsCommandList* cl = nullptr; ID3D12Fence* fence = nullptr;
    HANDLE ev = nullptr; UINT64 val = 0; ID3D12Resource* rb = nullptr; UINT64 total = 0;
    D3D12_PLACED_SUBRESOURCE_FOOTPRINT fp = {}; UINT w = 0, h = 0; DXGI_FORMAT fmt = DXGI_FORMAT_UNKNOWN;
};
static ShotRes g_sr;

static float HalfToFloat(uint16_t h) {
    const uint32_t s = (h >> 15) & 1, e = (h >> 10) & 31, m = h & 1023;
    float v;
    if (e == 0) v = ldexpf((float)m, -24); else if (e == 31) v = 65504.f; else v = ldexpf((float)(m | 1024), (int)e - 25);
    return s ? -v : v;
}

static void ShotWrite(const uint8_t* data, UINT pitch, UINT w, UINT h, DXGI_FORMAT fmt, const char* path) {
    int x0 = (int)((long long)g_shotX0 * w / 1000), x1 = (int)((long long)g_shotX1 * w / 1000), y0 = (int)((long long)g_shotY0 * h / 1000), y1 = (int)((long long)g_shotY1 * h / 1000);
    const int dv = (std::max)((int)g_shotDiv, 1);
    x1 = (std::min)(x1, (int)w); y1 = (std::min)(y1, (int)h);
    const int cw = (std::max)((x1 - x0) / dv, 1), ch = (std::max)((y1 - y0) / dv, 1);
    const int rowBytes = (cw * 3 + 3) & ~3;
    std::vector<uint8_t> out(54 + (size_t)rowBytes * ch, 0);
    uint8_t* hd = out.data();
    hd[0] = 'B'; hd[1] = 'M'; *(uint32_t*)(hd + 2) = (uint32_t)out.size(); *(uint32_t*)(hd + 10) = 54; *(uint32_t*)(hd + 14) = 40;
    *(int32_t*)(hd + 18) = cw; *(int32_t*)(hd + 22) = ch; *(uint16_t*)(hd + 26) = 1; *(uint16_t*)(hd + 28) = 24; *(uint32_t*)(hd + 34) = (uint32_t)(rowBytes * ch);
    for (int j = 0; j < ch; j++) {
        const uint8_t* srow = data + (size_t)(y0 + j * dv) * pitch;
        uint8_t* drow = hd + 54 + (size_t)(ch - 1 - j) * rowBytes;
        for (int i = 0; i < cw; i++) {
            const uint8_t* px = srow + (size_t)(x0 + i * dv) * ((fmt == DXGI_FORMAT_R16G16B16A16_FLOAT) ? 8 : 4);
            int r = 0, g = 0, b = 0;
            switch (fmt) {
            case DXGI_FORMAT_B8G8R8A8_UNORM: case DXGI_FORMAT_B8G8R8A8_UNORM_SRGB: case DXGI_FORMAT_B8G8R8X8_UNORM: b = px[0]; g = px[1]; r = px[2]; break;
            case DXGI_FORMAT_R8G8B8A8_UNORM: case DXGI_FORMAT_R8G8B8A8_UNORM_SRGB: r = px[0]; g = px[1]; b = px[2]; break;
            case DXGI_FORMAT_R10G10B10A2_UNORM: { const uint32_t v = *(const uint32_t*)px; r = (v & 1023) >> 2; g = ((v >> 10) & 1023) >> 2; b = ((v >> 20) & 1023) >> 2; break; }
            case DXGI_FORMAT_R16G16B16A16_FLOAT: {
                const uint16_t* q = (const uint16_t*)px; float c[3] = { HalfToFloat(q[0]), HalfToFloat(q[1]), HalfToFloat(q[2]) }; int o[3];
                for (int k = 0; k < 3; k++) { float v = c[k] < 0.f ? 0.f : (c[k] > 1.f ? 1.f : c[k]); v = v <= 0.0031308f ? 12.92f * v : 1.055f * powf(v, 1.f / 2.4f) - 0.055f; o[k] = (int)(v * 255.f + 0.5f); }
                r = o[0]; g = o[1]; b = o[2]; break; }
            default: break;
            }
            drow[i * 3] = (uint8_t)b; drow[i * 3 + 1] = (uint8_t)g; drow[i * 3 + 2] = (uint8_t)r;
        }
    }
    HANDLE f = CreateFileA(path, GENERIC_WRITE, 0, nullptr, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, nullptr);
    if (f != INVALID_HANDLE_VALUE) { DWORD n = 0; WriteFile(f, out.data(), (DWORD)out.size(), &n, nullptr); CloseHandle(f); }
}

static void ShotFree() {
    if (g_sr.rb) g_sr.rb->Release(); if (g_sr.fence) g_sr.fence->Release(); if (g_sr.cl) g_sr.cl->Release(); if (g_sr.al) g_sr.al->Release();
    if (g_sr.ev) CloseHandle(g_sr.ev); if (g_sr.dev) g_sr.dev->Release();
    g_sr = ShotRes();
}

static ID3D12CommandQueue* PresentQueue(IDXGISwapChain* sc);
static bool ShotGrab(IDXGISwapChain* sc, const char* path) {
    bool ok = false;
    IDXGISwapChain3* sc3 = nullptr; ID3D12Resource* bb = nullptr; ID3D12CommandQueue* q = nullptr;
    if (FAILED(sc->QueryInterface(__uuidof(IDXGISwapChain3), (void**)&sc3))) { Log("shot: no IDXGISwapChain3"); return false; }
    const UINT idx = sc3->GetCurrentBackBufferIndex();
    q = PresentQueue(sc); if (!q) q = BestQueue();            // on the queue of the picture, behind everything that was drawn into it
    if (FAILED(sc3->GetBuffer(idx, __uuidof(ID3D12Resource), (void**)&bb)) || !q) { Log("shot: no usable back buffer / queue (buffer %p, queue %p, %ld queues seen)", bb, q, (long)g_qCount); if (bb) bb->Release(); sc3->Release(); return false; }
    q->AddRef();
    const D3D12_RESOURCE_DESC d = bb->GetDesc();
    ID3D12Device* dev = nullptr; bb->GetDevice(__uuidof(ID3D12Device), (void**)&dev);
    if (!dev) { bb->Release(); q->Release(); sc3->Release(); return false; }
    if (g_sr.dev != dev || g_sr.w != (UINT)d.Width || g_sr.h != d.Height || g_sr.fmt != d.Format) {
        ShotFree();
        g_sr.dev = dev; dev->AddRef(); g_sr.w = (UINT)d.Width; g_sr.h = d.Height; g_sr.fmt = d.Format;
        UINT rows = 0; UINT64 rowSize = 0;
        dev->GetCopyableFootprints(&d, 0, 1, 0, &g_sr.fp, &rows, &rowSize, &g_sr.total);
        D3D12_HEAP_PROPERTIES hp = {}; hp.Type = D3D12_HEAP_TYPE_READBACK;
        D3D12_RESOURCE_DESC bd = {}; bd.Dimension = D3D12_RESOURCE_DIMENSION_BUFFER; bd.Width = g_sr.total; bd.Height = 1; bd.DepthOrArraySize = 1; bd.MipLevels = 1; bd.SampleDesc.Count = 1; bd.Layout = D3D12_TEXTURE_LAYOUT_ROW_MAJOR;
        const bool ok1 = SUCCEEDED(dev->CreateCommittedResource(&hp, D3D12_HEAP_FLAG_NONE, &bd, D3D12_RESOURCE_STATE_COPY_DEST, nullptr, __uuidof(ID3D12Resource), (void**)&g_sr.rb))
            && SUCCEEDED(dev->CreateCommandAllocator(D3D12_COMMAND_LIST_TYPE_DIRECT, __uuidof(ID3D12CommandAllocator), (void**)&g_sr.al))
            && SUCCEEDED(dev->CreateCommandList(0, D3D12_COMMAND_LIST_TYPE_DIRECT, g_sr.al, nullptr, __uuidof(ID3D12GraphicsCommandList), (void**)&g_sr.cl))
            && SUCCEEDED(dev->CreateFence(0, D3D12_FENCE_FLAG_NONE, __uuidof(ID3D12Fence), (void**)&g_sr.fence));
        if (ok1) { g_sr.cl->Close(); g_sr.ev = CreateEventA(nullptr, FALSE, FALSE, nullptr); }
        Log("shot: read-back set up %ux%u format %d, %llu bytes, ok=%d", g_sr.w, g_sr.h, (int)g_sr.fmt, (unsigned long long)g_sr.total, ok1 ? 1 : 0);
        if (!ok1) { ShotFree(); dev->Release(); bb->Release(); q->Release(); sc3->Release(); return false; }
    }
    dev->Release();
    g_sr.al->Reset(); g_sr.cl->Reset(g_sr.al, nullptr);
    D3D12_RESOURCE_BARRIER b = {}; b.Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; b.Transition.pResource = bb; b.Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
    b.Transition.StateBefore = D3D12_RESOURCE_STATE_PRESENT; b.Transition.StateAfter = D3D12_RESOURCE_STATE_COPY_SOURCE;
    g_sr.cl->ResourceBarrier(1, &b);
    D3D12_TEXTURE_COPY_LOCATION dst = {}, src = {};
    dst.pResource = g_sr.rb; dst.Type = D3D12_TEXTURE_COPY_TYPE_PLACED_FOOTPRINT; dst.PlacedFootprint = g_sr.fp;
    src.pResource = bb; src.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX; src.SubresourceIndex = 0;
    g_sr.cl->CopyTextureRegion(&dst, 0, 0, 0, &src, nullptr);
    std::swap(b.Transition.StateBefore, b.Transition.StateAfter);
    g_sr.cl->ResourceBarrier(1, &b);
    g_sr.cl->Close();
    ID3D12CommandList* lists[1] = { g_sr.cl };
    q->ExecuteCommandLists(1, lists);
    q->Signal(g_sr.fence, ++g_sr.val);
    g_sr.fence->SetEventOnCompletion(g_sr.val, g_sr.ev);
    if (WaitForSingleObject(g_sr.ev, 3000) == WAIT_OBJECT_0) {
        void* mp = nullptr; D3D12_RANGE rr = { 0, (SIZE_T)g_sr.total };
        if (SUCCEEDED(g_sr.rb->Map(0, &rr, &mp)) && mp) {
            ShotWrite((const uint8_t*)mp + g_sr.fp.Offset, g_sr.fp.Footprint.RowPitch, g_sr.w, g_sr.h, g_sr.fmt, path);
            D3D12_RANGE none = { 0, 0 }; g_sr.rb->Unmap(0, &none); ok = true;
        }
    } else Log("shot: the copy did not finish in 3 s");
    bb->Release(); q->Release(); sc3->Release();
    return ok;
}

static void ShotMaybe(IDXGISwapChain* sc) {
    const LONG n = InterlockedIncrement(&g_presentCalls);
    if (n == 1 || n == 600) Log("present hook: %ld calls so far", (long)n);
    if (g_shotLeft <= 0) return;
    const DWORD now = GetTickCount();
    if ((int)(now - g_shotNext) < 0) return;
    __try {
        DXGI_SWAP_CHAIN_DESC d = {};
        if (SUCCEEDED(sc->GetDesc(&d)) && g_gameWnd && d.OutputWindow != g_gameWnd) return;
        char path[300]; _snprintf_s(path, sizeof(path), _TRUNCATE, "%s_%04ld.bmp", g_shotPrefix, (long)g_shotIdx);
        if (ShotGrab(sc, path)) { InterlockedIncrement(&g_shotIdx); }
        g_shotNext = GetTickCount() + (DWORD)g_shotGapMs;
        InterlockedDecrement(&g_shotLeft);
    } __except (EXCEPTION_EXECUTE_HANDLER) { InterlockedIncrement(&g_shotFaults); g_shotLeft = 0; }
}

static ID3D12CommandQueue* PresentQueue(IDXGISwapChain* sc) {     // the queue this swap chain presents on (NOTES 57); the hooks see every queue the game uses, its address stands in the swap chain object
    static void** of = nullptr; static void** at = nullptr; static ID3D12CommandQueue* is = nullptr; static LONG seen = -1; static int told = 0; void** real = VfxRealChain(sc);      // checked anew for every picture: the game may have made a new swap chain (other resolution, frame generation switched)
    if (real && real == of) { if (is && at) { __try { if (*at == (void*)is) return is; } __except (EXCEPTION_EXECUTE_HANDLER) {} } else if (seen == g_qCount) return nullptr; }
    ID3D12CommandQueue* q[32]; int n = 0; for (; n < g_qCount && n < 32; n++) q[n] = g_qs[n].q; of = real; at = nullptr; seen = g_qCount; is = VfxQueueOf(sc, q, n, &at);
    if (told < 12) { told++; ID3D12CommandQueue* b = BestQueue(); Log("pictures: %d queues seen, the picture is presented on %p, the world is drawn on %p%s", n, is, b, !is ? " - not known yet" : is == b ? " - the same one" : " - another one (frame generation)"); } return is;
}
static volatile LONG g_scLook = 0;
static void ScLook(IDXGISwapChain* sc) {                        // script "queuelook": what the swap chain object points at (names of the modules the vtables belong to), and where a known queue stands
    if (!InterlockedExchange(&g_scLook, 0)) return; auto Mod = [](void* p, char* o, size_t n) { HMODULE m = nullptr; char f[MAX_PATH] = ""; if (GetModuleHandleExA(6, (LPCSTR)p, &m) && m) { GetModuleFileNameA(m, f, sizeof(f)); const char* b = strrchr(f, '\\'); _snprintf_s(o, n, _TRUNCATE, "%s+%llx", b ? b + 1 : f, (unsigned long long)((uint8_t*)p - (uint8_t*)m)); return true; } o[0] = 0; return false; };
    char t[160]; Mod(*(void**)sc, t, sizeof(t)); DXGI_SWAP_CHAIN_DESC d = {}; sc->GetDesc(&d); Log("sclook: swap chain %p vtable %s, %ux%u, %u buffers, flags %x, effect %d, window %p (game %p), thread %lu", sc, t, d.BufferDesc.Width, d.BufferDesc.Height, d.BufferCount, d.Flags, (int)d.SwapEffect, d.OutputWindow, g_gameWnd, GetCurrentThreadId());
    for (int i = 0; i < g_qCount && i < 32; i++) { Mod(*(void**)g_qs[i].q, t, sizeof(t)); D3D12_COMMAND_QUEUE_DESC q = g_qs[i].q->GetDesc(); Log("sclook: queue %d %p type %d priority %d flags %x, %ld lists, vtable %s", i, g_qs[i].q, (int)q.Type, (int)q.Priority, (unsigned)q.Flags, (long)g_qs[i].n, t); }
    for (int i = 1; i < 400; i++) { void* p = nullptr; __try { p = ((void**)sc)[i]; if ((uintptr_t)p < 0x10000 || ((uintptr_t)p & 7) || (uintptr_t)p > 0x7fffffffffff) continue; void* v = *(void**)p; if (Mod(v, t, sizeof(t)) && !strstr(t, "dxgi")) Log("sclook: +%03x -> %p vtable %s", i * 8, p, t); for (int k = 0; k < 512; k++) for (int j = 0; j < g_qCount; j++) if (((void**)p)[k] == (void*)g_qs[j].q) Log("sclook: +%03x -> %p +%03x holds queue %d", i * 8, p, k * 8, j); } __except (EXCEPTION_EXECUTE_HANDLER) {} }
}
#include "blackwatch.inc"
static HRESULT STDMETHODCALLTYPE PresentHook(IDXGISwapChain* sc, UINT sync, UINT flags) { ArmAt(3); ScLook(sc); ShotMaybe(sc); BlackWatch(sc); return g_origPresent(sc, sync, flags); }
static HRESULT STDMETHODCALLTYPE Present1Hook(IDXGISwapChain1* sc, UINT sync, UINT flags, const DXGI_PRESENT_PARAMETERS* pp) { ArmAt(3); ScLook(sc); ShotMaybe(sc); BlackWatch(sc); return g_origPresent1(sc, sync, flags, pp); }

static bool PatchSlot(void** slot, void* fn, void** saveOld) {
    DWORD old = 0;
    if (!VirtualProtect(slot, sizeof(void*), PAGE_READWRITE, &old)) return false;
    *saveOld = *slot; *slot = fn;
    VirtualProtect(slot, sizeof(void*), old, &old);
    return true;
}

static void InstallShotHook() {
    HMODULE d3d12 = GetModuleHandleA("d3d12.dll"), dxgi = GetModuleHandleA("dxgi.dll");
    if (!d3d12 || !dxgi) { Log("shot hook NOT installed: d3d12.dll / dxgi.dll are not loaded"); return; }
    typedef HRESULT (WINAPI *CreateDevFn)(IUnknown*, D3D_FEATURE_LEVEL, REFIID, void**);
    typedef HRESULT (WINAPI *CreateFacFn)(REFIID, void**);
    CreateDevFn createDev = (CreateDevFn)GetProcAddress(d3d12, "D3D12CreateDevice");
    CreateFacFn createFac = (CreateFacFn)GetProcAddress(dxgi, "CreateDXGIFactory1");
    if (!createDev || !createFac) { Log("shot hook NOT installed: entry points missing"); return; }
    ID3D12Device* dev = nullptr; ID3D12CommandQueue* q = nullptr; IDXGIFactory2* fac = nullptr; IDXGISwapChain1* sc = nullptr;
    HWND hw = CreateWindowExA(0, "STATIC", "aot3titan-probe", WS_POPUP, 0, 0, 8, 8, nullptr, nullptr, GetModuleHandleA(nullptr), nullptr);
    bool ok = false;
    if (hw && SUCCEEDED(createDev(nullptr, D3D_FEATURE_LEVEL_11_0, __uuidof(ID3D12Device), (void**)&dev)) && dev) {
        D3D12_COMMAND_QUEUE_DESC qd = {}; qd.Type = D3D12_COMMAND_LIST_TYPE_DIRECT;
        if (SUCCEEDED(dev->CreateCommandQueue(&qd, __uuidof(ID3D12CommandQueue), (void**)&q)) && SUCCEEDED(createFac(__uuidof(IDXGIFactory2), (void**)&fac))) {
            DXGI_SWAP_CHAIN_DESC1 sd = {}; sd.Width = 8; sd.Height = 8; sd.Format = DXGI_FORMAT_B8G8R8A8_UNORM; sd.SampleDesc.Count = 1; sd.BufferUsage = DXGI_USAGE_RENDER_TARGET_OUTPUT; sd.BufferCount = 2; sd.SwapEffect = DXGI_SWAP_EFFECT_FLIP_DISCARD;
            if (SUCCEEDED(fac->CreateSwapChainForHwnd(q, hw, &sd, nullptr, nullptr, &sc)) && sc) {
                void** vt = *(void***)sc;
                ok = PatchSlot(&vt[8], (void*)&PresentHook, (void**)&g_origPresent) && PatchSlot(&vt[22], (void*)&Present1Hook, (void**)&g_origPresent1);
                g_slotPresent = &vt[8]; g_slotPresent1 = &vt[22];
                void** qvt = *(void***)q;
                if (ok && PatchSlot(&qvt[10], (void*)&ExecHook, (void**)&g_origExec)) g_slotExec = &qvt[10];
            }
        }
    }
    if (sc) sc->Release(); if (fac) fac->Release(); if (q) q->Release(); if (dev) dev->Release(); if (hw) DestroyWindow(hw);
    Log("shot hook %s (Present %p, Present1 %p, ExecuteCommandLists %p)", ok ? "installed" : "NOT installed", (void*)g_origPresent, (void*)g_origPresent1, (void*)g_origExec);
    if (!ok) { g_slotPresent = g_slotPresent1 = nullptr; }
}

static void RemoveShotHook() {
    g_shotLeft = 0;
    DWORD old = 0; void* tmp = nullptr;
    if (g_slotPresent && g_origPresent) PatchSlot(g_slotPresent, (void*)g_origPresent, &tmp);
    if (g_slotPresent1 && g_origPresent1) PatchSlot(g_slotPresent1, (void*)g_origPresent1, &tmp);
    if (g_slotExec && g_origExec) PatchSlot(g_slotExec, (void*)g_origExec, &tmp);
    g_slotExec = nullptr;
    (void)old;
    g_slotPresent = g_slotPresent1 = nullptr;
    Sleep(200);                    // a frame that is already inside the hook gets out before the DLL goes
    ShotFree(); BwFree();
}

static bool LoadScript() {
    g_steps.clear();
    FILE* f = nullptr;
    if (fopen_s(&f, kScriptPath, "r") != 0 || !f) { Log("script: cannot open %s", kScriptPath); return false; }
    char line[256];
    while (fgets(line, sizeof(line), f)) {
        Step s; memset(&s, 0, sizeof(s));
        char op[32] = { 0 }, w1[96] = { 0 };
        float a = 0, b = 0; int ms = 0;
        if (sscanf_s(line, "%31s", op, (unsigned)sizeof(op)) != 1 || op[0] == '#') continue;
        if (!_stricmp(op, "wait")) { if (sscanf_s(line, "%*s %d", &ms) != 1) continue; }
        else if (!_stricmp(op, "move")) { if (sscanf_s(line, "%*s %f %f %d", &a, &b, &ms) != 3) continue; }
        else if (!_stricmp(op, "drive") || !_stricmp(op, "fx") || !_stricmp(op, "fxdump") || !_stricmp(op, "topmost") || !_stricmp(op, "keepalive") || !_stricmp(op, "passive") || !_stricmp(op, "protect") || !_stricmp(op, "transform") || !_stricmp(op, "autopreload") || !_stricmp(op, "attack") || !_stricmp(op, "god") || !_stricmp(op, "watch") || !_stricmp(op, "cues")) {
            if (sscanf_s(line, "%*s %95s", w1, (unsigned)sizeof(w1)) != 1) continue;
            a = (!_stricmp(w1, "on")) ? 1.f : 0.f;
        }
        else if (!_stricmp(op, "pflag") || !_stricmp(op, "flagbits")) { unsigned long long m = 0; if (!_stricmp(op, "pflag")) { char w[16] = { 0 }; if (sscanf_s(line, "%*s %15s", w, 16u) != 1) continue; a = !_stricmp(w, "on") ? 1.f : 0.f; } else { if (sscanf_s(line, "%*s %llx %f", &m, &a) != 2) continue; } _snprintf_s(s.text, sizeof(s.text), _TRUNCATE, "%llx", m); }
        else if (!_stricmp(op, "clear")) { char w[16] = { 0 }; if (sscanf_s(line, "%*s %15s", w, 16u) != 1) continue; a = !_stricmp(w, "on") ? 1.f : 0.f; }
        else if (!_stricmp(op, "look")) { if (sscanf_s(line, "%*s %f %f", &a, &b) != 2) continue; }
        else if (!_stricmp(op, "mode") || !_stricmp(op, "hide")) { if (sscanf_s(line, "%*s %f", &a) != 1) continue; }
        else if (!_stricmp(op, "gauge")) { unsigned long long ad = 0; if (sscanf_s(line, "%*s %f %f %llx", &a, &b, &ad) < 2) continue; _snprintf_s(s.text, sizeof(s.text), _TRUNCATE, "%llx", ad); }
        else if (!_stricmp(op, "killat") || !_stricmp(op, "despawn")) { unsigned long long ad = 0; if (sscanf_s(line, "%*s %llx", &ad) != 1) continue; _snprintf_s(s.text, sizeof(s.text), _TRUNCATE, "%llx", ad); }
        else if (!_stricmp(op, "bset")) { unsigned long long m = 0; if (sscanf_s(line, "%*s %llx", &m) != 1) continue; _snprintf_s(s.text, sizeof(s.text), _TRUNCATE, "%llx", m); }
        else if (!_stricmp(op, "shifter")) { if (sscanf_s(line, "%*s %95s", w1, (unsigned)sizeof(w1)) != 1) continue; strncpy_s(s.text, sizeof(s.text), w1, _TRUNCATE); }
        else if (!_stricmp(op, "tp")) { float zz = 0; if (sscanf_s(line, "%*s %f %f %f", &a, &b, &zz) != 3) continue; ms = (int)zz; }
        else if (!_stricmp(op, "park") || !_stricmp(op, "mission") || !_stricmp(op, "fxlead") || !_stricmp(op, "strike") || !_stricmp(op, "lift") || !_stricmp(op, "hop") || !_stricmp(op, "boost")) { if (sscanf_s(line, "%*s %f", &a) != 1) continue; }
        else if (!_stricmp(op, "hold")) { unsigned ho = 0; if (sscanf_s(line, "%*s %x %f", &ho, &b) != 2 || ho >= 0x1500) continue; a = (float)ho; }
        else if (!_stricmp(op, "hp") || !_stricmp(op, "armor") || !_stricmp(op, "regen") || !_stricmp(op, "cooldown")) { if (sscanf_s(line, "%*s %f", &a) != 1) continue; }
        else if (!_stricmp(op, "atkrange") || !_stricmp(op, "freeze") || !_stricmp(op, "padsim") || !_stricmp(op, "blur") || !_stricmp(op, "roar") || !_stricmp(op, "cmdlog") || !_stricmp(op, "facecam") || !_stricmp(op, "thumb") || !_stricmp(op, "creep") || !_stricmp(op, "arm") || !_stricmp(op, "bitehand") || !_stricmp(op, "bitehide") || !_stricmp(op, "armfix") || !_stricmp(op, "fx3d") || !_stricmp(op, "vfx") || !_stricmp(op, "scene") || !_stricmp(op, "camdump") || !_stricmp(op, "turnspeed") || !_stricmp(op, "tempo") || !_stricmp(op, "stepturn") || !_stricmp(op, "govern") || !_stricmp(op, "feet") || !_stricmp(op, "carry") || !_stricmp(op, "odmkeys") || !_stricmp(op, "rate") || !_stricmp(op, "walls") || !_stricmp(op, "root") || !_stricmp(op, "hudid") || !_stricmp(op, "ability") || !_stricmp(op, "panel") || !_stricmp(op, "steps") || !_stricmp(op, "hull") || !_stricmp(op, "pure") || !_stricmp(op, "nogo") || !_stricmp(op, "scoutsleep") || !_stricmp(op, "hudhide") || !_stricmp(op, "layeroff") || !_stricmp(op, "census") || !_stricmp(op, "trace") || !_stricmp(op, "assist") || !_stricmp(op, "jumpmode") || !_stricmp(op, "jumplog") || !_stricmp(op, "camclip") || !_stricmp(op, "hidescout") || !_stricmp(op, "shut") || !_stricmp(op, "strikes") || !_stricmp(op, "abitson") || !_stricmp(op, "native")) { if (sscanf_s(line, "%*s %f", &a) != 1) continue; }
        else if (!_stricmp(op, "atkanim") || !_stricmp(op, "mute")) { if (sscanf_s(line, "%*s %95s", w1, (unsigned)sizeof(w1)) != 1) continue; strncpy_s(s.text, sizeof(s.text), w1, _TRUNCATE); }
        else if (!_stricmp(op, "eff") || !_stricmp(op, "dmg") || !_stricmp(op, "effneed") || !_stricmp(op, "snd") || !_stricmp(op, "sndbank") || !_stricmp(op, "corpse") || !_stricmp(op, "effscan") || !_stricmp(op, "scplay") || !_stricmp(op, "bite") || !_stricmp(op, "scscan") || !_stricmp(op, "mouth")) { const char* t = strstr(line, op); t += strlen(op); strncpy_s(s.text, t, _TRUNCATE); }
        else if (!_stricmp(op, "padstick")) { float x = 0, y = 0, d = 500; if (sscanf_s(line, "%*s %f %f %f", &x, &y, &d) < 2) continue; a = x; b = y; ms = (DWORD)d; }
        else if (!_stricmp(op, "key") || !_stricmp(op, "pad")) { float d = 80; if (sscanf_s(line, "%*s %95s %f", w1, (unsigned)sizeof(w1), &d) < 1) continue; b = d; strncpy_s(s.text, sizeof(s.text), w1, _TRUNCATE); }
        else if (!_stricmp(op, "abits")) { unsigned long long x = 0, y = 0, z = 0; if (sscanf_s(line, "%*s %llx %llx %llx", &x, &y, &z) != 3) continue; _snprintf_s(s.text, sizeof(s.text), _TRUNCATE, "%llx %llx %llx", x, y, z); }
        else if (!_stricmp(op, "force")) { unsigned long long x = 0; if (sscanf_s(line, "%*s %llx", &x) != 1) continue; _snprintf_s(s.text, sizeof(s.text), _TRUNCATE, "%llx", x); }
        else if (!_stricmp(op, "shotburst")) { char pf[200] = { 0 }; float n = 0, gap = 300; if (sscanf_s(line, "%*s %199s %f %f", pf, 200u, &n, &gap) < 2) continue; a = n; b = gap; strncpy_s(s.text, sizeof(s.text), pf, _TRUNCATE); }
        else if (!_stricmp(op, "shotcfg")) { float x0, x1, y0, y1, dv; if (sscanf_s(line, "%*s %f %f %f %f %f", &x0, &x1, &y0, &y1, &dv) != 5) continue; _snprintf_s(s.text, sizeof(s.text), _TRUNCATE, "%.0f %.0f %.0f %.0f %.0f", x0, x1, y0, y1, dv); }
        else if (!_stricmp(op, "mask")) { unsigned long long m = 0; if (sscanf_s(line, "%*s %llx", &m) != 1) continue; s.a = 0; strncpy_s(s.text, 96, "", _TRUNCATE); _snprintf_s(s.text, sizeof(s.text), _TRUNCATE, "%llx", m); }
        else if (!_stricmp(op, "log")) { const char* t = strstr(line, "log"); if (t) { t += 3; while (*t == ' ') t++; strncpy_s(s.text, t, _TRUNCATE); size_t n = strlen(s.text); while (n && (s.text[n-1] == '\n' || s.text[n-1] == '\r')) s.text[--n] = 0; } }
        else if (_stricmp(op, "stop") && _stricmp(op, "scbones") && _stricmp(op, "scstop") && _stricmp(op, "effstop") && _stricmp(op, "jump") && _stricmp(op, "light") && _stricmp(op, "heavy") && _stricmp(op, "special") && _stricmp(op, "preload") && _stricmp(op, "hwnd") && _stricmp(op, "queuelook") && _stricmp(op, "state") && _stricmp(op, "killdriven") && _stricmp(op, "gauge2") && _stricmp(op, "report") && _stricmp(op, "front") && _stricmp(op, "fxtest") && _stricmp(op, "goto") && _stricmp(op, "acts")) { Log("script: unknown command '%s'", op); continue; }
        strncpy_s(s.op, op, _TRUNCATE); s.a = a; s.b = b; s.ms = ms;
        g_steps.push_back(s);
    }
    fclose(f);
    Log("script: %zu steps loaded", g_steps.size());
    return !g_steps.empty();
}

// ---- virtual key (script "key <DIK hex> [ms]"): the game's own DirectInput keyboard read returns this key as held. Nothing is sent to Windows or any other window; only the game's process sees it.
// The four device calls a game can use: Acquire (7), GetDeviceState (9), GetDeviceData (10), Poll (25). dinput8 has an A and a W table.
typedef HRESULT (STDMETHODCALLTYPE* DiAcqFn)(void*);
typedef HRESULT (STDMETHODCALLTYPE* DiStateFn)(void*, DWORD, void*);
typedef HRESULT (STDMETHODCALLTYPE* DiDataFn)(void*, DWORD, void*, DWORD*, DWORD);
static void** g_diVt[2] = {}; static void* g_diOrig[2][4] = {};
static const int kDiSlot[4] = { 7, 9, 10, 25 };
static volatile LONG g_vkCode = 0, g_vkPhase = 0, g_diCnt[4] = {}, g_diFail[4] = {}, g_diLastCb = 0; static volatile DWORD g_vkUntil = 0;
static volatile LONG g_mxLeft = 0, g_myLeft = 0;             // script "look <dx> <dy>": mouse counts still to be handed to the game, 40 per read
static LONG LookTake(volatile LONG* v) { const LONG n = *v; LONG k = n > 40 ? 40 : n < -40 ? -40 : n; if (k) InterlockedExchangeAdd(v, -k); return k; }
static bool VkDown() { return g_vkCode && (int)(g_vkUntil - GetTickCount()) > 0; }
static bool VkActive() { return (g_vkCode && (int)(g_vkUntil + 400 - GetTickCount()) > 0) || g_mxLeft || g_myLeft; }
// While the player is a Titan the game must not see the Scout's controls: its own code would go on locking on, shooting hooks and starting ODM attacks with them. The movement and attack keys of the Titan are read by the
// mod itself. Menu keys (Esc, Tab, Enter, M, function keys, arrows), every key release and the mouse movement (camera) pass. In menus no driven frame runs, and everything passes again.
static volatile LONG g_odmShut = 1, g_odmDrop = 0;      // script "odmkeys 0|1" (1 = shut off)
static bool OdmShut() { return g_odmShut && g_drive && GetTickCount() - g_drivenAt < 200; }
static bool KeyPass(unsigned k) { return k == 0x01 || k == 0x0F || k == 0x1C || k == 0x32 || (k >= 0x3B && k <= 0x44) || k == 0x57 || k == 0x58 || k == 0xC8 || k == 0xCB || k == 0xCD || k == 0xD0 || k == 0x38 || k == 0xB8; }
template <int I> static HRESULT STDMETHODCALLTYPE DiAcq(void* s) { InterlockedIncrement(&g_diCnt[0]); HRESULT hr = ((DiAcqFn)g_diOrig[I][0])(s); if (FAILED(hr)) { InterlockedIncrement(&g_diFail[0]); if (VkActive()) hr = S_OK; } return hr; }
template <int I> static HRESULT STDMETHODCALLTYPE DiPoll(void* s) { InterlockedIncrement(&g_diCnt[3]); HRESULT hr = ((DiAcqFn)g_diOrig[I][3])(s); if (FAILED(hr)) { InterlockedIncrement(&g_diFail[3]); if (VkActive()) hr = S_OK; } return hr; }
template <int I> static HRESULT STDMETHODCALLTYPE DiState(void* s, DWORD cb, void* p) {
    InterlockedIncrement(&g_diCnt[1]); g_diLastCb = (LONG)cb;
    HRESULT hr = ((DiStateFn)g_diOrig[I][1])(s, cb, p);
    if (FAILED(hr)) InterlockedIncrement(&g_diFail[1]);
    else if (p && OdmShut()) {
        if (cb == 256) { uint8_t* k = (uint8_t*)p; for (unsigned i = 0; i < 256; i++) if ((k[i] & 0x80) && !KeyPass(i)) { k[i] = 0; InterlockedIncrement(&g_odmDrop); } }
        else if (cb == 20 || cb == 16) { uint8_t* m = (uint8_t*)p; for (DWORD i = 12; i < cb; i++) if (m[i]) { m[i] = 0; InterlockedIncrement(&g_odmDrop); } ((LONG*)p)[2] = 0; }
    }
    if (p && (cb == 20 || cb == 16) && (g_mxLeft || g_myLeft)) { if (FAILED(hr)) { memset(p, 0, cb); hr = S_OK; } ((LONG*)p)[0] += LookTake(&g_mxLeft); ((LONG*)p)[1] += LookTake(&g_myLeft); }
    if (p && VkActive()) { if (FAILED(hr)) { memset(p, 0, cb); hr = S_OK; } if (cb == 256 && g_vkCode < 256 && VkDown()) ((uint8_t*)p)[g_vkCode & 255] = 0x80; if ((cb == 20 || cb == 16) && g_vkCode >= 256 && VkDown()) ((uint8_t*)p)[12 + (g_vkCode & 3)] = 0x80; }      // codes 100 / 101 / 102: mouse buttons
    return hr;
}
template <int I> static HRESULT STDMETHODCALLTYPE DiData(void* s, DWORD cb, void* rg, DWORD* n, DWORD fl) {
    InterlockedIncrement(&g_diCnt[2]); const DWORD cap = n ? *n : 0;
    HRESULT hr = ((DiDataFn)g_diOrig[I][2])(s, cb, rg, n, fl);
    if (FAILED(hr)) InterlockedIncrement(&g_diFail[2]);
    else if (n && rg && cb >= 16 && OdmShut()) {
        uint8_t* b = (uint8_t*)rg; DWORD o = 0;
        for (DWORD i = 0; i < *n; i++) { uint8_t* e = b + (size_t)cb * i; if ((*(DWORD*)(e + 4) & 0x80) && !KeyPass(*(DWORD*)e)) { InterlockedIncrement(&g_odmDrop); continue; } if (o != i) memmove(b + (size_t)cb * o, e, cb); o++; }
        *n = o;
    }
    if (VkActive() && g_vkCode < 256 && n && rg && cap && cb >= 16) {
        if (FAILED(hr)) { *n = 0; hr = S_OK; }
        const LONG ph = g_vkPhase;
        if (*n < cap && ((ph == 0 && VkDown()) || (ph == 1 && !VkDown()))) {
            uint8_t* e = (uint8_t*)rg + (size_t)cb * *n; memset(e, 0, cb);
            *(DWORD*)e = (DWORD)g_vkCode; *(DWORD*)(e + 4) = ph == 0 ? 0x80 : 0; *(DWORD*)(e + 8) = GetTickCount(); *(DWORD*)(e + 12) = 1;
            (*n)++; InterlockedIncrement(&g_vkPhase);
        }
    }
    return hr;
}
#include "release.inc"
static bool InstallDi() {
    if (g_diVt[0] || g_diVt[1]) return true;
    HMODULE m = RealDinput(); if (!m) { Log("key: dinput8.dll is not loaded"); return false; }
    typedef HRESULT (WINAPI* Create)(HINSTANCE, DWORD, const GUID&, void**, void*);
    Create cr = (Create)GetProcAddress(m, "DirectInput8Create"); if (!cr) return false;
    static const GUID iid[2] = { { 0xBF798030, 0x483A, 0x4DA2, { 0xAA, 0x99, 0x5D, 0x64, 0xED, 0x36, 0x97, 0x00 } }, { 0xBF798031, 0x483A, 0x4DA2, { 0xAA, 0x99, 0x5D, 0x64, 0xED, 0x36, 0x97, 0x00 } } };
    static const GUID kbd = { 0x6F1D2B61, 0xD5A0, 0x11CF, { 0xBF, 0xC7, 0x44, 0x45, 0x53, 0x54, 0x00, 0x00 } };
    void* rep[2][4] = { { (void*)&DiAcq<0>, (void*)&DiState<0>, (void*)&DiData<0>, (void*)&DiPoll<0> }, { (void*)&DiAcq<1>, (void*)&DiState<1>, (void*)&DiData<1>, (void*)&DiPoll<1> } };
    typedef ULONG (STDMETHODCALLTYPE* Rel)(void*);
    for (int i = 0; i < 2; i++) {
        void* di = nullptr; if (FAILED(cr(GetModuleHandleA(nullptr), 0x0800, iid[i], &di, nullptr)) || !di) continue;
        void* dev = nullptr; typedef HRESULT (STDMETHODCALLTYPE* CreateDev)(void*, const GUID&, void**, void*);
        if (SUCCEEDED((*(CreateDev**)di)[3](di, kbd, &dev, nullptr)) && dev) {
            void** vt = *(void***)dev;
            if (!(i == 1 && vt == g_diVt[0])) {
                for (int k = 0; k < 4; k++) g_diOrig[i][k] = vt[kDiSlot[k]];
                g_diVt[i] = vt; DWORD old = 0;
                if (VirtualProtect(vt, 32 * 8, PAGE_READWRITE, &old)) { for (int k = 0; k < 4; k++) vt[kDiSlot[k]] = rep[i][k]; VirtualProtect(vt, 32 * 8, old, &old); }
            }
            (*(Rel**)dev)[2](dev);
        }
        (*(Rel**)di)[2](di);
    }
    Log("key: DirectInput device tables hooked (A %p, W %p)", (void*)g_diVt[0], (void*)g_diVt[1]);
    return true;
}
static void RemoveDi() {
    for (int i = 0; i < 2; i++) if (g_diVt[i]) { DWORD old = 0; void** vt = g_diVt[i]; if (VirtualProtect(vt, 32 * 8, PAGE_READWRITE, &old)) { for (int k = 0; k < 4; k++) vt[kDiSlot[k]] = g_diOrig[i][k]; VirtualProtect(vt, 32 * 8, old, &old); } g_diVt[i] = nullptr; }
}
static void VirtualKey(unsigned dik, DWORD ms) {
    if (!InstallDi()) return;
    Log("key: DIK 0x%02x for %lu ms (device calls so far: acquire %ld/%ld failed, state %ld/%ld last size %ld, data %ld/%ld, poll %ld/%ld)", dik, ms, g_diCnt[0], g_diFail[0], g_diCnt[1], g_diFail[1], g_diLastCb, g_diCnt[2], g_diFail[2], g_diCnt[3], g_diFail[3]);
    g_vkPhase = 0; g_vkUntil = GetTickCount() + ms; g_vkCode = (LONG)dik;
}

static void ScriptTp(float x, float y, float z) {
    std::vector<Char> v = Collect();
    const Char* p = FindPlayer(v);
    if (g_transformed && g_driveChar) { MoveCharTo(g_driveChar, x, y, z); Log("tp: the form is now at (%.0f, %.0f, %.0f)", x, y, z); return; }
    if (p) { MoveCharTo(p->b, x, y, z); Log("tp: the Scout is now at (%.0f, %.0f, %.0f)", x, y, z); } else Log("tp: no player found");
}

// script "goto": the driven form is put a few metres short of the nearest living Titan (tests only: fighting a mission through without walking there)
static void ScriptGoto(float shortCm) {
    if (!g_transformed || !g_driveChar) { Log("goto: not transformed"); return; }
    std::vector<Char> v = Collect(); const float* me = (const float*)(g_driveChar + 0x60); const Char* best = nullptr;
    for (const Char& c : v) if (Movable(c) && c.b != g_driveChar && c.b != g_playerChar && (!best || Flat(c.pos, me) < Flat(best->pos, me))) best = &c;
    if (!best) { Log("goto: no living Titan found"); return; }
    const float d = Flat(best->pos, me), gap = shortCm > 0.f ? shortCm : 700.f; if (d <= gap) { Log("goto: already %.0f m from %p", d / 100.f, best->b); return; }
    const float k = (d - gap) / d; MoveCharTo(g_driveChar, me[0] + (best->pos[0] - me[0]) * k, (std::max)(me[1], best->pos[1]), me[2] + (best->pos[2] - me[2]) * k);
    Log("goto: Titan %p was %.0f m away", best->b, d / 100.f);
}
static uint8_t* TestWho() { if (g_transformed && g_tfEren) return g_tfEren; std::vector<Char> v = Collect(); const Char* p = FindPlayer(v); return p ? p->b : g_playerChar; }
static void BeginStep(const Step& s) {
    g_stepEnd = GetTickCount();
    if (!_stricmp(s.op, "wait")) { g_scrMove = 0; g_stepEnd += s.ms; }
    else if (!_stricmp(s.op, "move")) { g_scrDeg = s.a; g_scrRun = s.b != 0.f; g_scrMove = 1; g_stepEnd += s.ms; }
    else if (!_stricmp(s.op, "stop")) { g_scrMove = 0; }
    else if (!_stricmp(s.op, "native")) { g_native = (LONG)s.a; g_nativeBad = 0; InterlockedExchange(&g_preloadOk, 0); Log("own motion banks: %s", g_native ? "ON" : "OFF (ordinary Titan set)"); }
    else if (!_stricmp(s.op, "preload")) { if (!g_transformed) AsyncPreloadTest(); }
    else if (!_stricmp(s.op, "drive")) { if (s.a != 0.f) { if (!g_drive) DriveOn(); } else if (g_drive) DriveOff(); }
    else if (!_stricmp(s.op, "feet")) { const LONG n = (LONG)s.a; if (n > 0 && n <= 20000 && !g_feetCap) { delete[] g_feet; g_feet = new float[(size_t)n * kFeetCols](); g_feetN = 0; InterlockedExchange(&g_feetCap, n); } }
    else if (!_stricmp(s.op, "hull")) { if (s.a < -0.5f) g_hullAdd ^= 1ll << (int)(0.5f - s.a); else g_hullMode = (LONG)s.a; Log("hull: mode %ld, instead of layer 24: %llx", g_hullMode, (unsigned long long)g_hullAdd); }
    else if (!_stricmp(s.op, "steps")) { if (s.a > 0.5f) StepRecOn((int)s.a); else StepRecOff(); }
    else if (!_stricmp(s.op, "walls")) { g_wallsOff = s.a < 0.5f ? 1 : 0; Log("barriers: %s (%ld looks left out so far)", g_wallsOff ? "off for the player" : "as the game has them", g_wall ? g_wall->n : 0L); }
    else if (!_stricmp(s.op, "creep")) { g_creepOff = !s.a; Log("crawl through scenery: %s (%ld frames without it so far)", g_creepOff ? "off" : "as the game has it", g_creepN); }
    else if (!_stricmp(s.op, "root")) { g_rootOn = (LONG)s.a; Log("root motion: %s (%ld frames corrected so far)", g_rootOn ? "follows the drawn figure" : "as the game has it", g_rootN); }
    else if (!_stricmp(s.op, "hudid")) { g_hudTest = (LONG)s.a; }
    else if (!_stricmp(s.op, "rate")) { g_rateOn = (LONG)s.a; Log("clip speed: %s", g_rateOn ? "the real rate is held" : "as the game makes it"); }
    else if (!_stricmp(s.op, "carry")) { g_carryOn = (LONG)s.a; Log("carried speed: %s", g_carryOn ? "kept" : "the game's own"); }
    else if (!_stricmp(s.op, "odmkeys")) { g_odmShut = (LONG)s.a; Log("the Scout's keys are %s while transformed (%ld inputs held back so far)", g_odmShut ? "shut off" : "live", g_odmDrop); }
    else if (!_stricmp(s.op, "keepalive")) SetKeepAlive(s.a != 0.f);
    else if (!_stricmp(s.op, "hwnd")) { if (!g_gameWnd || !IsWindow(g_gameWnd)) { g_gameWnd = nullptr; EnumWindows(EnumWnd, 0); } Log("game window handle: 0x%llx", (unsigned long long)(uintptr_t)g_gameWnd); }
    else if (!_stricmp(s.op, "freeze")) { g_timeOn = s.a == 0.f; Log("impact freeze: %s (%ld frames set right so far)", g_timeOn ? "off while transformed" : "the game's own", g_timeN); }
    else if (!_stricmp(s.op, "tempo")) { g_tempo = s.a; Log("tempo: %.2f of the speed-ups", s.a); } else if (!_stricmp(s.op, "trace")) { const LONG n = (LONG)s.a; if (n > 0 && n <= 200000 && !g_traceCap) { delete[] g_trace; g_trace = new TraceRow[n](); g_traceN = 0; InterlockedExchange(&g_traceCap, n); } } else if (!_stricmp(s.op, "govern")) { g_govOn = (LONG)s.a; } else if (!_stricmp(s.op, "nogo")) { if (g_zoneSlot) *g_zoneSlot = s.a != 0.f ? 0 : 1; Log("no-go zones of the map: %s", s.a != 0.f ? "ON (the game's own rule)" : "off"); }
    else if (!_stricmp(s.op, "pure")) { g_pure = (LONG)s.a; } else if (!_stricmp(s.op, "scoutsleep")) { g_scoutSleep = (LONG)s.a; if (!g_scoutSleep) WakeScout(); } else if (!_stricmp(s.op, "hudhide")) g_hudHide = (LONG)s.a; else if (!_stricmp(s.op, "census")) g_probeReq = s.a > 1.5f ? 2 : 1;
    else if (!_stricmp(s.op, "layeroff")) { const int l = (int)s.a; if (g_layerMaskP) { if (l < 0) *g_layerMaskP = -1; else if (l < 62) *g_layerMaskP &= ~(1ll << l); Log("world queries: layer mask %016llx", (unsigned long long)*g_layerMaskP); } } else if (!_stricmp(s.op, "stepturn")) { g_stepTurn = s.a; } else if (!_stricmp(s.op, "assist")) { g_assistDeg = s.a; } else if (!_stricmp(s.op, "jumpmode")) { g_jumpMode = (LONG)s.a; } else if (!_stricmp(s.op, "jumplog")) { g_jumpLog = (LONG)s.a; }
    else if (!_stricmp(s.op, "jump")) g_scrJump = 1;
    else if (!_stricmp(s.op, "turnspeed")) { g_turnDeg = s.a; Log("turn speed %.0f deg/s", s.a); }
    else if (!_stricmp(s.op, "hold")) { g_holdVal = s.b; g_holdOff = (LONG)s.a; Log("hold: +%lx = %.2f", (long)g_holdOff, s.b); }
    else if (!_stricmp(s.op, "camdump")) { g_camDump = 1; }
    else if (!_stricmp(s.op, "camclip")) { g_camClip = s.a; Log("camera near clip share: %.2f", s.a); }
    else if (!_stricmp(s.op, "hidescout")) { g_hideModels = (LONG)s.a; if (!g_hideModels) ShowScout(); Log("hide the Scout's models: %s", g_hideModels ? "ON" : "OFF"); }
    else if (!_stricmp(s.op, "shut")) { g_shutOn = (LONG)s.a; Log("close the AI transitions while driving: %s", g_shutOn ? "ON" : "OFF"); }
    else if (!_stricmp(s.op, "boost")) { g_boostCmS = (LONG)s.a; Log("run boost: %ld cm/s", (long)g_boostCmS); }
    else if (!_stricmp(s.op, "hop")) { g_hopFar = (LONG)s.a; Log("hop distance: %ld cm", (long)g_hopFar); }
    else if (!_stricmp(s.op, "lift")) { g_trailLiftCm = (LONG)s.a; Log("trail lift: %ld cm", (long)g_trailLiftCm); }
    else if (!_stricmp(s.op, "force")) { unsigned long long x = 0; sscanf_s(s.text, "%llx", &x); g_forceT = x; }
    else if (!_stricmp(s.op, "shotburst")) { strncpy_s(g_shotPrefix, sizeof(g_shotPrefix), s.text, _TRUNCATE); g_shotIdx = 0; g_shotGapMs = (LONG)s.b; g_shotNext = 0; g_shotLeft = (LONG)s.a; Log("shot: burst of %ld frames every %ld ms -> %s_NNNN.bmp", (long)s.a, (long)s.b, g_shotPrefix); }
    else if (!_stricmp(s.op, "shotcfg")) { float x0, x1, y0, y1, dv; sscanf_s(s.text, "%f %f %f %f %f", &x0, &x1, &y0, &y1, &dv); g_shotX0 = (LONG)x0; g_shotX1 = (LONG)x1; g_shotY0 = (LONG)y0; g_shotY1 = (LONG)y1; g_shotDiv = (LONG)dv; }
    else if (!_stricmp(s.op, "strike")) { g_strikeMs = (LONG)s.a; Log("strike wind-up: %ld ms", (long)g_strikeMs); }
    else if (!_stricmp(s.op, "fxdump")) { g_fxDump = s.a != 0.f; Log("effect frame dump: %s", g_fxDump ? "ON" : "OFF"); }
    else if (!_stricmp(s.op, "cues")) { g_cues = s.a != 0.f; Log("cues (beeps): %s", g_cues ? "ON" : "OFF"); }
    else if (!_stricmp(s.op, "watch")) { g_watch = s.a != 0.f; g_watchLines = 0; Log("attack recorder: %s", g_watch ? "ON" : "OFF"); }
    else if (!_stricmp(s.op, "passive")) { g_passive = s.a != 0.f; Log("passive Erens: %s", g_passive ? "ON" : "OFF"); }
    else if (!_stricmp(s.op, "protect")) { g_protect = s.a != 0.f; Log("protected Scout: %s", g_protect ? "ON" : "OFF"); }
    else if (!_stricmp(s.op, "pflag") || !_stricmp(s.op, "flagbits")) {
        unsigned long long m = 2; if (!_stricmp(s.op, "flagbits")) sscanf_s(s.text, "%llx", &m);
        __try {
            uint8_t* e = g_driveChar;
            if (!e) Log("%s: no driven Eren (use drive on first)", s.op);
            else { uint64_t* fl = (uint64_t*)(e + 0x90); const uint64_t before = *fl; if (s.a != 0.f) *fl |= m; else *fl &= ~m; Log("%s: char flags %llx -> %llx", s.op, (unsigned long long)before, (unsigned long long)*fl); }
        } __except (EXCEPTION_EXECUTE_HANDLER) { Log("%s: unreadable", s.op); }
    }
    else if (!_stricmp(s.op, "clear")) { g_driveClear = s.a != 0.f; Log("drive: per-frame target clear %s", g_driveClear ? "ON" : "OFF"); }
    else if (!_stricmp(s.op, "mode")) { g_driveMode = (LONG)s.a; Log("drive mode byte now %ld", g_driveMode); }
    else if (!_stricmp(s.op, "bset")) { unsigned long long m = 0; sscanf_s(s.text, "%llx", &m); g_driveSet = m; Log("drive set-bits now %llx", m); }
    else if (!_stricmp(s.op, "shifter")) SelectShifter(s.text);
    else if (!_stricmp(s.op, "tp")) ScriptTp(s.a, s.b, (float)s.ms);
    else if (!_stricmp(s.op, "goto")) ScriptGoto(s.a);
    else if (!_stricmp(s.op, "park")) { g_parkBack = (LONG)s.a; Log("parked Scout: %ld cm behind the Titan", (long)g_parkBack); }
    else if (!_stricmp(s.op, "atkanim")) { unsigned long v = 0; sscanf_s(s.text, "%lu", &v); g_atkForce = (LONG)v; Log("every blow now plays state %lu (0 = the form's own list)", v); }
    else if (!_stricmp(s.op, "light")) g_scrKey = 1; else if (!_stricmp(s.op, "heavy")) g_scrKey = -2; else if (!_stricmp(s.op, "special")) g_scrKey = -3; else if (!_stricmp(s.op, "ability")) g_scrKey = (LONG)s.a;
    else if (!_stricmp(s.op, "panel")) { g_panelOn = (LONG)s.a; }
    else if (!_stricmp(s.op, "strikes")) { g_strikeOn = (LONG)s.a; Log("mod-side strikes: %s", g_strikeOn ? "ON" : "off (the game's own hit detection only)"); }
    else if (!_stricmp(s.op, "look")) { if (InstallDi()) { g_mxLeft = (LONG)s.a; g_myLeft = (LONG)s.b; } }
    else if (!_stricmp(s.op, "eff")) {                        // eff <number> <right m> <up m> <forward m> [size] [life ms]: in front of the camera, measured from the player's character
        float id = 0, x = 0, y = 0, z = 8, m = 1, life = 4000; sscanf_s(s.text, "%f %f %f %f %f %f", &id, &x, &y, &z, &m, &life); uint8_t* c = TestWho(); float p[3];
        if (c && ReadPos(c, p)) EffAsk((int)id, p[0] + (g_camRight[0] * x + g_camFwd[0] * z) * 100.f, p[1] + y * 100.f, p[2] + (g_camRight[1] * x + g_camFwd[1] * z) * 100.f, 0.f, m, 0, (DWORD)life);
    }
    else if (!_stricmp(s.op, "effneed")) { int a = 0, b = 0; sscanf_s(s.text, "%d %d", &a, &b); if (b <= a) b = a + 1; g_effNeedB = b; InterlockedExchange(&g_effNeedA, a); }
    else if (!_stricmp(s.op, "snd")) {                        // snd <number in hex> [forward m]: one of the game's own sounds in front of the player
        unsigned h = 0; float z = 5.f, vol = 1.f, pit = 0.f, p[3]; sscanf_s(s.text, "%x %f %f %f", &h, &z, &vol, &pit); uint8_t* c = TestWho(); if (c && ReadPos(c, p)) SndAsk(h, p[0] + g_camFwd[0] * z * 100.f, p[1] + 150.f, p[2] + g_camFwd[1] * z * 100.f, 0, vol, pit);
    }
    else if (kDevTools && !_stricmp(s.op, "hang")) InterlockedExchange(&g_hangTest, (LONG)(std::min)(20000.f, (std::max)(0.f, s.a)));      // tests the freeze recorder (hang.inc)
    else if (!_stricmp(s.op, "ears")) { g_earK = s.a < 0.f ? -1.f : (std::min)(1.f, s.a / 100.f); Log("ears: %.2f", g_earK); }      // ears <percent from head to camera>, -1 = the game's own
    else if (!_stricmp(s.op, "sndbank")) { int a = -1; sscanf_s(s.text, "%d", &a); SndBank(a); }
    else if (!_stricmp(s.op, "effscan")) { int a = 0, b = 1500; sscanf_s(s.text, "%d %d", &a, &b); g_effScanB = b; InterlockedExchange(&g_effScanA, a); }
    else if (!_stricmp(s.op, "effstop")) InterlockedExchange(&g_effStopAll, 1);
    else if (!_stricmp(s.op, "dmg")) {                        // dmg <number> [forward m] [up m] [big 0|1]: one of the game's own damage numbers, in front of the player
        float v = 100, z = 10.f, y = 2.f, bg = 1, p[3]; sscanf_s(s.text, "%f %f %f %f", &v, &z, &y, &bg); uint8_t* c = TestWho(); if (c && ReadPos(c, p)) { p[0] += g_camFwd[0] * z * 100.f; p[1] += y * 100.f; p[2] += g_camFwd[1] * z * 100.f; DmgShow(p, (uint32_t)v, bg > 0.5f); Log("dmg: asked for %.0f", v); }
    }
    else if (!_strnicmp(s.op, "sc", 2) && strlen(s.op) >= 6 && _stricmp(s.op, "script") && _strnicmp(s.op, "scout", 5)) ScCmd(s.op, s.text);
    else if (!_stricmp(s.op, "scene")) { g_sceneOn = s.a != 0.f; Log("camera scene: %s", g_sceneOn ? "on" : "off"); }
    else if (!_stricmp(s.op, "queuelook")) g_scLook = 1;
    else if (!_stricmp(s.op, "bite")) { unsigned id = 0; int ms = 620; float st = -1.f; sscanf_s(s.text, "%u %d %f", &id, &ms, &st); g_biteState = (LONG)id; g_biteAt = ms; g_biteFrom = st; Log("bite: state %u, %d ms, from %.2f s", id, ms, st); }
    else if (!_stricmp(s.op, "arm")) ArmScript((int)s.a); else if (!_stricmp(s.op, "bitehand")) g_armSide = s.a != 0.f; else if (!_stricmp(s.op, "bitehide")) g_armHide = s.a != 0.f; else if (!_stricmp(s.op, "armfix")) g_armFix = s.a;
    else if (!_stricmp(s.op, "mouth")) { float x = 0, y = 1.5f, z = 10.5f; if (sscanf_s(s.text, "%f %f %f", &x, &y, &z) == 3) { g_mouth[0] = x; g_mouth[1] = y; g_mouth[2] = z; } }
    else if (!_stricmp(s.op, "thumb")) g_thumb = s.a != 0.f;
    else if (!_stricmp(s.op, "acts")) ActsDump(g_winGroup, (uint32_t)strtoul(s.text, nullptr, 10));
    else if (!_stricmp(s.op, "mute")) MuteNow((uint16_t)strtoul(s.text, nullptr, 16));
    else if (!_stricmp(s.op, "facecam")) FaceCam(s.a != 0.f);      // the close camera of the first stage, for at most 14 s
    else if (!_stricmp(s.op, "cmdlog")) g_cmdLog = s.a != 0.f;
    else if (!_stricmp(s.op, "roar")) { g_roarOn = s.a != 0.f; Log("roar: %s", g_roarOn ? "he roars by himself when he has come" : "only on the key"); }
    else if (!_stricmp(s.op, "blur")) { g_blurKeep = s.a != 0.f; Log("blur: %s; the game asked for %.3f last, %ld pictures", g_blurKeep ? "left as the game wants it" : "off while a Titan", g_blur ? g_blur->seen : -1.f, g_blur ? g_blur->n : 0); }
    else if (!_stricmp(s.op, "mission")) { InterlockedExchange(&g_missionReq, (LONG)s.a); Log("mission: %ld queued", (long)s.a); }
    else if (!_stricmp(s.op, "padsim")) SimOn(s.a != 0.f);
    else if (!_stricmp(s.op, "pad")) { unsigned k = 0; sscanf_s(s.text, "%x", &k); g_simB = k; g_simBEnd = GetTickCount() + (DWORD)s.b; g_stepEnd += (DWORD)s.b + 60; }
    else if (!_stricmp(s.op, "padstick")) { g_simX = s.a; g_simY = s.b; g_simSEnd = GetTickCount() + s.ms; }
    else if (!_stricmp(s.op, "key")) { unsigned k = 0; sscanf_s(s.text, "%x", &k); VirtualKey(k, (DWORD)s.b); g_stepEnd += (DWORD)s.b + 60; }
    else if (!_stricmp(s.op, "abitson")) { g_atkBitsOn = s.a != 0.f; Log("attack bits %s", g_atkBitsOn ? "ON" : "off"); }
    else if (!_stricmp(s.op, "atkrange")) { g_atkRange = (LONG)s.a; Log("attack range now %ld cm", (long)g_atkRange); }
    else if (!_stricmp(s.op, "abits")) { unsigned long long x = 0, y = 0, z = 0; sscanf_s(s.text, "%llx %llx %llx", &x, &y, &z); g_atkB0 = x; g_atkB1 = y; g_atkB2 = z; Log("attack bits now %llx %llx %llx", x, y, z); }
    else if (!_stricmp(s.op, "mask")) { unsigned long long m = 0; sscanf_s(s.text, "%llx", &m); g_driveMask = m; Log("drive mask now %llx", m); }
    else if (!_stricmp(s.op, "attack")) { g_scrAttack = s.a != 0.f; Log("attack key (script) %s", g_scrAttack ? "DOWN" : "UP"); }
    else if (!_stricmp(s.op, "hp")) { g_hpOn = s.a != 0.f; Log("hp: %s", g_hpOn ? "damage counts" : "the form cannot be hurt"); }
    else if (!_stricmp(s.op, "armor")) { g_hpArmor = (std::min)(50.f, (std::max)(0.2f, s.a)); Log("hp: toughness %.1f", g_hpArmor); }
    else if (!_stricmp(s.op, "regen")) { g_hpRegen = (std::min)(0.2f, (std::max)(0.f, s.a / 100.f)); Log("hp: healing %.1f %% a second", g_hpRegen * 100.f); }
    else if (!_stricmp(s.op, "cooldown")) { g_cdSec = (LONG)(std::min)(120.f, (std::max)(0.f, s.a)); g_cdUntil = 0; Log("cooldown: %ld s between transformations", (long)g_cdSec); }
    else if (!_stricmp(s.op, "god")) { g_erenGod = s.a != 0.f; Log("Eren god mode %s", g_erenGod ? "ON" : "OFF"); }
    else if (!_stricmp(s.op, "transform")) { if (s.a != 0.f) TransformOn(); else TransformOff(); }
    else if (!_stricmp(s.op, "autopreload")) { g_autoPreload = s.a != 0.f; Log("auto preload: %s", g_autoPreload ? "ON" : "OFF"); }
    else if (!_stricmp(s.op, "hide")) { InterlockedExchange(&g_hideDepth, (LONG)s.a); g_hideDefault = (LONG)s.a; Log("hidden-Scout depth now %.0f cm", s.a); }
    else if (!_stricmp(s.op, "nuke")) { int m = 250; sscanf_s(s.text, "%d", &m); g_nukeM = m < 0 ? 0 : m > 600 ? 600 : m; Log("nuke: pressure wave %ld m (0 = no explosion)", g_nukeM); }
    else if (!_stricmp(s.op, "killdriven")) { uint8_t* e = g_driveChar ? g_driveChar : g_tfEren; Log("kill %p: %s", e, e && KillChar(e) ? "done" : "failed"); }
    else if (!_stricmp(s.op, "corpse")) { float a = 1, b = 4500, c = 6000, d = 0; sscanf_s(s.text, "%f %f %f %f", &a, &b, &c, &d); g_corpseOn = (LONG)a; g_corpseLie = (LONG)b; g_corpseFade = (LONG)c; g_corpsePick = (LONG)d; Log("body: stays %ld, lies %ld ms, fades %ld ms, clip %ld", g_corpseOn, g_corpseLie, g_corpseFade, g_corpsePick); }
    else if (!_stricmp(s.op, "despawn")) { unsigned long long ad = 0; sscanf_s(s.text, "%llx", &ad); Log("despawn %llx requested", ad); if (ad) RequestDespawn((void*)ad); }
    else if (!_stricmp(s.op, "killat")) { unsigned long long ad = 0; sscanf_s(s.text, "%llx", &ad); Log("kill %llx: %s", ad, ad && Slay((uint8_t*)ad) ? "done" : "failed"); }
    else if (!_stricmp(s.op, "gauge")) {                  // gauge <flag byte> <value>: sets a life-gauge entry of the newest Eren (test aid for finding what makes a Titan die)
        uint8_t* e = g_driveChar ? g_driveChar : (g_tfEren ? g_tfEren : g_spawned);
        { unsigned long long ad = 0; sscanf_s(s.text, "%llx", &ad); if (ad) e = (uint8_t*)ad; }
        __try {
            uint8_t* g = e ? *(uint8_t**)(*(uint8_t**)(e + 0xb00) + 0x360) : nullptr;
            bool done = false;
            if (g) for (int i = 0; i < 10; i++) if (*(g + 0x1ce8 + i * 0x2c) == (uint8_t)s.a) { Log("gauge %d of %p: %.1f -> %.1f", (int)s.a, e, *(float*)(g + 0x1cc0 + i * 0x2c), s.b); *(float*)(g + 0x1cc0 + i * 0x2c) = s.b; done = true; break; }
            if (!done) Log("gauge %d: not found", (int)s.a);
        } __except (EXCEPTION_EXECUTE_HANDLER) { Log("gauge: unreadable"); }
    }
    else if (!_stricmp(s.op, "front")) BringToFront();
    else if (!_stricmp(s.op, "topmost")) SetTopmost(s.a != 0.f);
    else if (!_stricmp(s.op, "state")) LogState("script");
    else if (!_stricmp(s.op, "report")) Report();
    else if (!_stricmp(s.op, "log")) Log("script: %s", s.text);
}

static void StartScript() {
    if (!LoadScript()) return;
    g_scriptRun = true; g_stepIdx = 0; g_scrOn = 1;
    BeginStep(g_steps[0]);
    Log("script: running");
}

static void TickScript() {
    static bool g_keysHere = false; if (!g_scriptRun) return;
    if (GameHasFocus()) for (int k : { LayoutVk('W'), LayoutVk('A'), LayoutVk('S'), LayoutVk('D'), (int)VK_SPACE, g_keyTf, g_keyNx, (int)VK_LBUTTON, (int)VK_RBUTTON }) if (GetAsyncKeyState(k) & 0x8000) g_keysHere = true;
    if (!g_padSim && PadDown()) g_keysHere = true;
    if (g_keysHere) { g_keysHere = false;
        g_scriptRun = false; g_scrOn = 0; g_scrMove = 0; g_atkForce = 0; g_tempo = 1.f; g_scrAttack = 0; if (g_layerMaskP) *g_layerMaskP = -1; Log("script: stopped, the player is at the keys (all test settings back to normal)"); return;      // a test script never takes the controls away from the player
    }
    if ((LONG)(GetTickCount() - g_stepEnd) < 0) return;
    for (;;) {
        g_stepIdx++;
        if (g_stepIdx >= g_steps.size()) { g_scriptRun = false; g_scrOn = 0; g_scrMove = 0; Log("script: finished"); return; }
        BeginStep(g_steps[g_stepIdx]);
        if ((LONG)(GetTickCount() - g_stepEnd) < 0) return;     // a timed step now runs
    }
}

// ---------------------------------------------------------------- worker

static bool GameHasFocus() {
    DWORD pid = 0;
    GetWindowThreadProcessId(GetForegroundWindow(), &pid);
    return pid == GetCurrentProcessId();
}

// True when the hook sites still hold the game's original code (no other copy of this mod is hooked in).
static bool HookSitesOriginal() {
    for (uintptr_t rva : kRvaSites) {
        const uint8_t* s = (const uint8_t*)(g_base + rva);
        int32_t rel; memcpy(&rel, s + 1, 4);
        if (s[0] != 0xE9 || (uintptr_t)(s + 5) + rel != g_base + kRvaUpdate) return false;
    }
    return InputSiteOriginal();
}

// ---------------------------------------------------------------- settings (NOTES 61): TitanShift.ini in the data folder; written with its defaults at the first start, read once when the mod starts
static int KeyFromName(const char* s, int def, char* name) {
    while (*s == ' ') s++; if ((s[0] == 'F' || s[0] == 'f') && s[1] >= '1' && s[1] <= '9') { const int n = atoi(s + 1); if (n >= 1 && n <= 12) { _snprintf_s(name, 8, _TRUNCATE, "F%d", n); return VK_F1 + n - 1; } } return def;
}
static void SettingsLoad() {
    char ini[MAX_PATH + 40]; strcpy_s(ini, DataPath("TitanShift.ini"));
    if (GetFileAttributesA(ini) == INVALID_FILE_ATTRIBUTES) {
        static const char* text =
            "; Titan Shift settings. 1 = on, 0 = off. Delete this file to get the defaults back. A change counts from the next start of the game.\r\n[TitanShift]\r\n"
            "; Keys (F1 to F12)\r\nKeyTransform=F10\r\nKeyNext=F11\r\n"
            "; Form: the Titan you picked last. The mod writes this line itself whenever you pick another one (next-form key); delete the line to start as the Attack Titan again.\r\n"
            "; Combat. DamageMultiplier: how much health your blows take off a Titan (1 = 100 %, 0.5 = 50 %, 2 = 200 %). StunMultiplier: how fast your blows break a Titan's posture (same scale).\r\n"
            "; A Titan whose posture is broken goes down to any blow; so does one whose health is used up (the Colossal Titan's blows are strong enough to do that at once).\r\nDamageMultiplier=1\r\nStunMultiplier=1\r\n"
            "; Ears=1: while you are a Titan you hear from your camera instead of from your Scout's feet (the sound no longer cuts out or goes quiet). 0 = the game's own ears\r\nEars=1\r\n"
            "; Titan health: Titans really hurt the form you play. At 0 it gives out and you are the Scout again. With 0 the form cannot be hurt.\r\nHealth=1\r\n"
            "; How much tougher the form is than the game's own numbers: 1 = the game's own damage, 4 = a quarter of it\r\nToughness=4\r\n"
            "; Health back per second (percent of full) after 6 seconds without a hit; 0 = none\r\nRegen=1.2\r\n"
            "; Seconds before you can transform again after changing back; 0 = no wait\r\nCooldown=8\r\n"
            "; How long the Attack Titan's Berserk move lasts, in seconds\r\nBerserkSeconds=25\r\n"
            "; What is shown\r\nPanel=1\r\nDamageNumbers=1\r\n"
            "; What happens (ArrivalRoar: he roars by himself when he has come, with the black bars; 0 = you can move at once.\r\n; CameraShake=0: no shaking at all. StepShake=1: the picture also shakes at every step you take)\r\nHandBite=1\r\nCameraScene=1\r\nArrivalRoar=0\r\nCameraShake=1\r\nStepShake=0\r\nBodyStays=1\r\n"
            "; PlainTransform=1: a plain transformation without lightning, blast or bite - try it if the game freezes or closes when you transform\r\nPlainTransform=0\r\n";
        FILE* f = nullptr; if (!fopen_s(&f, ini, "wb") && f) { fputs(text, f); fclose(f); Log("settings: wrote %s with the defaults", ini); }
    }
    auto I = [&](const char* k, int d) { return (int)GetPrivateProfileIntA("TitanShift", k, d, ini); };
    auto F = [&](const char* k, float d) { char b[32] = ""; GetPrivateProfileStringA("TitanShift", k, "", b, sizeof(b), ini); return b[0] ? (float)atof(b) : d; };
    auto S = [&](const char* k, const char* d, char* o) { char b[32] = ""; GetPrivateProfileStringA("TitanShift", k, d, b, sizeof(b), ini); strcpy_s(o, 32, b); return o; };
    char kb[32];
    g_keyTf = KeyFromName(S("KeyTransform", "F10", kb), VK_F10, g_keyTfN); g_keyNx = KeyFromName(S("KeyNext", "F11", kb), VK_F11, g_keyNxN); if (g_keyNx == g_keyTf) { g_keyTf = VK_F10; g_keyNx = VK_F11; strcpy_s(g_keyTfN, "F10"); strcpy_s(g_keyNxN, "F11"); }
    g_hpOn = I("Health", 1) != 0; g_hpArmor = (std::min)(50.f, (std::max)(0.2f, F("Toughness", 4.f))); g_hpRegen = (std::min)(0.2f, (std::max)(0.f, F("Regen", 1.2f) / 100.f)); g_cdSec = (std::min)(120, (std::max)(0, I("Cooldown", 8))); g_bSec = (std::min)(120, (std::max)(5, I("BerserkSeconds", 25)));
    g_panelOn = I("Panel", 1) != 0; g_dmgOn = I("DamageNumbers", 1) != 0;
    g_thumb = I("HandBite", 1) != 0; g_sceneOn = I("CameraScene", 1) != 0; g_roarOn = I("ArrivalRoar", 0) != 0; g_shakeOn = I("CameraShake", 1) != 0; g_stepShake = I("StepShake", 0) != 0; g_corpseOn = I("BodyStays", 1) != 0; g_plain = I("PlainTransform", 0) != 0;
    {   char tmp[8] = ""; GetPrivateProfileStringA("TitanShift", "AttackReach", "", tmp, sizeof(tmp), ini);          // an ini from an older version: the new keys are added with their defaults and a line of explanation
        if (!tmp[0]) {
            static const char* more = "\r\n; Added in 1.1.1. AttackReach: how far your blows reach, in percent (100 = as before, 60 = shorter).\r\n; PanelSize: the size of the key list and of the name card, in percent (100 = as before, 130 = bigger).\r\nAttackReach=100\r\nPanelSize=100\r\n";
            FILE* f = nullptr; if (!fopen_s(&f, ini, "ab") && f) { fputs(more, f); fclose(f); Log("settings: added AttackReach and PanelSize to %s", ini); }
        } }
    {   char tmp[8] = ""; GetPrivateProfileStringA("TitanShift", "BlowsToKill", "", tmp, sizeof(tmp), ini);          // the blows-to-kill system is gone (health and posture, DamageMultiplier / StunMultiplier): its key must not stay behind
        if (tmp[0]) { WritePrivateProfileStringA("TitanShift", "BlowsToKill", nullptr, ini); Log("settings: BlowsToKill removed from %s (it no longer exists: see DamageMultiplier and StunMultiplier)", ini); } }
    {   char tmp[8] = ""; GetPrivateProfileStringA("TitanShift", "DamageMultiplier", "", tmp, sizeof(tmp), ini);
        if (!tmp[0]) {
            static const char* more = "\r\n; Combat (replaces BlowsToKill). DamageMultiplier: how much health your blows take off a Titan (1 = 100 %, 0.5 = 50 %, 2 = 200 %). StunMultiplier: how fast your blows break a Titan's posture (same scale).\r\n; A Titan whose posture is broken goes down to any blow; so does one whose health is used up (the Colossal Titan's blows are strong enough to do that at once).\r\nDamageMultiplier=1\r\nStunMultiplier=1\r\n";
            FILE* f = nullptr; if (!fopen_s(&f, ini, "ab") && f) { fputs(more, f); fclose(f); Log("settings: added DamageMultiplier and StunMultiplier to %s", ini); }
        } }
    {   char tmp[8] = ""; GetPrivateProfileStringA("TitanShift", "Ears", "", tmp, sizeof(tmp), ini);
        if (!tmp[0]) {
            FILE* f = nullptr; if (!fopen_s(&f, ini, "ab") && f) { fputs("\r\n; Ears=1: while you are a Titan you hear from your camera instead of from your Scout's feet (the sound no longer cuts out or goes quiet). 0 = the game's own ears\r\nEars=1\r\n", f); fclose(f); Log("settings: added Ears to %s", ini); }
        } }
    {   char tmp[8] = ""; GetPrivateProfileStringA("TitanShift", "PlainTransform", "", tmp, sizeof(tmp), ini);
        if (!tmp[0]) {
            FILE* f = nullptr; if (!fopen_s(&f, ini, "ab") && f) { fputs("\r\n; Added in 1.1.3. PlainTransform=1: a plain transformation without lightning, blast or bite - try it if the game freezes or closes when you transform\r\nPlainTransform=0\r\n", f); fclose(f); Log("settings: added PlainTransform to %s", ini); }
        } }
    g_dmgMul = (std::min)(20.f, (std::max)(0.05f, F("DamageMultiplier", 1.f))); g_stunMul = (std::min)(20.f, (std::max)(0.05f, F("StunMultiplier", 1.f)));
    if (I("Ears", 1) == 0) g_earK = -1.f;                                                       // 0: the game's own ears (ListenerHook leaves them alone while g_earK is below 0)
    {   char fm[32] = ""; S("Form", "", fm); if (fm[0]) for (const ShifterDef& d : kShifters) if (!_stricmp(d.name, fm)) { g_shifterType = d.type; break; } }      // the form picked in an earlier session
    g_atkReach = (std::min)(150, (std::max)(30, I("AttackReach", 100))) / 100.f; g_uiScale = (std::min)(200, (std::max)(60, I("PanelSize", 100))) / 100.f;
    Log("settings: keys %s / %s, health %s (toughness %.1f, healing %.1f %% a second), cooldown %ld s, panel %ld, numbers %ld, bite %ld, scene %ld, arrival roar %ld, shake %ld, body stays %ld, damage x%.2f, stun x%.2f, ears %s, form type %ld, reach %.0f %%, panel size %.0f %%",
        g_keyTfN, g_keyNxN, g_hpOn ? "on" : "off", g_hpArmor, g_hpRegen * 100.f, (long)g_cdSec, (long)g_panelOn, (long)g_dmgOn, (long)g_thumb, (long)g_sceneOn, (long)g_roarOn, (long)g_shakeOn, (long)g_corpseOn, g_dmgMul, g_stunMul, g_earK >= 0.f ? "follow the camera" : "the game's own", (long)g_shifterType, g_atkReach * 100.f, g_uiScale * 100.f);
}
#include "hang.inc"
static DWORD WINAPI Worker(LPVOID) {
    g_base = (uintptr_t)GetModuleHandleA(nullptr);
    SettingsLoad();
    if (!ReleaseGate()) return 0;              // released file only: right game, right version, only one copy, wait until the game has started
    g_workTid = GetCurrentThreadId(); PlainCheck();
    // The fault guard goes in FIRST. A character of type 740 (group 24) in the mission hits the guarded null read every frame, so there
    // must be no moment without a guard while an older copy of this DLL is swapped out (it removes its own guard when it unhooks).
    g_veh = AddVectoredExceptionHandler(1, GuardVeh);
    Log("fault guard %s (skips the null read at exe+0x%llx, logs other access violations in the exe)",
        g_veh ? "installed" : "NOT installed", (unsigned long long)kGuardRva);
    // Wait (up to 2 min) until an older copy has put the game's code back; then take over.
    bool announced = false;
    for (int i = 0; i < 1200 && !HookSitesOriginal(); i++) {
        if (!announced) { Log("waiting for the previous copy of the mod to unhook (send Local\\aot3titan_unhook)"); announced = true; }
        Sleep(100);
    }
    if (!InstallHook()) {
        if (g_veh) { RemoveVectoredExceptionHandler(g_veh); g_veh = nullptr; }
        return 0;
    }
    InstallCameraHook();
    InstallPoolHook();
    InstallInputHook();
    InstallRayHook(); InstallGates(); InstallDi();

    // Named events let the tools drive the mod without sending key presses.
    HANDLE evSpawn  = DevEvent("Local\\aot3titan_spawn");
    HANDLE evReport = DevEvent("Local\\aot3titan_report");
    HANDLE evTest   = DevEvent("Local\\aot3titan_test");
    HANDLE evFollow = DevEvent("Local\\aot3titan_follow");
    HANDLE evUnhook = DevEvent("Local\\aot3titan_unhook");
    HANDLE evPre    = DevEvent("Local\\aot3titan_preload");
    HANDLE evAPre   = DevEvent("Local\\aot3titan_apreload");
    HANDLE evDrive  = DevEvent("Local\\aot3titan_drive");
    HANDLE evScript = DevEvent("Local\\aot3titan_script");
    HANDLE evState  = DevEvent("Local\\aot3titan_state");
    HANDLE evTrans  = DevEvent("Local\\aot3titan_transform");
    InstallShotHook(); g_panelThread = CreateThread(nullptr, 0, PanelThread, nullptr, 0, nullptr); g_watchThread = CreateThread(nullptr, 0, WatchThread, nullptr, 0, nullptr); 
    // keep-alive (the game keeps running with its window in the background) is OFF by default; unattended tests switch it on with the script command "keepalive on"

    bool was6 = false, was7 = false, was8 = false, was9 = false, was10 = false, was11 = false;
    DWORD lastStatus = 0, lastAuto = 0;
    LONG lastFrames = -1, ringPrinted = 0;
    for (;;) {
        bool focus = GameHasFocus();
        bool f6 = kDevTools && focus && (GetAsyncKeyState(VK_F6) & 0x8000);
        bool f7 = kDevTools && focus && (GetAsyncKeyState(VK_F7) & 0x8000);
        bool f8 = kDevTools && focus && (GetAsyncKeyState(VK_F8) & 0x8000);
        bool f9 = kDevTools && focus && (GetAsyncKeyState(VK_F9) & 0x8000);
        bool f10 = focus && (GetAsyncKeyState(g_keyTf) & 0x8000);
        bool f11 = focus && (GetAsyncKeyState(g_keyNx) & 0x8000);
        {   // controller: both sticks pressed in = transform / change back; left stick held in + cross left / right = the next Titan
            const uint32_t pe = (uint32_t)InterlockedExchange(&g_padEdge, 0), pd = PadDown(); if ((pd & PB_L3) && (pd & PB_R3) && (pe & (PB_L3 | PB_R3))) f10 = true; was10 = was10 && !(pe & (PB_L3 | PB_R3));
            if ((pd & PB_L3) && (pe & (PB_LEFT | PB_RIGHT))) SelectShifter((pe & PB_LEFT) ? "prev" : "next");
        }
        if (f11 && !was11) SelectShifter((GetAsyncKeyState(VK_SHIFT) & 0x8000) ? "prev" : "next");
        if (g_cardWait && g_preloadOk) { g_cardWait = 0; for (int i = 0; i < (int)(sizeof(kShifters) / sizeof(kShifters[0])); i++) if (kShifters[i].type == (g_shifterType ? g_shifterType : 741)) Card(kShifters[i].title, g_padUi ? "Press both sticks in to transform" : (_snprintf_s(g_hintBuf, sizeof(g_hintBuf), _TRUNCATE, "Press %s to transform", g_keyTfN), g_hintBuf), i, (int)(sizeof(kShifters) / sizeof(kShifters[0])), 2200); }
        if ((f10 && !was10) || WaitForSingleObject(evTrans, 0) == WAIT_OBJECT_0) { if (g_transformed) TransformOff(); else TransformOn(); }
        if (g_sceneCut && g_transformed && !g_tfBusy) {
            const LONG why = InterlockedExchange(&g_sceneCut, 0);
            Log("transform: %s - changing back so the game can carry on", why == 1 ? "the screen went black (a scene or a respawn)" : "the game is loading or starting a scene");
            if (ErenPresent(g_tfEren)) TransformOff(true); else TransformLost(0.f, 0.f, 0.f);
        } else if (g_sceneCut && !g_transformed) g_sceneCut = 0;
        if (g_hpRevertReq && g_transformed && !g_tfBusy) { g_hpRevertReq = 0; Card("OUT OF STRENGTH", "The Titan form gives out", 0, 0, 2800); TransformOff(); } else if (g_hpRevertReq && !g_transformed) g_hpRevertReq = 0;
        if (g_transformed && !g_tfBusy) {
            static float lastPos[3] = { 0, 0, 0 };
            static DWORD deadSince = 0;
            static DWORD apartSince = 0;
            if (ErenPresent(g_tfEren)) {
                ReadPos(g_tfEren, lastPos); deadSince = 0;
                float sp[3];
                static float goodT[3] = {}, goodS[3] = {}; static DWORD fixAt = 0; static int fixes = 0; static uint8_t* fixFor = nullptr;
                if (fixFor != g_tfEren) { fixFor = g_tfEren; fixes = 0; fixAt = 0; memcpy(goodT, lastPos, 12); ReadPos(g_playerChar, goodS); }
                if (g_playerChar && ReadPos(g_playerChar, sp) && !ScoutWithEren(g_playerChar, lastPos)) {
                    if (!apartSince) apartSince = NowT();
                    // The game moved one of them (its own return-to-area and unstuck rules): put the two together again instead of ending the transformation.
                    if (GetTickCount() - apartSince > 250 && GetTickCount() - fixAt > 700 && fixes < 8) {
                        const float jt = sqrtf((lastPos[0] - goodT[0]) * (lastPos[0] - goodT[0]) + (lastPos[2] - goodT[2]) * (lastPos[2] - goodT[2])), js = sqrtf((sp[0] - goodS[0]) * (sp[0] - goodS[0]) + (sp[2] - goodS[2]) * (sp[2] - goodS[2]));
                        fixAt = GetTickCount(); fixes++;
                        Log("transform: apart - the Titan moved %.0f m, the Scout %.0f m since they were last together; putting the %s back (%d). Titan %.0f %.0f %.0f, Scout %.0f %.0f %.0f, was %.0f %.0f %.0f", jt / 100.f, js / 100.f, jt > js ? "Titan" : "Scout", fixes, lastPos[0] / 100, lastPos[1] / 100, lastPos[2] / 100, sp[0] / 100, sp[1] / 100, sp[2] / 100, goodS[0] / 100, goodS[1] / 100, goodS[2] / 100);
                        if (jt > js) MoveCharTo(g_tfEren, goodT[0], goodT[1] + 100.f, goodT[2]);
                        else { if (HorseCtl(g_playerChar)) MoveCharTo(*(uint8_t**)(g_playerChar + 0xb38), goodT[0], goodT[1] + 100.f, goodT[2]); MoveCharTo(g_playerChar, goodT[0], goodT[1] + 100.f, goodT[2]); }
                    }
                    else if (GetTickCount() - apartSince < 6000) {}
                    else if (GetTickCount() - apartSince > 2500) { apartSince = 0; TransformAbort(sqrtf((sp[0] - lastPos[0]) * (sp[0] - lastPos[0]) + (sp[2] - lastPos[2]) * (sp[2] - lastPos[2]))); }
                } else { apartSince = 0; if (!g_jumping) { memcpy(goodT, lastPos, 12); ReadPos(g_playerChar, goodS); } if (fixes && GetTickCount() - fixAt > 20000) fixes = 0; }
            }
            else if (!deadSince) deadSince = NowT();
            else if (GetTickCount() - deadSince > 1500) { deadSince = 0; TransformLost(lastPos[0], lastPos[1], lastPos[2]); }
        }
        if (GetTickCount() - lastAuto > 2000) { lastAuto = GetTickCount(); AutoPreloadTick(); }
        if ((f9 && !was9) || WaitForSingleObject(evDrive, 0) == WAIT_OBJECT_0) { if (g_drive) DriveOff(); else DriveOn(); }
        if (WaitForSingleObject(evScript, 0) == WAIT_OBJECT_0) StartScript();
        if (WaitForSingleObject(evState, 0) == WAIT_OBJECT_0) LogState("event");
        TickScript(); HitLog(); FeetFlush();
        GraceTick(false); BerserkTick();
        if (g_drive && GetTickCount() - lastStatus > 3000) {
            lastStatus = GetTickCount();
            if (g_driveFrames != lastFrames) {      // nothing is logged while the game is paused / unfocused
                Log("drive: frames %ld, Scout frozen %ld, faults %ld, moving state %ld, target clears %ld (faults %ld), Scout refills %ld, pin %d moved %ld hide %ld atk %d/%d",
                    g_driveFrames, g_freezeFrames, g_inputFaults, g_driveMoving, g_clears, g_clearFaults, g_refills, g_drivePin, g_pinFrames, g_hideDepth, (int)g_atkHeld, (int)g_atkActive);
                lastFrames = g_driveFrames;
                { const LONG n = g_ftN; Log("frames: %ld in 3 s, average %.1f ms, worst %.0f ms, over 45 ms %ld, over 90 ms %ld, %ld of the slow ones within 0.2 s after one of %ld footsteps, game clock x%.2f", n, n ? g_ftSum / n : 0.f, g_ftMax, g_ftSlow, g_ftVSlow, g_ftAfterStep, g_ftSteps, g_ftSum > 0.f ? g_gtSum / (g_ftSum * 0.001f) : 0.f);
                  { LARGE_INTEGER q, qf; QueryPerformanceCounter(&q); QueryPerformanceFrequency(&qf); const unsigned long long tsc = __rdtsc(), cm = g_cycMod, co = g_cycOrig; g_cycMod = g_cycOrig = 0;
                    if (g_cycQ0 && n > 0 && q.QuadPart > g_cycQ0) { const double hz = (double)(tsc - g_cycT0) / ((double)(q.QuadPart - g_cycQ0) / (double)qf.QuadPart); if (hz > 1e8) Log("cost: the mod's own code %.3f ms of every frame, the game's own character updates %.2f ms (a frame is %.1f ms)", cm / hz * 1000.0 / n, co / hz * 1000.0 / n, g_ftSum / n); }
                    g_cycQ0 = q.QuadPart; g_cycT0 = tsc; }
                  g_ftN = g_ftSlow = g_ftVSlow = g_ftAfterStep = g_ftSteps = 0; g_ftMax = g_ftSum = g_gtSum = 0.f; }
            }
        }
        if (ringPrinted > g_ringHead) ringPrinted = 0;
        if (g_drive || ringPrinted < g_ringHead) {
            const LONG head = g_ringHead;
            if (head - ringPrinted > 500) ringPrinted = head - 500;
            for (int n = 0; ringPrinted < head && n < 40; n++, ringPrinted++) {
                const CmdSample& s = g_ring[ringPrinted & 511]; if (!g_cmdLog) continue;
                Log("  cmd t=%lu b0=%016llx b1=%016llx b2=%016llx motion=%llx id=%u keys=%ld tgt=%llx", (unsigned long)s.tick, (unsigned long long)s.b0,
                    (unsigned long long)s.b1, (unsigned long long)s.b2, (unsigned long long)s.inst, (unsigned)s.id, s.moving, (unsigned long long)s.tgt);
            }
        }
        if (f7 && !was7) Bring(false);
        if ((f8 && !was8) || WaitForSingleObject(evFollow, 0) == WAIT_OBJECT_0) ToggleFollow();
        if ((f6 && !was6) || WaitForSingleObject(evReport, 0) == WAIT_OBJECT_0) Report();
        if (WaitForSingleObject(evTest, 0) == WAIT_OBJECT_0) Bring(true);
        if (WaitForSingleObject(evSpawn, 0) == WAIT_OBJECT_0) SpawnTest();
        if (WaitForSingleObject(evPre, 0) == WAIT_OBJECT_0) PreloadTest();
        if (WaitForSingleObject(evAPre, 0) == WAIT_OBJECT_0) AsyncPreloadTest();
        if (WaitForSingleObject(evUnhook, 0) == WAIT_OBJECT_0) { GraceTick(true); break; }
        if (InterlockedExchange(&g_followLost, 0)) Log("follow: that Titan is gone, camera back on your Scout");
        was6 = f6; was7 = f7; was8 = f8; was9 = f9; was10 = f10; was11 = f11;
        Sleep(30);
    }
    LocoRestore(); SlowGate(false); g_armMode = 0; ShowScout(); WakeScout();
    RemoveDi();
    RemoveShotHook();
    RemoveInputHook();
    StepRecOff(); RemoveRayHook(); RemoveGates();
    if (g_veh) { RemoveVectoredExceptionHandler(g_veh); g_veh = nullptr; }
    RemoveCameraHook();
    RemovePoolHook();
    RemoveHook();
    g_scriptRun = false; g_scrOn = 0;
    CloseHandle(evReport); CloseHandle(evTest); CloseHandle(evFollow); CloseHandle(evUnhook); CloseHandle(evSpawn); CloseHandle(evPre); CloseHandle(evAPre); CloseHandle(evDrive);
    CloseHandle(evScript); CloseHandle(evState); CloseHandle(evTrans);
    return 0;
}

extern "C" __declspec(dllexport) uint32_t Aot3TitanTag() { return 0x414F5433u; } // "AOT3"

BOOL APIENTRY DllMain(HMODULE hModule, DWORD reason, LPVOID) {
    if (reason == DLL_PROCESS_ATTACH) {
        DisableThreadLibraryCalls(hModule);
        InitializeCriticalSection(&g_cs);
        PathsInit(hModule);
        g_log = CreateFileA(kLogPath, FILE_APPEND_DATA,
                            FILE_SHARE_READ | FILE_SHARE_WRITE, nullptr,
                            OPEN_ALWAYS, FILE_ATTRIBUTE_NORMAL, nullptr);
        Log("==== Titan Shift %s, attached to pid %lu ====", kVersion, GetCurrentProcessId());
        CreateThread(nullptr, 0, Worker, nullptr, 0, nullptr);
    }
    else if (reason == DLL_PROCESS_DETACH && g_markDue && !g_tfBusy) DeleteFileA(DataPath("TitanShift.transforming"));      // closed in the ordinary way right after a transformation
    return TRUE;
}
