// What a blow of the form shows on a Titan: the damage in the game's own numbers. Blood is the game's own affair; the mod adds none.
// - Numbers: FUN_1433f8880(record) puts an entry into the queue of the battle HUD (*(exe+0x3f9afa8)+0x68, 16 number widgets of layout 31h); the game draws them at that place in the world for 1.25 s. Record of 0x30 bytes:
//   +00 damage (it shows at most 99999), +10 place in cm, +20 colour 0..2, +23 the great number with the burst around it (what a nape hit gets), +24 the middle size.
static const uintptr_t kRvaDmgAdd = 0x33f8880;
struct DmgRec { uint32_t n, a; uint64_t b; float p[4]; uint8_t col, hud, still, big, mid, f5, f6, f7; uint64_t z; }; static_assert(sizeof(DmgRec) == 0x30, "DmgRec");
static volatile LONG g_dmgOn = 1; static int g_dmgN = 0;
static void DmgShow(const float* p, uint32_t n, bool big) {
    static const uint8_t sig[12] = { 0x48, 0x83, 0xEC, 0x08, 0x4C, 0x8B, 0x05, 0x1D, 0x27, 0xBA, 0x00, 0x4C }; static int ok = -1; if (!g_dmgOn) return;
    __try { if (ok < 0) { ok = !memcmp((const void*)(g_base + kRvaDmgAdd), sig, 12); if (!ok) Log("damage numbers: not in this version of the game"); } if (!ok) return;
        alignas(16) DmgRec r = {}; r.n = n; r.p[0] = p[0]; r.p[1] = p[1]; r.p[2] = p[2]; r.p[3] = 1.f; r.big = big; r.mid = !big; ((void (*)(DmgRec*))(g_base + kRvaDmgAdd))(&r); g_dmgN++; } __except (EXCEPTION_EXECUTE_HANDLER) { ok = 0; Log("damage numbers: fault, switched off"); }
}
static float StR(float a, float b) { static uint32_t s = 0x9E3779B9u ^ GetTickCount(); s ^= s << 13; s ^= s >> 17; s ^= s << 5; return a + (b - a) * ((s & 0xFFFFFF) / 16777216.f); }
// c = the Titan that goes down now, by = hands and feet of the form (nullptr: something thrown, or the explosion), n = how many, power = how hard the form hits (1 = a 15 m Titan).
static void HitShow(uint8_t* c, const float (*by)[3], int n, float power, float share = 1.f, uint32_t exact = 0) {      // share: the part of his health this blow takes (BlowsToKill above 1)
    __try {
        uint8_t* ctl = *(uint8_t**)(c + 0xb00); if (!ctl) return; float at[3], top[3], q[3], best = 1e18f; memcpy(at, c + 0x60, 12); at[1] += 600.f; top[0] = at[0]; top[1] = -1e18f; top[2] = at[2];
        for (int s = 0; s < 50; s++) if (BoneAt(ctl, s, q)) { if (q[1] > top[1]) memcpy(top, q, 12); for (int k = 0; by && k < n; k++) { const float x = q[0] - by[k][0], y = q[1] - by[k][1], z = q[2] - by[k][2], d = x * x + y * y + z * z; if (d < best) { best = d; memcpy(at, q, 12); } } }
        if (top[1] < -1e17f) top[1] = at[1]; if (!by || best > 1e17f) memcpy(at, top, 12);
        const uint32_t hp = *(uint32_t*)(c + 0xc8); if (exact) DmgShow(at,exact,true); else if (share < 1.f) DmgShow(at, (uint32_t)((std::max)((float)hp, power * StR(780.f, 1180.f)) * share), true); else DmgShow(at, (std::max)(hp, (uint32_t)(power * StR(780.f, 1180.f))), true);
    } __except (EXCEPTION_EXECUTE_HANDLER) {}
}
