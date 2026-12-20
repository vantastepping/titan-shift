// The thumb bite (NOTES 57). The game has no clip of it (784 human clips measured: none keeps a hand at the mouth), so the arm is led by the program: after the game has posed the skeleton, the wrist travels in an arc
// to the mouth, elbow and shoulder follow (two-bone IK), the hand opens, the head bends down to it and jerks when the teeth close.
// Skeleton of a human (controller+308h visual, +40h instance, +130h model): +560h pose of this frame (local), +568h the same in the world; both -> +8 -> entries of 30h bytes: scale, parent (local one only, +0Ch), quaternion +10h, position +20h.
struct PV { float x, y, z; }; struct PQ { float x, y, z, w; }; struct PBone { float s[3]; int32_t par; PQ q; PV t; float pad; };
static PV operator+(PV a, PV b) { return { a.x + b.x, a.y + b.y, a.z + b.z }; } static PV operator-(PV a, PV b) { return { a.x - b.x, a.y - b.y, a.z - b.z }; } static PV operator*(PV a, float k) { return { a.x * k, a.y * k, a.z * k }; }
static float PDot(PV a, PV b) { return a.x * b.x + a.y * b.y + a.z * b.z; } static PV PCross(PV a, PV b) { return { a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x }; }
static float PLen(PV a) { return sqrtf(PDot(a, a)); } static PV PNorm(PV a) { const float l = PLen(a); return l > 1e-5f ? a * (1.f / l) : PV{ 0.f, 1.f, 0.f }; }
static PQ PMul(PQ a, PQ b) { return { a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y, a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x, a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w, a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z }; }
static PQ PInv(PQ q) { return { -q.x, -q.y, -q.z, q.w }; } static PQ PNormQ(PQ q) { const float l = sqrtf(q.x * q.x + q.y * q.y + q.z * q.z + q.w * q.w); return l > 1e-6f ? PQ{ q.x / l, q.y / l, q.z / l, q.w / l } : PQ{ 0, 0, 0, 1 }; }
static PV PRot(PQ q, PV v) { const PV u = { q.x, q.y, q.z }, t = PCross(u, v) * 2.f; return v + t * q.w + PCross(u, t); }
static PQ PArc(PV a, PV b) { a = PNorm(a); b = PNorm(b); const float d = PDot(a, b); if (d < -0.9995f) { const PV s = PNorm(PCross(fabsf(a.x) < 0.8f ? PV{ 1, 0, 0 } : PV{ 0, 1, 0 }, a)); return { s.x, s.y, s.z, 0.f }; } const PV c = PCross(a, b); return PNormQ({ c.x, c.y, c.z, 1.f + d }); }
static PQ PAxis(PV a, float deg) { a = PNorm(a); const float h = deg * 0.00872665f, s = sinf(h); return { a.x * s, a.y * s, a.z * s, cosf(h) }; }
static PQ PSlerp(PQ a, PQ b, float k) { float d = a.x * b.x + a.y * b.y + a.z * b.z + a.w * b.w; if (d < 0.f) { b = { -b.x, -b.y, -b.z, -b.w }; d = -d; } float u = 1.f - k, v = k; if (d < 0.999f) { const float t = acosf(d), s = sinf(t); u = sinf((1.f - k) * t) / s; v = sinf(k * t) / s; } return PNormQ({ a.x * u + b.x * v, a.y * u + b.y * v, a.z * u + b.z * v, a.w * u + b.w * v }); }
static PQ PBasis(PV x, PV y, PV z) {                           // rotation that takes the axes X, Y, Z to x, y, z (right-handed or not: z must be cross(x, y))
    const float m00 = x.x, m10 = x.y, m20 = x.z, m01 = y.x, m11 = y.y, m21 = y.z, m02 = z.x, m12 = z.y, m22 = z.z, tr = m00 + m11 + m22; PQ q;
    if (tr > 0.f) { const float s = sqrtf(tr + 1.f) * 2.f; q = { (m21 - m12) / s, (m02 - m20) / s, (m10 - m01) / s, 0.25f * s }; }
    else if (m00 > m11 && m00 > m22) { const float s = sqrtf(1.f + m00 - m11 - m22) * 2.f; q = { 0.25f * s, (m01 + m10) / s, (m02 + m20) / s, (m21 - m12) / s }; }
    else if (m11 > m22) { const float s = sqrtf(1.f + m11 - m00 - m22) * 2.f; q = { (m01 + m10) / s, 0.25f * s, (m12 + m21) / s, (m02 - m20) / s }; }
    else { const float s = sqrtf(1.f + m22 - m00 - m11) * 2.f; q = { (m02 + m20) / s, (m12 + m21) / s, 0.25f * s, (m10 - m01) / s }; }
    return PNormQ(q);
}
static const int kPMax = 1200; static int g_pn = 0;          // the body has 107 bones, then come helpers for joints and cloth and the face: 494 in all (model+FA0h -> motion file, count at +0Ah); the cast's models have up to 1040 (Mikasa)
static bool g_pFace = false;                                 // the face of these models: 404 jaw joint (chin, teeth, tongue hang on it), 325 the lips, of which kLowLip belong to the lower one
static volatile LONG g_armMode = 0, g_armSide = 1, g_armHide = 1, g_armFrames = 0, g_armFaults = 0; static volatile double g_armT0 = 0.0; static uint8_t* volatile g_armChar = nullptr;        // script "arm <mode>", "bitehand 0|1", "bitehide 0|1"
static volatile float g_mouth[3] = { 0.f, -4.9f, 8.6f }, g_armLen[4] = { 0.42f, 0.62f, 2.6f, 0.45f }, g_armFix = -1.f, g_armAt[3] = {};       // mouth from the head joint (cm: side, up, ahead); seconds: rise, bite, end of the hold, way back; script "armfix <0..1>" holds the pose still
static bool PUnder(const PBone* bind, int i, int top);
// The player is drawn from model+580h (the copy with physics): +28h / +30h / +38h are three world poses in turn, +90h says which one is being made (FUN_140183160). All of them are led.
static int PoseOf(uint8_t* ch, PBone** bind, PBone** w) {
    uint8_t* ctl = *(uint8_t**)(ch + 0xb00); if (!ctl) return 0; uint8_t* vis = *(uint8_t**)(ctl + 0x308); if (!vis) return 0; uint8_t* inst = *(uint8_t**)(vis + 0x40); if (!inst) return 0; uint8_t* m = *(uint8_t**)(inst + 0x130); if (!m) return 0;
    uint8_t* a = *(uint8_t**)(m + 0x560); uint8_t* b = *(uint8_t**)(m + 0x568); if (!a || !b) return 0; *bind = *(PBone**)(a + 8); w[0] = *(PBone**)(b + 8); if (!*bind || !w[0]) return 0;
    const PBone* p = *bind; static const uint8_t kPar[][2] = { { 1, 0 }, { 6, 5 }, { 7, 6 }, { 8, 7 }, { 17, 5 }, { 18, 5 }, { 19, 17 }, { 20, 18 }, { 21, 19 }, { 22, 20 }, { 23, 21 }, { 24, 22 }, { 30, 23 }, { 31, 24 }, { 60, 23 }, { 61, 24 } };
    for (const auto& k : kPar) if (p[k[0]].par != k[1]) return 0;      // only the human skeleton
    uint8_t* r = *(uint8_t**)(m + 0xfa0); if (!r) return 0; const uint32_t ix = *(uint32_t*)(r + 8); uint8_t* f = *(uint8_t**)(*(uint8_t**)(r + 0x10) + 0x40); f = **(uint8_t***)(*(uint8_t**)(f + 0x10) + (size_t)ix * 8); const int cnt = *(uint16_t*)(f + 10); if (cnt < 107 || cnt > kPMax) return 0;
    for (int i = 1; i < cnt; i++) { const int q = p[i].par; if (q < 0 || q >= cnt || q == i) return 0; if (q > i && (PUnder(p, i, 19) || PUnder(p, i, 20))) return 0; }      // a joint after its parent only matters in the arms (Eren's models have one on the head)
    g_pn = cnt; g_pFace = cnt > 448 && p[404].par == 319 && p[325].par == 319 && p[319].par == 317 && p[317].par == 8 && p[435].par == 404 && p[434].par == 325;
    int n = 1; uint8_t* c = *(uint8_t**)(m + 0x580); if (c) for (int i = 0; i < 3; i++) { PBone* q = *(PBone**)(c + 0x28 + i * 8); if (q && q != w[0]) w[n++] = q; } return n;
}
static bool PUnder(const PBone* bind, int i, int top) { for (int n = 0; i >= 0 && n < 40; n++) { if (i == top) return true; i = bind[i].par; } return false; }
static float PSmooth(float x) { x = x < 0.f ? 0.f : x > 1.f ? 1.f : x; return x * x * x * (x * (x * 6.f - 15.f) + 10.f); }
static void ArmOne(PBone* bind, PBone* w, int slot) {        // once per frame, after the game has posed the body
    static PQ marks[4] = {}; static PBone* mws[4] = {}; PQ& mark = marks[slot]; PBone*& mw = mws[slot]; const int side = g_armSide ? 1 : 0, S = 19 + (side ? 0 : 1), E = S + 2, H = S + 4; if (mw == w && !memcmp(&mark, &w[E].q, sizeof(mark))) return;      // this is still my own pose: the game has not made a new one yet
    const float t = g_armFix >= 0.f ? 0.f : (float)(VfxNow() - g_armT0); float k = g_armFix >= 0.f ? (float)g_armFix : PSmooth(t / g_armLen[0]), jerk = 0.f; if (g_armFix < 0.f && t > g_armLen[2]) k = 1.f - PSmooth((t - g_armLen[2]) / g_armLen[3]);
    if (g_armFix < 0.f && t > g_armLen[2] + g_armLen[3]) { g_armMode = 0; return; } if (g_armFix < 0.f && t > g_armLen[1] - 0.05f) { const float u = t - g_armLen[1] + 0.05f; jerk = u < 0.5f ? expf(-u * 7.f) * sinf(u * 26.f) : 0.f; }
    if (k <= 0.001f) return;
    for (int i : { 1, 7, 8, 19, 20, S, E, H }) { const PQ q = w[i].q; const PV v = w[i].t; const float len = q.x * q.x + q.y * q.y + q.z * q.z + q.w * q.w; if (!(len > 0.8f && len < 1.25f && fabsf(v.x) < 1e7f && fabsf(v.y) < 1e7f && fabsf(v.z) < 1e7f)) return; }      // a half-made pose: leave it alone (a not-a-number written into the skeleton could stall the game)
    static PBone o[kPMax]; memcpy(o, w, sizeof(PBone) * g_pn);
    // the head bends down to the hand a little, and jerks to the side when the teeth close
    PV ahead = PRot(o[1].q, PV{ 0, 0, 1 }); ahead.y = 0.f; ahead = PNorm(ahead); const PV up = { 0, 1, 0 }; PV out = o[19].t - o[20].t; const float sgn = side ? 1.f : -1.f; out.y = 0.f; out = PNorm(out) * sgn;      // bone 1 (hips) has the axes of the figure; out = away from the body on the side of this arm
    const PV pitch = PNorm(PCross(up, ahead)); const PQ hd = PMul(PAxis(up, sgn * (10.f * k + 9.f * jerk)), PAxis(pitch, 9.f * k + 5.f * jerk));
    for (int i = 0; i < g_pn; i++) if (PUnder(bind, i, 7)) { w[i].q = PMul(hd, o[i].q); w[i].t = o[7].t + PRot(hd, o[i].t - o[7].t); }
    const PQ dh = w[8].q; const PV face = PRot(dh, PV{ 0.951f, -0.308f, 0.f }), crown = PRot(dh, PV{ -0.308f, -0.951f, 0.f }), cheek = PRot(dh, PV{ 0.f, 0.f, sgn }), mouth = w[8].t + cheek * g_mouth[0] + crown * g_mouth[1] + face * g_mouth[2];      // axes of the head bone, measured while he stood still
    if (g_pFace) {                                            // the mouth opens on the way up and closes on the hand
        const float open = g_armFix >= 0.f ? 10.f * k : t < g_armLen[1] ? 17.f * PSmooth((t - 0.12f) / (g_armLen[1] - 0.22f)) : (17.f - 9.f * PSmooth((t - g_armLen[1]) / 0.07f)) * k; const PQ jaw = PAxis(PRot(dh, PV{ 0, 0, 1 }), open); const PV at = w[404].t;
        for (int i = 404; i < g_pn; i++) { const bool lip = (i >= 415 && i <= 419) || (i >= 426 && i <= 434) || i == 448; if (!lip && !PUnder(bind, i, 404)) continue; const float q = lip ? 0.8f : 1.f; const PQ j = q < 1.f ? PSlerp({ 0, 0, 0, 1 }, jaw, q) : jaw; w[i].q = PMul(j, w[i].q); w[i].t = at + PRot(j, w[i].t - at); }
    }
    // the hand lies across the mouth: fingers point past it to the other side and up, the thumb side is at the teeth
    const int T = H == 23 ? 60 : 61, I = H == 23 ? 30 : 31; const PV wa = PNorm(cheek * -0.86f + crown * 0.34f + face * 0.30f); PV wb = face * -0.80f + crown * 0.60f; wb = PNorm(wb - wa * PDot(wb, wa));
    const PQ handQ = PBasis(wa, wb, PCross(wa, wb)), hi = PInv(o[H].q);      // in the hand bone +X runs along the fingers, +Y to the side of the thumb; the palm then looks down
    PV grip = (PRot(hi, o[T].t - o[H].t) + PRot(hi, o[I].t - o[H].t)) * 0.5f; grip.y += 1.2f; const PV goal = mouth - PRot(handQ, grip) + face * (1.2f * (1.f - k)) - face * (1.0f * jerk);
    const PV s0 = o[S].t; const float lu = PLen(o[E].t - s0), lf = PLen(o[H].t - o[E].t); if (!(lu >= 5.f && lf >= 5.f && lu <= 60.f && lf <= 60.f)) return;
    PV hp = o[H].t + (goal - o[H].t) * k + (out * 10.f + ahead * 9.f) * sinf(k * 3.14159f);      // wrist: an arc outside and in front of the body
    PV n = hp - s0; float d = PLen(n); n = PNorm(n); const float dmax = (lu + lf) * 0.995f, dmin = fabsf(lu - lf) + 2.f; if (d > dmax) d = dmax; if (d < dmin) d = dmin; hp = s0 + n * d;
    const PV pe = PNorm(o[E].t - s0), pg = PNorm(out * 0.86f - up * 0.46f + ahead * 0.22f); PV pole = pe * (1.f - k) + pg * k; pole = PNorm(pole - n * PDot(pole, n)); const float ca = (lu * lu + d * d - lf * lf) / (2.f * lu * d), sa = sqrtf((std::max)(0.f, 1.f - ca * ca)); const PV ep = s0 + n * (lu * ca) + pole * (lu * sa);
    const PQ ru = PArc(o[E].t - s0, ep - s0); PQ rf = PMul(PArc(PRot(ru, o[H].t - o[E].t), hp - ep), ru); const PQ hq = PSlerp(o[H].q, handQ, k);
    {   // half of the twist between forearm and hand is taken by the forearm, as in a real arm
        const PQ rel = PMul(PMul(hq, PInv(o[H].q)), PInv(rf)); const PV ax = PNorm(hp - ep); const float p = rel.x * ax.x + rel.y * ax.y + rel.z * ax.z; PQ tw = PNormQ({ ax.x * p, ax.y * p, ax.z * p, rel.w }); if (tw.w < 0.f) tw = { -tw.x, -tw.y, -tw.z, -tw.w }; rf = PMul(PSlerp({ 0, 0, 0, 1 }, tw, 0.5f), rf);
    }
    const PQ rh = PMul(hq, PInv(o[H].q)); const int prop = H == 23 ? 25 : 26;
    for (int i = S; i < g_pn; i++) {
        if (!PUnder(bind, i, S)) continue;
        if (PUnder(bind, i, H)) {
            if (i == H) { w[i].q = hq; w[i].t = hp; continue; } const int p = bind[i].par; const PQ lq = PMul(PInv(o[p].q), o[i].q); const PV lt = PRot(PInv(o[p].q), o[i].t - o[p].t);
            if (PUnder(bind, i, prop)) { w[i].q = PMul(w[p].q, lq); w[i].t = w[p].t + PRot(w[p].q, lt); if (g_armHide && k > 0.15f) w[i].s[0] = w[i].s[1] = w[i].s[2] = 0.0001f; continue; }      // the blade is gone while he bites
            PQ flat = lq; if (!PUnder(bind, i, T)) { if (fabsf(lq.x) > 0.3f) flat = PMul(PQ{ lq.x > 0.f ? 0.7071f : -0.7071f, 0.f, 0.f, 0.7071f }, PAxis(PV{ 0, 0, 1 }, 10.f)); else if (lq.z > 0.2f) flat = PAxis(PV{ 0, 0, 1 }, 16.f); }
            const PQ open = PSlerp(lq, flat, k * 0.68f); w[i].q = PMul(w[p].q, open); w[i].t = w[p].t + PRot(w[p].q, lt);      // the fist opens, fingers stay a little bent
        } else if (PUnder(bind, i, E)) { w[i].q = PMul(rf, o[i].q); w[i].t = ep + PRot(rf, o[i].t - o[E].t); }
        else { w[i].q = PMul(ru, o[i].q); w[i].t = s0 + PRot(ru, o[i].t - s0); }
    }
    if (!slot) { g_armAt[0] = mouth.x; g_armAt[1] = mouth.y; g_armAt[2] = mouth.z; }      // slot 0 has the true world coordinates, the three others are shifted to the middle of the map
    mark = w[E].q; mw = w; g_armFrames++;
}
static void ArmPose(uint8_t* ch) { PBone* bind = nullptr; PBone* w[4] = {}; const int n = PoseOf(ch, &bind, w); for (int i = 0; i < n; i++) ArmOne(bind, w[i], i); }
static void ArmAt(int where) {                                // called from the places in the frame the pose could be changed at
    if (g_armMode != where || !g_armChar) return; __try { ArmPose(g_armChar); } __except (EXCEPTION_EXECUTE_HANDLER) { if (g_armFaults++ > 20) g_armMode = 0; }
}
static void ArmRelease() { if (g_armMode && g_armFix < 0.f) g_armLen[2] = (std::min)((float)g_armLen[2], (float)(VfxNow() - g_armT0)); }      // the hand goes down again
static void ArmStart(uint8_t* ch, int mode) { g_armChar = ch; g_armT0 = VfxNow(); g_armFrames = 0; InterlockedExchange(&g_armMode, mode); }
