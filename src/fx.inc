// The name card (F11) and the list of keys, each drawn into its own small bitmap. Effects are never drawn over the picture: they are the game's own, in the world (strike.inc, eff.inc).
struct FxCtx { int w = 0, h = 0; uint32_t* px = nullptr; HDC dc = nullptr; HBITMAP bmp = nullptr, old = nullptr; HWND wnd = nullptr; };
static inline float FxSm(float a, float b, float x) { float t = (x - a) / (b - a); t = t < 0 ? 0 : t > 1 ? 1 : t; return t * t * (3.f - 2.f * t); }

static void FxBlur(std::vector<float>& in, std::vector<float>& out, int w, int h, int r, int passes) {      // repeated box blur = close to a gaussian
    out = in; std::vector<float> t; t.resize(in.size()); const float inv = 1.f / (2 * r + 1);
    for (int p = 0; p < passes; p++) {
        for (int y = 0; y < h; y++) { const float* s = &out[(size_t)y * w]; float* d = &t[(size_t)y * w]; float a = 0; for (int x = -r; x <= r; x++) a += s[(std::min)(w - 1, (std::max)(0, x))]; for (int x = 0; x < w; x++) { d[x] = a * inv; a += s[(std::min)(w - 1, x + r + 1)] - s[(std::max)(0, x - r)]; } }
        std::vector<float> col(w, 0.f);
        for (int y = -r; y <= r; y++) { const float* s = &t[(size_t)(std::min)(h - 1, (std::max)(0, y)) * w]; for (int x = 0; x < w; x++) col[x] += s[x]; }
        for (int y = 0; y < h; y++) { float* d = &out[(size_t)y * w]; const float* ad = &t[(size_t)(std::min)(h - 1, y + r + 1) * w]; const float* su = &t[(size_t)(std::max)(0, y - r) * w]; for (int x = 0; x < w; x++) { d[x] = col[x] * inv; col[x] += ad[x] - su[x]; } }
    }
}

// ---- text helpers
static HFONT FxFont(int px, int weight, const char* face) { return CreateFontA(-px, 0, 0, 0, weight, 0, 0, 0, ANSI_CHARSET, OUT_TT_PRECIS, CLIP_DEFAULT_PRECIS, ANTIALIASED_QUALITY, VARIABLE_PITCH, face); }
static float FxTextW(const char* t, int px, int weight, const char* face, int spacing = 0) {        // width of a text in pixels (own small DC, so the card thread and the panel thread never share one)
    HDC dc = CreateCompatibleDC(nullptr); HFONT f = FxFont(px, weight, face); HGDIOBJ o = SelectObject(dc, f); SetTextCharacterExtra(dc, spacing); SIZE z = {}; GetTextExtentPoint32A(dc, t, (int)strlen(t), &z);
    SelectObject(dc, o); DeleteObject(f); DeleteDC(dc); return (float)z.cx;
}

// ---- Look of everything the mod draws (NOTES 62): black and white only. No plates, no outlines, no colours; text in white and greys on a soft black shadow, so it reads on any picture. One font: Segoe UI.
// A "layer" collects the coverage of every text (a) and its grey level (g); FxFinish turns it into the premultiplied bitmap of the window.
struct FxLayer { int W = 0, H = 0; std::vector<float> a; std::vector<uint8_t> g; };
static void FxLayerInit(FxLayer& L, FxCtx& c) { L.W = c.w; L.H = c.h; L.a.assign((size_t)c.w * c.h, 0.f); L.g.assign((size_t)c.w * c.h, 255); }
// align 0 = x is the left edge, 1 = centre, 2 = right edge; yc = vertical centre of the line; spacing in pixels between letters
static void FxText(FxCtx& c, FxLayer& L, const char* t, int px, int weight, float x, float yc, int align, uint8_t gray, int spacing = 0) {
    if (!t || !*t) return; const int W = L.W, H = L.H; HFONT f = FxFont(px, weight, "Segoe UI"); HGDIOBJ o = SelectObject(c.dc, f); SetBkMode(c.dc, TRANSPARENT); SetTextColor(c.dc, RGB(255, 255, 255)); SetTextCharacterExtra(c.dc, spacing);
    SIZE z; GetTextExtentPoint32A(c.dc, t, (int)strlen(t), &z); const int zw = (int)z.cx - spacing, zh = (int)z.cy, tx = (int)(align == 1 ? x - zw * 0.5f : align == 2 ? x - zw : x), ty = (int)(yc - zh * 0.5f);
    const int x0 = (std::max)(0, tx - 2), x1 = (std::min)(W, tx + zw + 4), y0 = (std::max)(0, ty - 1), y1 = (std::min)(H, ty + zh + 2);
    for (int y = y0; y < y1; y++) if (x1 > x0) memset(&c.px[(size_t)y * W + x0], 0, (size_t)(x1 - x0) * 4);
    TextOutA(c.dc, tx, ty, t, (int)strlen(t)); SetTextCharacterExtra(c.dc, 0); SelectObject(c.dc, o); DeleteObject(f); GdiFlush();
    for (int y = y0; y < y1; y++) for (int x = x0; x < x1; x++) { const size_t i = (size_t)y * W + x; const float q = (c.px[i] & 255) / 255.f; if (q > L.a[i]) { L.a[i] = q; L.g[i] = gray; } }
}
static float FxTextWidth(const char* t, int px, int weight, int spacing = 0) { return FxTextW(t, px, weight, "Segoe UI", spacing) - (float)spacing; }
// soft round dot (selection marks)
static void FxDot(FxLayer& L, float cx, float cy, float r, float q0, uint8_t gray) {
    for (int y = (std::max)(0, (int)(cy - r - 2)); y <= (int)(cy + r + 2) && y < L.H; y++) for (int x = (std::max)(0, (int)(cx - r - 2)); x <= (int)(cx + r + 2) && x < L.W; x++) {
        const float d = sqrtf((x + 0.5f - cx) * (x + 0.5f - cx) + (y + 0.5f - cy) * (y + 0.5f - cy)) - r, q = (std::max)(0.f, (std::min)(1.f, 0.5f - d)) * q0; const size_t i = (size_t)y * L.W + x; if (q > L.a[i]) { L.a[i] = q; L.g[i] = gray; }
    }
}
static void FxFinish(FxCtx& c, FxLayer& L, int radius, float strength) {
    std::vector<float> b; FxBlur(L.a, b, L.W, L.H, (std::max)(1, radius), 2);
    for (size_t i = 0; i < L.a.size(); i++) {
        const float m = L.a[i], sh = (std::min)(0.85f, b[i] * strength), A = m + sh * (1.f - m), v = L.g[i] * m;
        c.px[i] = ((uint32_t)(A * 255.f + 0.5f) << 24) | ((uint32_t)(v + 0.5f) << 16) | ((uint32_t)(v + 0.5f) << 8) | (uint32_t)(v + 0.5f);
    }
}

// ---- name card: the form picked with F11. The name (shrinks to fit), one quiet line under it, one dot per form (the chosen one bright).
static void CardDraw(FxCtx& c, const char* title, const char* sub, int ix, int count) {        // c.px premultiplied, fully opaque version (the window fades it)
    const int W = c.w, H = c.h; const float s = H / 100.f; FxLayer L; FxLayerInit(L, c); memset(c.px, 0, (size_t)W * H * 4);
    int tp = (int)(30 * s), sp = (std::max)(1, (int)(2.2f * s));                                // the longest names ("WAR HAMMER TITAN (PREDECESSOR)") would not fit at full size
    while (tp > 12 && FxTextWidth(title, tp, FW_SEMIBOLD, sp) > W * 0.94f) { tp--; sp = (std::max)(1, tp / 11); }
    FxText(c, L, title, tp, FW_SEMIBOLD, W * 0.5f, 28 * s, 1, 255, sp);
    FxText(c, L, sub, (std::max)(11, (int)(14 * s)), FW_NORMAL, W * 0.5f, 58 * s, 1, 190, 0);
    if (count > 1) for (int k = 0; k < count; k++) FxDot(L, W * 0.5f + (k - (count - 1) * 0.5f) * 9.5f * s, 86.f * s, (k == ix ? 2.6f : 1.5f) * s, k == ix ? 1.f : 0.5f, k == ix ? 255 : 200);
    FxFinish(c, L, (std::max)(2, (int)(1.6f * s)), 1.4f);
}

// ---- controls panel (lower right while a form is played): one column of text, nothing behind it. The name of the form, the moves (key, then what it does), a gap, then the keys every form has in grey.
// hot = row of the blow that is being played (bright, with a dot).
static float g_uiScale = 1.f;                                         // TitanShift.ini PanelSize (percent / 100): the size of the key list and of the name card
struct PanelRow { const char* key; const char* name; };
static void PanelPx(float rh, int* kpx, int* npx, int* tpx, int* sp) { const float k = g_uiScale; *kpx = (std::max)((int)(11 * k), (int)(rh * 0.60f)); *npx = (std::max)((int)(12 * k), (int)(rh * 0.66f)); *tpx = (std::max)((int)(12 * k), (int)(rh * 0.62f)); *sp = (std::max)(1, (int)(rh * 0.1f)); }
struct PanelLay { int w = 0, h = 0, na = 0, nc = 0; float rh = 0, pad = 0, kw = 0, nx = 0, y0 = 0, yMoves = 0, yFoot = 0, yHp = 0; };      // yHp: the line of the Titan's health at the very top (only when a text for it is given)
static bool PanelShape(const char* k) { return k[0] > 0 && k[0] < 5; }          // PlayStation buttons come as \1 .. \4 and are drawn as shapes
static void PanelLayout(int H, const char* title, const PanelRow* rows, int na, int nc, PanelLay& L, const char* hp = nullptr) {
    L = PanelLay(); if (nc > 8) nc = 8; L.na = na; L.nc = nc;
    const float us = g_uiScale; float rh = (std::max)(19.f * us, floorf(H * 0.0205f * us + 0.5f)); const float gaps = 1.9f + (na && nc ? 0.55f : 0.f);
    const float top = hp ? 1.f : 0.f;                                                                                       // one more row above the name of the form
    while (rh > 15.f * us && (1.9f + top + na + nc + (na && nc ? 0.55f : 0.f) + 0.6f) * rh > H * 0.64f) rh -= 1.f;      // a long list must not take over the picture
    (void)gaps; L.rh = rh; L.pad = rh * 0.35f;
    int kpx, npx, tpx, sp; PanelPx(rh, &kpx, &npx, &tpx, &sp);
    float kw = rh * 1.1f, nw = 0.f; for (int i = 0; i < na + nc; i++) {
        kw = (std::max)(kw, PanelShape(rows[i].key) ? rh * 1.1f : FxTextWidth(rows[i].key, kpx, FW_SEMIBOLD)); nw = (std::max)(nw, FxTextWidth(rows[i].name, npx, FW_SEMIBOLD));
    }
    L.kw = kw; L.nx = L.pad + kw + rh * 0.8f; const float tw = (std::max)(FxTextWidth(title, tpx, FW_SEMIBOLD, sp), hp ? FxTextWidth(hp, tpx, FW_SEMIBOLD, sp) : 0.f);
    L.w = (int)ceilf((std::max)(L.nx + nw, L.pad + tw) + L.pad * 1.4f);
    L.yHp = L.pad + rh * 0.5f; L.y0 = L.pad + rh * (0.5f + top); L.yMoves = L.pad + rh * (1.9f + top); L.yFoot = L.yMoves + na * rh + (na && nc ? rh * 0.55f : 0.f); L.h = (int)ceilf(L.yFoot + nc * rh + L.pad);
}
static void PanelDraw(FxCtx& c, const PanelLay& L, const char* title, const PanelRow* rows, int na, int nc, int hot, const char* hp = nullptr) {
    const int W = c.w, H = c.h; const float rh = L.rh; FxLayer Ly; FxLayerInit(Ly, c); memset(c.px, 0, (size_t)W * H * 4);
    int kpx, npx, tpx, sp; PanelPx(rh, &kpx, &npx, &tpx, &sp);
    if (hp) FxText(c, Ly, hp, tpx, FW_SEMIBOLD, L.pad, L.yHp, 0, 255, sp);                    // TITAN HP:100% at the very top
    FxText(c, Ly, title, tpx, FW_SEMIBOLD, L.pad, L.y0, 0, 255, sp);
    auto key = [&](const PanelRow& r, float cy, uint8_t g) {
        if (!PanelShape(r.key)) { FxText(c, Ly, r.key, kpx, FW_SEMIBOLD, L.pad, cy, 0, g); return; }
        const int sh = r.key[0]; const float R0 = rh * 0.27f, th = (std::max)(1.1f, rh * 0.06f), cx = L.pad + rh * 0.55f;                       // square, triangle, circle, cross in thin lines
        for (int y = (std::max)(0, (int)(cy - R0 * 1.5f)); y <= (int)(cy + R0 * 1.5f) && y < H; y++) for (int x = (std::max)(0, (int)(cx - R0 * 1.5f)); x <= (int)(cx + R0 * 1.5f) && x < W; x++) {
            const float px = x + 0.5f - cx, py = y + 0.5f - cy; float d;
            if (sh == 1) d = fabsf((std::max)(fabsf(px), fabsf(py)) - R0 * 0.88f); else if (sh == 3) d = fabsf(sqrtf(px * px + py * py) - R0);
            else if (sh == 4) { const float u = fabsf(px + py) * 0.7071f, v = fabsf(px - py) * 0.7071f; d = (std::max)((std::min)(u, v), (std::max)(u, v) - R0 * 1.2f); }
            else d = fabsf((std::max)(fabsf(px) * 0.866f - (py + R0 * 0.12f) * 0.5f, py + R0 * 0.12f) - R0 * 0.55f);
            const float q = (std::max)(0.f, (std::min)(1.f, th - d + 0.5f)); const size_t i = (size_t)y * W + x; if (q > Ly.a[i]) { Ly.a[i] = q; Ly.g[i] = g; }
        }
    };
    for (int k = 0; k < na; k++) {
        const float cy = L.yMoves + (k + 0.5f) * rh; const bool h = k == hot;
        key(rows[k], cy, h ? 255 : 205); FxText(c, Ly, rows[k].name, npx, h ? FW_SEMIBOLD : FW_NORMAL, L.nx, cy, 0, h ? 255 : 236);
        if (h) FxDot(Ly, L.pad * 0.45f, cy, rh * 0.11f, 1.f, 255);
    }
    for (int i = 0; i < nc; i++) { const float cy = L.yFoot + (i + 0.5f) * rh; key(rows[na + i], cy, 150); FxText(c, Ly, rows[na + i].name, npx, FW_NORMAL, L.nx, cy, 0, 175); }
    FxFinish(c, Ly, (std::max)(2, (int)(rh * 0.10f)), 1.25f);
}
