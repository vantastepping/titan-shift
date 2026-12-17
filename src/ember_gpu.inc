#include "vfx_vsG.h"
#include "vfx_psG.h"
struct VfxV { float p[3], u, v, c[4], k; };
struct VfxCb { float vp[16], ctr[4], a[4], b[4], g[4], eye[4], rx[4], uy[4], fz[4], k[4], l[4], d[4]; };
static uint32_t g_vfxSeed=741; static volatile LONG g_vfxBad=0;
struct VRnd { uint32_t s; explicit VRnd(uint32_t k) { s = k * 2654435761u ^ g_vfxSeed; s ^= s >> 15; s *= 2246822519u; s ^= s >> 13; s |= 1u; (*this)(); } float operator()() { s ^= s << 13; s ^= s >> 17; s ^= s << 5; return (s >> 8) / 16777216.f; } float operator()(float a, float b) { return a + (b - a) * (*this)(); } };
static float VSm(float a, float b, float x) { float t = (x - a) / (b - a); t = t < 0.f ? 0.f : t > 1.f ? 1.f : t; return t * t * (3.f - 2.f * t); }
struct V3 { float x, y, z; }; static V3 operator+(V3 a, V3 b) { return { a.x + b.x, a.y + b.y, a.z + b.z }; } static V3 operator-(V3 a, V3 b) { return { a.x - b.x, a.y - b.y, a.z - b.z }; } static V3 operator*(V3 a, float k) { return { a.x * k, a.y * k, a.z * k }; }
static float VDot(V3 a, V3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; } static V3 VCross(V3 a, V3 b) { return { a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x }; } static float VLen(V3 a) { return sqrtf(VDot(a, a)); } static V3 VNorm(V3 a) { const float l = VLen(a); return l > 1e-5f ? a * (1.f / l) : V3{ 0, 1, 0 }; }
static V3 VDir(VRnd& r, float lo, float hi) { const float y = r(lo, hi), a = r(0.f, 6.28318f), c = sqrtf((std::max)(0.f, 1.f - y * y)); return { cosf(a) * c, y, sinf(a) * c }; }
static std::vector<VfxV> g_vv, g_vl; static std::vector<VfxV>* g_vo = &g_vv;      // g_vl: what is nearer than the ball of the explosion, drawn after the picture has been worked on
static V3 g_vEye, g_vR, g_vU, g_vF; static const size_t kVfxMax = 128;
static void VQuad(V3 a, V3 b, V3 c, V3 d, float u0, float u1, float v0, float v1, const float* col, float al, float k) {      // a,b at v0; c,d at v1
    if (g_vv.size() + g_vl.size() + 6 > kVfxMax) return; const VfxV q[4] = { { { a.x, a.y, a.z }, u0, v0, { col[0], col[1], col[2], al }, k }, { { b.x, b.y, b.z }, u1, v0, { col[0], col[1], col[2], al }, k }, { { c.x, c.y, c.z }, u0, v1, { col[0], col[1], col[2], al }, k }, { { d.x, d.y, d.z }, u1, v1, { col[0], col[1], col[2], al }, k } };
    for (int i : { 0, 1, 2, 2, 1, 3 }) g_vo->push_back(q[i]);
}
static void VSprite(V3 p, float r, const float* col, float al, float k) { const V3 x = g_vR * r, y = g_vU * r; VQuad(p - x - y, p + x - y, p - x + y, p + x + y, -1, 1, -1, 1, col, al, k); }
static void VRibbon(const V3* p, int n, float w0, float w1, const float* col, float al, float kind = 0.f) {      // w: half width of the whole bolt with its rim
    V3 s0 = {}, s1; for (int i = 0; i < n; i++) {
        const V3 t = p[i + 1 < n ? i + 1 : i] - p[i ? i - 1 : 0]; const V3 e = g_vEye - p[i]; s1 = VNorm(VCross(t, e)) * (std::min)(w0 + (w1 - w0) * i / (n - 1), 0.0155f * VLen(e));      // what comes at the camera does not grow into a beam
        if (i && VDot(s1, s0) < 0.f) s1 = s1 * -1.f;
        if (i) VQuad(p[i - 1] - s0, p[i - 1] + s0, p[i] - s1, p[i] + s1, -1, 1, (i - 1.f) / (n - 1), (float)i / (n - 1), col, al, kind); s0 = s1;
    }
}
struct VfxGpu {
    ID3D12Device* dev = nullptr; ID3D12RootSignature* rs = nullptr; ID3D12PipelineState *pG = nullptr, *pP = nullptr, *pN = nullptr; ID3D12DescriptorHeap *rtv = nullptr, *srv = nullptr; ID3D12Resource *sc = nullptr, *cl = nullptr; ID3D12GraphicsCommandList* cmd = nullptr; ID3D12Fence* fence = nullptr; HANDLE ev = nullptr; UINT64 val = 0;
    struct Fr { ID3D12CommandAllocator* al = nullptr; ID3D12Resource* up = nullptr; uint8_t* p = nullptr; UINT64 v = 0; } f[3]; UINT w = 0, h = 0, cw = 0, ch = 0, rs0 = 0, ss0 = 0, i = 0; DXGI_FORMAT fmt = DXGI_FORMAT_UNKNOWN; };
static VfxGpu g_vg; static const UINT kVfxCbSize = 1024;
template <class X> static void VRel(X*& x) { if (x) { x->Release(); x = nullptr; } }
static void VfxFree() {
    if (g_vg.fence && g_vg.ev && g_vg.val && g_vg.fence->GetCompletedValue() < g_vg.val) { g_vg.fence->SetEventOnCompletion(g_vg.val, g_vg.ev); WaitForSingleObject(g_vg.ev, 1500); }
    for (auto& f : g_vg.f) { if (f.up) f.up->Unmap(0, nullptr); VRel(f.up); VRel(f.al); } VRel(g_vg.cmd); VRel(g_vg.fence); VRel(g_vg.sc); VRel(g_vg.cl); VRel(g_vg.rtv); VRel(g_vg.srv); VRel(g_vg.pG); VRel(g_vg.pP); VRel(g_vg.pN); VRel(g_vg.rs); if (g_vg.ev) CloseHandle(g_vg.ev); VRel(g_vg.dev); g_vg = VfxGpu();
}
static bool VfxPso(const void* vs, size_t vn, const void* ps, size_t pn, DXGI_FORMAT fmt, bool geo, ID3D12PipelineState** out) {
    static const D3D12_INPUT_ELEMENT_DESC il[] = { { "P", 0, DXGI_FORMAT_R32G32B32_FLOAT, 0, 0, D3D12_INPUT_CLASSIFICATION_PER_VERTEX_DATA, 0 }, { "T", 0, DXGI_FORMAT_R32G32_FLOAT, 0, 12, D3D12_INPUT_CLASSIFICATION_PER_VERTEX_DATA, 0 }, { "C", 0, DXGI_FORMAT_R32G32B32A32_FLOAT, 0, 20, D3D12_INPUT_CLASSIFICATION_PER_VERTEX_DATA, 0 }, { "K", 0, DXGI_FORMAT_R32_FLOAT, 0, 36, D3D12_INPUT_CLASSIFICATION_PER_VERTEX_DATA, 0 } };
    D3D12_GRAPHICS_PIPELINE_STATE_DESC d = {}; d.pRootSignature = g_vg.rs; d.VS = { vs, vn }; d.PS = { ps, pn }; d.SampleMask = UINT_MAX; d.RasterizerState.FillMode = D3D12_FILL_MODE_SOLID; d.RasterizerState.CullMode = D3D12_CULL_MODE_NONE; d.RasterizerState.DepthClipEnable = FALSE; d.PrimitiveTopologyType = D3D12_PRIMITIVE_TOPOLOGY_TYPE_TRIANGLE; d.NumRenderTargets = 1; d.RTVFormats[0] = fmt; d.SampleDesc.Count = 1; if (geo) d.InputLayout = { il, 4 };
    D3D12_RENDER_TARGET_BLEND_DESC& b = d.BlendState.RenderTarget[0]; b.RenderTargetWriteMask = D3D12_COLOR_WRITE_ENABLE_ALL; b.BlendEnable = geo; b.SrcBlend = D3D12_BLEND_ONE; b.DestBlend = D3D12_BLEND_INV_SRC_ALPHA; b.BlendOp = D3D12_BLEND_OP_ADD; b.SrcBlendAlpha = D3D12_BLEND_ZERO; b.DestBlendAlpha = D3D12_BLEND_ONE; b.BlendOpAlpha = D3D12_BLEND_OP_ADD;      // colour: one over the other, alpha as it was
    return SUCCEEDED(g_vg.dev->CreateGraphicsPipelineState(&d, __uuidof(ID3D12PipelineState), (void**)out));
}
static bool VfxInit(ID3D12Device* dev, UINT w, UINT h, DXGI_FORMAT fmt) {
    if (g_vg.dev == dev && g_vg.w == w && g_vg.h == h && g_vg.fmt == fmt) return true; VfxFree(); VfxGpu& g = g_vg; g.dev = dev; dev->AddRef(); g.w = w; g.h = h; g.fmt = fmt; g.cw = (w + 2) / 3; g.ch = (h + 2) / 3; const DXGI_FORMAT cf = DXGI_FORMAT_R16G16B16A16_FLOAT; bool ok = true;
    ok = ok && SUCCEEDED(dev->CreateRootSignature(0, g_vsG, sizeof(g_vsG), __uuidof(ID3D12RootSignature), (void**)&g.rs));
    ok = ok && VfxPso(g_vsG, sizeof(g_vsG), g_psG, sizeof(g_psG), fmt, true, &g.pG);
    D3D12_DESCRIPTOR_HEAP_DESC hd = {}; hd.NumDescriptors = 4; hd.Type = D3D12_DESCRIPTOR_HEAP_TYPE_RTV; ok = ok && SUCCEEDED(dev->CreateDescriptorHeap(&hd, __uuidof(ID3D12DescriptorHeap), (void**)&g.rtv)); hd.NumDescriptors = 2; hd.Type = D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV; hd.Flags = D3D12_DESCRIPTOR_HEAP_FLAG_SHADER_VISIBLE; ok = ok && SUCCEEDED(dev->CreateDescriptorHeap(&hd, __uuidof(ID3D12DescriptorHeap), (void**)&g.srv));
    if (ok) {
        g.rs0 = dev->GetDescriptorHandleIncrementSize(D3D12_DESCRIPTOR_HEAP_TYPE_RTV); g.ss0 = dev->GetDescriptorHandleIncrementSize(D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV); D3D12_CPU_DESCRIPTOR_HANDLE s = g.srv->GetCPUDescriptorHandleForHeapStart(), r = g.rtv->GetCPUDescriptorHandleForHeapStart();
        D3D12_HEAP_PROPERTIES hp = {}; hp.Type = D3D12_HEAP_TYPE_UPLOAD; D3D12_RESOURCE_DESC d = {}; d.Dimension = D3D12_RESOURCE_DIMENSION_BUFFER; d.Width = kVfxCbSize + kVfxMax * sizeof(VfxV); d.Height = 1; d.DepthOrArraySize = 1; d.MipLevels = 1; d.SampleDesc.Count = 1; d.Layout = D3D12_TEXTURE_LAYOUT_ROW_MAJOR; D3D12_RANGE none = { 0, 0 };
        for (auto& f : g.f) ok = ok && SUCCEEDED(dev->CreateCommandAllocator(D3D12_COMMAND_LIST_TYPE_DIRECT, __uuidof(ID3D12CommandAllocator), (void**)&f.al)) && SUCCEEDED(dev->CreateCommittedResource(&hp, D3D12_HEAP_FLAG_NONE, &d, D3D12_RESOURCE_STATE_GENERIC_READ, nullptr, __uuidof(ID3D12Resource), (void**)&f.up)) && SUCCEEDED(f.up->Map(0, &none, (void**)&f.p));
        ok = ok && SUCCEEDED(dev->CreateCommandList(0, D3D12_COMMAND_LIST_TYPE_DIRECT, g.f[0].al, nullptr, __uuidof(ID3D12GraphicsCommandList), (void**)&g.cmd)) && SUCCEEDED(dev->CreateFence(0, D3D12_FENCE_FLAG_NONE, __uuidof(ID3D12Fence), (void**)&g.fence)); if (ok) { g.cmd->Close(); g.ev = CreateEventA(nullptr, FALSE, FALSE, nullptr); ok = g.ev != nullptr; }
    }
    Log("vfx: drawing into the game's picture %ux%u format %d: %s", w, h, (int)fmt, ok ? "ready" : "NOT available"); if (!ok) { VfxFree(); InterlockedExchange(&g_vfxBad, 1); } return ok;
}
static D3D12_RESOURCE_BARRIER VBar(ID3D12Resource* r, D3D12_RESOURCE_STATES a, D3D12_RESOURCE_STATES b) { D3D12_RESOURCE_BARRIER x = {}; x.Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; x.Transition.pResource = r; x.Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES; x.Transition.StateBefore = a; x.Transition.StateAfter = b; return x; }
// Geometry pass only. Use the existing shader pair, no scene copy or bloom textures.
static void EmberSubmit(ID3D12Device* dev,ID3D12CommandQueue* q,ID3D12Resource* bb,const VfxCb& cb){
    const auto d=bb->GetDesc();
    VfxGpu& g=g_vg;
    if(g.dev && (g.dev!=dev || g.fmt!=d.Format || g.w!=d.Width || g.h!=d.Height)
        && g.fence->GetCompletedValue()<g.val) return;
    if(!VfxInit(dev,(UINT)d.Width,d.Height,d.Format)) return;
    g.i=(g.i+1)%3; auto& f=g.f[g.i];
    if(f.v && g.fence->GetCompletedValue()<f.v) return;
    auto* cmd=g.cmd;
    if(FAILED(f.al->Reset()) || FAILED(cmd->Reset(f.al,g.pG))) return;
    memcpy(f.p,&cb,sizeof(cb));
    const UINT bytes=(UINT)(g_vv.size()*sizeof(VfxV));
    memcpy(f.p+kVfxCbSize,g_vv.data(),bytes);
    auto r=g.rtv->GetCPUDescriptorHandleForHeapStart(); r.ptr+=g.i*g.rs0;
    dev->CreateRenderTargetView(bb,nullptr,r);
    auto va=f.up->GetGPUVirtualAddress();
    cmd->SetGraphicsRootSignature(g.rs);
    cmd->SetGraphicsRootConstantBufferView(0,va);
    cmd->IASetPrimitiveTopology(D3D_PRIMITIVE_TOPOLOGY_TRIANGLELIST);
    D3D12_VIEWPORT vp={0,0,(float)g.w,(float)g.h,0,1};
    D3D12_RECT rect={0,0,(LONG)g.w,(LONG)g.h};
    cmd->RSSetViewports(1,&vp); cmd->RSSetScissorRects(1,&rect);
    auto b=VBar(bb,D3D12_RESOURCE_STATE_PRESENT,D3D12_RESOURCE_STATE_RENDER_TARGET);
    cmd->ResourceBarrier(1,&b); cmd->OMSetRenderTargets(1,&r,FALSE,nullptr);
    const D3D12_VERTEX_BUFFER_VIEW vb={va+kVfxCbSize,bytes,sizeof(VfxV)};
    cmd->IASetVertexBuffers(0,1,&vb); cmd->DrawInstanced((UINT)g_vv.size(),1,0,0);
    std::swap(b.Transition.StateBefore,b.Transition.StateAfter);cmd->ResourceBarrier(1,&b);
    if(FAILED(cmd->Close())) {g_vfxBad=1;return;}
    ID3D12CommandList* lists[]={cmd};q->ExecuteCommandLists(1,lists);
    if(FAILED(q->Signal(g.fence,++g.val))) g_vfxBad=1;
    f.v=g.val;
}
