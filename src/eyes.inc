#include "ember_gpu.inc"
static bool g_cyanOn=true;
static volatile LONG64 g_greenUntil=0;
static void RoarEyesStart(){
    InterlockedExchange64(&g_greenUntil,(LONG64)GetTickCount64()+60000);
}
static float EyeIntensity(bool cyan, LONG64 now){
    if(cyan)return g_cyanOn?1.f:0.f;
    const LONG64 left=InterlockedCompareExchange64(&g_greenUntil,0,0)-now;
    if(left<=0)return 0.f;
    if(left>=5000)return 1.f;
    float t=float(left)/5000.f;
    return t*t*(3.f-2.f*t);
}
struct EmberPose { V3 joints[266],foot,eye;float vp[16];DWORD stamp; };
static SRWLOCK emberLock=SRWLOCK_INIT;
static EmberPose emberPose={};
#include "eye_snapshot.inc"
static void EmberCapture(const float* camera){
    uint8_t* ch=g_tfEren;
    if(!ch||g_follow!=ch||!EyeIntensity(Berserk(),GetTickCount64()))return;
    EmberPose p={};
    if(!EyeSnapshot((uintptr_t)ch,(uintptr_t)camera,p) || ch!=g_tfEren || ch!=g_follow)return;
    p.stamp=GetTickCount();
    if(TryAcquireSRWLockExclusive(&emberLock)){emberPose=p;ReleaseSRWLockExclusive(&emberLock);}
}
static void EmberMesh(const EmberPose& pose,bool rage,float intensity){
    auto p=pose.joints;
    if(!(VLen(p[8]-pose.foot)<2500 && VLen(p[221]-p[222])>50 && VLen(p[221]-p[222])<115))return;
    V3 front=VNorm((p[221]+p[222])*.5f-p[8]);
    const float cyan[]={0.f,.58f,1.f},ice[]={.49f,1.f,1.f};
    const float green[]={.015f,1.f,.13f},mint[]={.30f,1.f,.43f};
    for(int i=0;i<2;i++){
        V3 center=p[221+i],toward=VNorm(pose.eye-center);
        V3 outer=p[227+i],inner=p[225+i];
        V3 up=p[223+i]-p[229+i],along=outer-inner;
        float width=VLen(along),height=VLen(up);
        if(!(width>12 && width<60 && height>2 && height<40 && VLen(center-p[8])<190))continue;
        float a=intensity*VSm(.05f,.56f,VDot(toward,front))*VSm(-.08f,.52f,VDot(toward,VNorm(front+VNorm(along)*.55f)));
        if(a<.01f)continue;
        V3 x=along*.5f,y=up*.5f;
        auto light=[&](float w,float h,const float* color,float strength){
            V3 u=x*w,v=y*h;
            VQuad(center-u-v,center+u-v,center-u+v,center+u+v,-1,1,-1,1,color,a*strength,1.f);
        };
        light(2.8f,3.4f,rage?cyan:green,.36f);
        light(1.7f,1.55f,rage?cyan:green,1.1f);
        light(1.27f,.92f,rage?ice:mint,1.55f);
    }
}
static void EmberFrame(IDXGISwapChain* sc,UINT flags){
    if(!EyeIntensity(Berserk(),GetTickCount64()) || g_vfxBad || (flags&DXGI_PRESENT_TEST))return;
    static volatile LONG busy=0;
    if(InterlockedExchange(&busy,1))return;
    struct Unlock {volatile LONG* value;~Unlock(){InterlockedExchange(value,0);}} done{&busy};
    EmberPose pose={};
    AcquireSRWLockShared(&emberLock);pose=emberPose;ReleaseSRWLockShared(&emberLock);
    if(!pose.stamp || GetTickCount()-pose.stamp>160)return;
    g_vEye=pose.eye;g_vv.clear();const bool rage=Berserk();EmberMesh(pose,rage,EyeIntensity(rage,GetTickCount64()));
    if(g_vv.empty())return;
    ID3D12CommandQueue* q=PresentQueue(sc);
    if(!q)return;
    IDXGISwapChain3* chain=nullptr;
    if(FAILED(sc->QueryInterface(IID_PPV_ARGS(&chain))))return;
    ID3D12Resource* bb=nullptr;
    auto hr=chain->GetBuffer(chain->GetCurrentBackBufferIndex(),IID_PPV_ARGS(&bb));
    chain->Release();if(FAILED(hr))return;
    ID3D12Device* dev=nullptr;
    if(SUCCEEDED(bb->GetDevice(IID_PPV_ARGS(&dev)))){
        VfxCb cb={};memcpy(cb.vp,pose.vp,64);
        EmberSubmit(dev,q,bb,cb);
        dev->Release();
    }
    bb->Release();
}
