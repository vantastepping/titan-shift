#include <windows.h>
#include <cstdint>
#include <cassert>
#include <cstdio>
struct V3{float x,y,z;};
struct PBone{char pad[32];V3 t;float extra;};
struct EmberPose { V3 joints[266],foot,eye;float vp[16];DWORD stamp; };
constexpr uintptr_t g_base=0x140000000,kRvaComponentVt=1,kRvaControllerVt=2;
#include "../src/eye_snapshot.inc"
int main(){
    static unsigned char ch[4096],ctl[4096],vis[512],inst[512],mesh[2048],palette[32];
    static PBone bones[289]; static float camera[76];
    EmberPose p={};
    *(uintptr_t*)(ch+0x8d0)=g_base+1;*(uint16_t*)(ch+68)=741;
    *(uintptr_t*)ctl=g_base+2;*(unsigned*)(mesh+0x590)=289;
    auto test=[&](){return EyeSnapshot((uintptr_t)ch,(uintptr_t)camera,p);};
    uintptr_t targets[]={(uintptr_t)ctl,(uintptr_t)vis,(uintptr_t)inst,(uintptr_t)mesh,(uintptr_t)palette,(uintptr_t)bones};
    unsigned char* links[]={ch+0xb00,ctl+0x308,vis+0x40,inst+0x130,mesh+0x568,palette+8};
    auto bad=VirtualAlloc(nullptr,16384,MEM_COMMIT|MEM_RESERVE,PAGE_NOACCESS);assert(bad);
    for(int i=0;i<6;i++)*(uintptr_t*)links[i]=targets[i];
    bones[221].t.x=42;camera[75]=123;
    for(int i=0;i<6;i++){
        *(uintptr_t*)links[i]=0;assert(!test());
        *(uintptr_t*)links[i]=(uintptr_t)bad;assert(!test());
        *(uintptr_t*)links[i]=targets[i];assert(test());
    }
    assert(p.joints[221].x==42 && p.vp[15]==123);
    assert(!EyeSnapshot((uintptr_t)bad,(uintptr_t)camera,p));
    assert(!EyeSnapshot((uintptr_t)ch,(uintptr_t)bad,p));
    VirtualFree(bad,0,MEM_RELEASE);
    puts("PASS missing and unreadable links, invalid actor/camera, restored model and joint data");
}
