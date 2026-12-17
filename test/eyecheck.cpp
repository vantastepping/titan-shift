#include <windows.h>
#include <d3d12.h>
#include <dxgi1_4.h>
#include <cstdio>
#include <vector>
#include <cmath>
#include <algorithm>
#define Log printf
#include "../src/ember_gpu.inc"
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
int main(){
 EmberPose pose={};
 for(int i=0;i<2;i++){
  float side=i?-1:1;
  pose.joints[221+i]={87,-38,41*side};
  pose.joints[223+i]={87,-48,42*side};
  pose.joints[225+i]={87,-34,28*side};
  pose.joints[227+i]={75,-41,57*side};
  pose.joints[229+i]={83,-27,42*side};
 }
 pose.eye={1000,-400,0};EmberMesh(pose,false,1.f);
 printf("Front %zu vertices\n",g_vv.size());if(g_vv.size()!=36)return 1;
 if(g_vv[0].c[1]<=g_vv[0].c[2])return 2;
 RoarEyesStart();LONG64 end=g_greenUntil;
 if(EyeIntensity(false,end-60000)!=1.f||EyeIntensity(false,end-5000)!=1.f||EyeIntensity(false,end-2500)!=.5f||EyeIntensity(false,end)!=0.f||EyeIntensity(true,end)!=1.f)return 3;
 g_greenUntil-=20000;RoarEyesStart();if(g_greenUntil<end)return 4;
 g_vv.clear();EmberMesh(pose,true,1.f);if(g_vv[0].c[2]<=g_vv[0].c[1])return 5;
 g_vv.clear();EmberMesh(pose,false,0.f);if(!g_vv.empty())return 6;
 puts("Green, timer, fade, refresh, cyan and expiration passed");
 g_vv.clear();pose.eye={-1000,400,0};EmberMesh(pose,false,1.f);
 printf("Rear %zu vertices\n",g_vv.size());return !g_vv.empty();
}
