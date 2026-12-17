#include <windows.h>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include "../src/balance.inc"
static uint8_t table[64],db[0xa48],rows[900*36];
static uint32_t ti;
static uintptr_t g_base=(uintptr_t)&ti,kRvaTypeTableIdx=0;
static uint8_t* DbPtr(){return db;}
static int kills=0;
static bool SlayByForm(uint8_t*){kills++;return true;}
static void HitShow(uint8_t*,const float(*)[3],int,float,float,uint32_t){}
static void Log(const char*,...){}
#include "../src/challenge.inc"
struct Dummy {
    alignas(16) uint8_t a[0xb10]{},ctl[0x370]{},g[0x2000]{};
    Dummy(int type,int size,int hp,bool has=true){
        *(uint8_t**)(a+0xb00)=ctl; *(uint8_t**)(ctl+0x360)=g;
        *(unsigned*)(ctl+0x1f4)=has?2048:0;
        *(unsigned short*)(a+68)=type;rows[type*36+33]=size;
        *(unsigned*)(a+0xd0)=hp;*(float*)(g+0x1cc4)=cur()=hp;
    }
    float& cur(){return *(float*)(g+0x1cc0);}
    void strike(){
        assert(ChallengeHit(a,nullptr,0,1)==1);
        for(int i=0;i<30;i++)assert(!ChallengeHit(a,nullptr,0,1));
    }
};
int main(){
    *(uint8_t**)(db+0xa40)=table; *(uint64_t*)(table+16)=900;
    *(uint8_t**)(table+32)=rows;
    Dummy s(510,3,75), l(501,4,125), boss(721,4,700), no(750,3,100,false);
    for(int i=1;i<=10;i++){
        ++g_moveSerial;
        if(i==1)s.strike();
        if(i<=3)l.strike();
        boss.strike();no.strike();
        assert(kills==(i<3?1:i<10?2:4));
        if(i==1)assert(l.cur()>83 && l.cur()<84 && boss.cur()==630);
    }
    ContactDamage d;
    d.hit(100);assert(!d.missing(150,false,700));assert(d.missing(300,false,700)==56);
    d.hit(400);assert(!d.missing(700,false,700));
    d.hit(2000);d.missing(2040,true,700);assert(!d.missing(2300,false,700));
    d.missing(4000,true,700);d.hit(4020);assert(!d.missing(4330,false,700));
    puts("PASS tiers, gauges, counter, per-move limit, contact damage and native damage suppression");
}
