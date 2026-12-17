static bool g_emberOn=true;
// Soldier's Dance: the story actor is 740. Both 740 and 741 use profile 357,
// model 87. The story actor's visual override was 30 (slots 0 and 7).
// Follow the game's appearance command, scoped to the local player instance.
// No modification of shared assets, type rows, mission flags or the AI actor.
static bool VariantSitesOK(){
    struct Site { unsigned rva; unsigned char bytes[8]; };
    static const Site sites[]={
        {0x34de810,{0x48,0x89,0x5c,0x24,0x10,0x48,0x89,0x6c}},
        {0x34de8c0,{0x4c,0x89,0x4c,0x24,0x20,0x44,0x88,0x44}},
        {0x34dfeb0,{0x4c,0x8b,0xdc,0x49,0x89,0x5b,0x10,0x49}},
        {0xf78b30,{0x40,0x55,0x57,0x41,0x55,0x41,0x56,0x41}},
        {0x2a30330,{0x40,0x53,0x48,0x83,0xec,0x20,0x48,0x8b}},
        {0x3461a10,{0xf6,0x81,0xf1,0,0,0,2,0x74}},
        {0x2a2b360,{0x88,0x91,0x54,2,0,0,0xc3,0xcc}}
    };
    for(const auto& s:sites)if(memcmp((void*)(g_base+s.rva),s.bytes,8))return false;
    return true;
}
static void ErenVariantTick(){ // spawner thread, once per game update
    using Ptr=uint8_t*;
    using Get=Ptr(*)(Ptr);
    using Model=Ptr(*)(Ptr,uint16_t);
    using Request=void(*)(Ptr,uint16_t,uint8_t,Ptr);
    using Lookup=Ptr(*)(Ptr,uint16_t,uint8_t,unsigned);
    using Assign=unsigned(*)(Ptr,unsigned,Ptr,Ptr);
    using SetVariant=void(*)(Ptr,uint8_t);
    static Ptr owner=nullptr,active=nullptr;
    static DWORD retry=0,deadline=0;
    static bool requested=false,blocked=false;
    if(!g_emberOn||blocked)return;
    Ptr a=g_tfEren;
    if(owner!=a){owner=a;active=nullptr;requested=false;retry=0;}
    bool want=g_drive && g_transformed && Berserk();
    if(!want) {requested=false;retry=0;if(!active)return;}
    if(!a || a!=g_atkEren)return;
    const DWORD now=GetTickCount();
    if(want && (active || (retry && (LONG)(now-retry)<0)))return;
    retry=now+150;
    __try {
        if(*(uintptr_t*)(a+0x8d0)!=g_base+kRvaComponentVt || *(uint16_t*)(a+0x44)!=741)return;
        Ptr ctl=*(Ptr*)(a+0xb00);
        if(!ctl || *(uintptr_t*)ctl!=g_base+kRvaControllerVt)return;
        Ptr vis=*(Ptr*)(ctl+0x308);
        if(!vis)return; if(!VariantSitesOK()){blocked=true;Log("variant: incompatible visual or build");return;}
        Ptr instance=((Get)(g_base+0x2a30330))(vis);
        if(!instance || *(uint16_t*)(instance+0x120)!=87 || *(uint16_t*)(instance+0x122)!=357)return;
        Ptr target=((Get)(g_base+0x3461a10))(instance);
        if(!target)return;
        if(!want && (active!=target || vis[0x254]!=30)){active=nullptr;return;}
        if(want && vis[0x254]!=255)return; // respect an existing story or mod override
        Ptr db=DbPtr(),ctx=*(Ptr*)(g_base+0x3f66af8);
        if(!db||!ctx||!*(Ptr*)(ctx+8))return;
        Ptr palettes=*(Ptr*)(db+0x910),models=*(Ptr*)(db+0x908);
        if(!palettes||!models)return;
        Ptr model=((Model)(g_base+0x34de810))(models,87);
        if(!model||!*(Ptr*)(model+0x28))return;
        unsigned count=*(unsigned*)(*(Ptr*)(model+0x28)+0x10);
        if(count!=20 || *(unsigned*)(target+0x330)<count){blocked=true;Log("variant: unexpected slot layout %u",count);return;}
        Ptr body=nullptr,face=nullptr;
        if(want){
            Lookup lookup=(Lookup)(g_base+0x34dfeb0);
            body=lookup(palettes,357,30,0);
            face=lookup(palettes,357,30,7);
            if(!body||!face){
                if(!requested){
                    requested=true;deadline=now+6000;
                    Log("variant: requesting Eren 357/30");
                    ((Request)(g_base+0x34de8c0))(palettes,357,30,model);
                }else if((LONG)(now-deadline)>=0){
                    Log("variant: textures unavailable in this mission");
                    retry=now+120000;
                }
                return;
            }
        }
        Assign set=(Assign)(g_base+0xf78b30);
        Ptr render=*(Ptr*)(ctx+8);
        ((SetVariant)(g_base+0x2a2b360))(vis,want?30:255);
        unsigned hits0=set(target,0,body,render);
        unsigned hits7=set(target,7,face,render);
        active=want?target:nullptr;
        Log("variant: Eren 357/30 slots 0 and 7 %s, results %u/%u",want?"applied":"cleared",hits0,hits7);
    }__except(EXCEPTION_EXECUTE_HANDLER){
        blocked=true;Log("variant: native appearance call failed, disabled for session");
    }
}
