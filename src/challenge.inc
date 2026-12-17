// One hit per target per accepted input, including multi-window moves.
static unsigned g_moveSerial=0;
struct FightTarget {
    uint8_t *actor, *ctl, *gauge;
    unsigned type, serial, count;
    DWORD at;
};
static FightTarget g_targets[768];
static unsigned g_nextTarget=0;
static unsigned TitanSize(unsigned type) {
    __try {
        auto db=DbPtr(); if (!db) return 0;
        auto ti=*(uint32_t*)(g_base+kRvaTypeTableIdx);
        auto tbl=*(uint8_t**)(db+0xa40+(uintptr_t)ti*8);
        if (!tbl || type>=*(uint64_t*)(tbl+0x10)) return 0;
        auto data=*(uint8_t**)(tbl+0x20);
        return data ? data[type*36+33] : 0;
    } __except(EXCEPTION_EXECUTE_HANDLER) {return 0;}
}
static int ChallengeHit(uint8_t* c,const float (*bones)[3],int bn,float big) {
    auto ctl=*(uint8_t**)(c+0xb00);
    auto gauge=*(uint8_t**)(ctl+0x360);
    unsigned type=*(uint16_t*)(c+0x44);
    DWORD now=GetTickCount();
    FightTarget* b=nullptr;
    for(auto& e:g_targets) if(e.actor==c && e.ctl==ctl && e.gauge==gauge && e.type==type) { b=&e;break; }
    if(!b) {
        b=&g_targets[g_nextTarget++%768];
        *b={c,ctl,gauge,type,g_moveSerial-1,0,now};
    }
    if(b->serial==g_moveSerial)return 0;
    if(now-b->at>60000u)b->count=0;
    b->serial=g_moveSerial;b->at=now;
    unsigned mx=*(uint32_t*)(c+0xd0), size=TitanSize(type);
    int hits=ErenHits(type,size,mx,*(float*)(c+0x30));
    float* cur=nullptr;
    if(gauge && (*(uint32_t*)(ctl+0x1f4)&0x800) && mx>1 && mx<10000000) {
        for(int j=0;j<10;j++) if(!gauge[0x1ce8+j*44]) {
            auto v=(float*)(gauge+0x1cc0+j*44);
            if(v[1]==(float)mx && v[0]>=0.f && v[0]<=v[1]) {
                if(v[0]==0.f)return 0;
                cur=v;break;
            }
        }
    }
    float amount=(float)mx/hits;
    bool finish=cur ? *cur<=amount+.01f : ++b->count>=(unsigned)hits;
    const float shown=finish && cur ? *cur : amount;
    if(finish) {
        if(!SlayByForm(c))return 0;
        b->count=0;
    } else if(cur) *cur-=amount;
    HitShow(c,bones,bn,big,finish?1.f:1.f/hits,shown>=1.f && shown<10000000.f?(uint32_t)(shown+.5f):0);
    Log("challenge: type %u size %u max %u hits %d remaining %.1f%s",type,size,mx,hits,finish?0.f:cur?*cur:-1.f,cur?"":" (counter)");
    return 1;
}
