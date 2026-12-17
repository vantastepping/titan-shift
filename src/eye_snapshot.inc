// Camera updates can overlap model teardown. Copy from our own process
// through Windows so an unreadable link just drops the frame.
static bool EyeCopy(uintptr_t base,size_t off,void* dst,size_t n){
    if(base<65536 || base>0x7fffffffffffULL-off-n)return false;
    SIZE_T copied=0;
    return ReadProcessMemory(GetCurrentProcess(),(const void*)(base+off),dst,n,&copied) && copied==n;
}
static uintptr_t EyeLink(uintptr_t base,size_t off){
    uintptr_t v=0;
    return EyeCopy(base,off,&v,sizeof(v))?v:0;
}
static bool EyeSnapshot(uintptr_t ch,uintptr_t cam,EmberPose& p){
    uint16_t type=0;
    if(EyeLink(ch,0x8d0)!=g_base+kRvaComponentVt ||
       !EyeCopy(ch,0x44,&type,sizeof(type)) || type!=741)return false;
    const auto ctl=EyeLink(ch,0xb00);
    if(!ctl || EyeLink(ctl,0)!=g_base+kRvaControllerVt)return false;
    const auto vis=EyeLink(ctl,0x308), inst=EyeLink(vis,0x40), mesh=EyeLink(inst,0x130);
    unsigned count=0;
    if(!mesh || !EyeCopy(mesh,0x590,&count,sizeof(count)) || count!=289)return false;
    const auto palette=EyeLink(mesh,0x568), w=EyeLink(palette,8);
    PBone face[231-213], lids[4], head;
    if(!w || !EyeCopy(w,8*sizeof(PBone),&head,sizeof(head)) ||
       !EyeCopy(w,213*sizeof(PBone),face,sizeof(face)) ||
       !EyeCopy(w,262*sizeof(PBone),lids,sizeof(lids)) ||
       !EyeCopy(ch,0x60,&p.foot,12) || !EyeCopy(cam,0,&p.eye,12) ||
       !EyeCopy(cam,60*sizeof(float),p.vp,sizeof(p.vp)))return false;
    if(EyeLink(ch,0xb00)!=ctl || EyeLink(ctl,0x308)!=vis ||
       EyeLink(vis,0x40)!=inst || EyeLink(inst,0x130)!=mesh ||
       EyeLink(mesh,0x568)!=palette || EyeLink(palette,8)!=w)return false;
    memcpy(&p.joints[8],&head.t,12);
    for(int i=213;i<=230;i++)memcpy(&p.joints[i],&face[i-213].t,12);
    for(int i=262;i<=265;i++)memcpy(&p.joints[i],&lids[i-262].t,12);
    return true;
}
