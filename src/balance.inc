static int g_largeHits=3, g_bossHits=10;
static float g_erenRegen=.0025f, g_contact=.08f;
struct ContactDamage {
    DWORD last=0, pending=0, nativeAt=0;
    bool waiting=false, recent=false, native=false;
    void hit(DWORD now) {
        if (recent && now-last<1200u) return;
        recent=true; last=now;
        if (native && now-nativeAt<250u) return;
        waiting=true; pending=now;
    }
    float missing(DWORD now, bool tookDamage, float full) {
        if (tookDamage) { nativeAt=now; native=true; waiting=false; }
        if (!waiting || now-pending<180u) return 0;
        waiting=false;
        return full*g_contact;
    }
};
static ContactDamage g_contactDamage;
static int ErenHits(unsigned type,unsigned size,unsigned maxHp,float height) {
    if (type>=696 || size==5 || maxHp>=300) return g_bossHits;
    if (size==4 || (size!=2 && size!=3 && !(height>0 && height<1800))) return g_largeHits;
    return 1;
}
