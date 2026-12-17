static bool g_thunderOn=true;
static int g_thunderVolume=18;
static std::vector<char> g_thunder;
static void ThunderLoad(){
    if(!g_thunderOn)return;
    FILE* f=nullptr;
    if(fopen_s(&f,DataPath("Thunder.wav"),"rb")||!f){Log("thunder: Thunder.wav missing");return;}
    fseek(f,0,SEEK_END);long n=ftell(f);rewind(f);
    if(n>44 && n<=8000000){
        g_thunder.resize(n);
        char* b=g_thunder.data();
        if(fread(b,1,n,f)!=(size_t)n||memcmp(b,"RIFF",4)||memcmp(b+8,"WAVEfmt ",8)||memcmp(b+36,"data",4)
           ||*(uint16_t*)(b+20)!=1||*(uint16_t*)(b+34)!=16||*(uint32_t*)(b+40)>(unsigned)n-44)g_thunder.clear();
        else for(long i=44;i+1<n;i+=2){int16_t s;memcpy(&s,b+i,2);s=(int16_t)(s*g_thunderVolume/100);memcpy(b+i,&s,2);}
    }
    fclose(f);Log("thunder: %lu bytes loaded at %d percent",(unsigned long)g_thunder.size(),g_thunderVolume);
}
static void ThunderStrike(){
    if(!g_thunder.empty()){
        BOOL ok=PlaySoundA(g_thunder.data(),nullptr,SND_MEMORY|SND_ASYNC|SND_NODEFAULT);
        Log("thunder: %s",ok?"started":"audio device unavailable");
    }
}
