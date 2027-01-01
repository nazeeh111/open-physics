// Two five-cycles of bases and two isolated bases, up to the dihedral actions.
#define FORWARD
#define ORDER
#define STRONG12
#define main standard_completion
#include "complete.cpp"
#undef main

struct PairSearch: Solve {
    static constexpr M pa=31,pb=pa<<10,isolated=63u<<20;
    struct Counts{int p,c,s;};
    static constexpr Counts roles[]={
        {0,0,1},{1,0,0},{0,0,2},{1,0,1},{2,0,0},{0,1,0},
        {1,0,2},{2,0,1},{0,1,1},{1,1,0}
    };
    int chosen;
    int index(M neighbours,M opposite) const {
        int p=len(neighbours&opposite),c=len(neighbours&(opposite<<5));
        int h=len(neighbours&isolated);
        if(!neighbours)return -1;
        for(int j=0;j<10;j++){
            auto row=roles[j];
            if(row.p==p&&row.c==c&&row.s==h)return j;
        }
        return 10;
    }
    bool roles_ok(State& s)const{
        if(chosen>=10)return true;
        EACH(v,pa|pb){
            int i=id(v);
            M other=i<10?pb:pa;
            M fixed=g[i]^base[i];
            if(index(fixed,other)>chosen)return false;
            M lost=0;
            for(M group:{other,other<<5,isolated})if(M z=group&s.allowed[i]){
                if(index(fixed|bit(id(z)),other)>chosen)lost|=group;
            }
            erase(s,i,lost);
        }
        return true;
    }
    bool costs(State& s,M& need)const{
        // Additional edges to a shared ray use two places.
        constexpr int cost1[]={0,15553,31105,33729,36353,41000};
        constexpr int cost2[]={31105,53473,62210};
        int allowance[26],total=0;
        for(int i=0;i<n;i++){
            if(s.used[i]>6)return false;
            int room=6-s.used[i];
            EACH(k,g[i]^base[i]){
                int j=id(k);
                room=min(room,8+freq[i]+freq[j]-s.used[i]-s.used[j]);
            }
            if(room<0)return false;
            allowance[i]=room;
            if(room<2)erase(s,i,room?large:low(n));
        }
        int val[26];
        for(int i=0;i<n;i++){
            int r=allowance[i],a=min(r,len(s.allowed[i]&~large));
            int b=min((r-a)/2,len(s.allowed[i]&large));
            int m=len(g[i]^base[i])+a+b;
            assert(m<=(freq[i]==1?5:2));
            val[i]=freq[i]==1?cost1[m]:cost2[m];
            total+=val[i];
        }
        if(total<1000000)return false;
        EACH(x,large){
            int i=id(x);
            if(g[i]==base[i]&&total-val[i]+cost2[0]<1000000)need|=bit(i);
        }
        return true;
    }
    void prune_twins(State& s)const{
        bool changed;
        do{
            changed=false;
            for(int r=0;r<ntwin;r++){
                auto [i,j]=twin[r];
                M m=s.allowed[i]|(g[i]^base[i]);
                if(m&&(s.allowed[j]&low(id(m)+1))){
                    erase(s,j,low(id(m)+1));changed=true;
                }
            }
            M h=s.allowed[20]|(g[20]^base[20]);
            if(h&&(s.allowed[23]&low(min(20,id(h))))){
                erase(s,23,low(min(20,id(h))));changed=true;
            }
        }while(changed);
    }
    void go(State s){
        if(++visited>cap){hard=true;return;}
        M need;
        if(!power(s,need)){token(0xfffffffbu);return;}
        if(!roles_ok(s)){token(0xfffffff9u);return;}
        if(!costs(s,need)){token(0xfffffff8u);return;}
        prune_twins(s);
        Clause z;
        auto offer=[&](int i,M choices,M word){
            int cost=len(choices);
            if(cost<z.k)z={cost,choices,i,word};
        };
        EACH(q,need){
            int i=id(q);
            offer(i,s.allowed[i],0x40000000u+M(i));
        }
        for(int k=0;k<ntwin&&z.k;k++){
            auto [i,j]=twin[k];M has=g[j]^base[j];
            if(!has)continue;
            M before=low(id(has));
            if((g[i]^base[i])&before)continue;
            offer(i,before&s.allowed[i],0x60000000u+M(i*32+j));
        }
        if(M m=(g[23]^base[23])&low(20)){
            M before=low(id(m)+1);
            if(!((g[20]^base[20])&before))
                offer(20,before&s.allowed[20],0x70000000u+M(20*32+23));
        }
        if(z.k>1)mark(s,low(t),low(n),0,0,z);
        if(z.k==1000){++countlog.candidates;output();hard=true;return;}
        token(z.proof);
        if(!z.k)return;
        auto choose=[&](int x,int y){
            auto saved=a.record();
            if(!a.more(x,y,g)){
                token(0);++countlog.phase;
            }else{
                State w=s;attach(w,x,y);
                if(!restrict_at(w,x)||!restrict_at(w,y))token(BAD);
                else go(w);
                g[x]^=bit(y);g[y]^=bit(x);
            }
            a.undo(saved);
            erase(s,x,bit(y));
        };
        if(z.degree>=0){
            EACH(q,z.marks){choose(z.degree,id(q));if(hard)return;}
        }else{
            EACH(q,z.marks){
                int i=id(q);
                EACH(p,s.allowed[i]&z.marks&~low(i)){choose(i,id(p));if(hard)return;}
            }
        }
    }
    void prove(int role){
        chosen=role;
        uint16_t buf[12]={32+2048,3+32*4+1024*5};
        for(int j=0;j<10;j++){
            int off=6+(j/5)*10;
            int x=off+j%5,y=off+5+j%5,z=off+5+(j+1)%5;
            buf[2+j]=x+32*min(y,z)+1024*max(y,z);
        }
        setup(26,12,buf);assert(ntwin==6&&isolate==6);
        State s{};
        assert(root(s));
        auto join=[&](int i,int j){
            assert(s.allowed[i]&bit(j));attach(s,i,j);
            assert(restrict_at(s,i)&&restrict_at(s,j));
        };
        if(role>=10){
            const char* matching[]={"00","0012","0022","001224","001233","00122431","0012243143"};
            for(const char* p=matching[role-10];*p;p+=2)join(5+p[0]-'0',15+p[1]-'0');
        }
        for(int i=5;i<10;i++)erase(s,i,31u<<15);
        if(role<10){
            auto [p,c,h]=roles[role];
            M pick=(p?bit(10):0)|(p==2?bit(12):0)|(c?(p?bit(18):bit(15)):0)
                  |(h?bit(20):0)|(h==2?bit(23):0);
            assert(index(pick,pb)==role);
            erase(s,0,~pick);
            EACH(q,pick)join(0,id(q));
        }
        if(!a.root(n,g))token(0);
        else go(s);
        fprintf(stderr,"case %d nodes %llu signs %llu open %d words %zu seconds %.2f\n",
                role,(unsigned long long)visited,(unsigned long long)countlog.phase,int(hard),trace.size(),elapsed());
        finish(hard);
    }
};
static PairSearch instance;
int main(int argc,char**argv){
    assert(argc==4);
    int ordinal=atoi(argv[1]);assert(ordinal>=0&&ordinal<17);
    cap=atoi(argv[2]);assert(cap<=100000000);
    dump=gzopen(argv[3],"wb2");assert(dump);gzbuffer(dump,262144);
    instance.prove(ordinal);
    assert(gzclose(dump)==Z_OK);
    return instance.hard?2:0;
}
