// Proof reader for the two-pentagon case. Share the preorder reader,
// labelled graph storage and path-sign eliminator with the ordinary reader.
#define main ordinary_cover_main
#include "cover.cpp"
#undef main

namespace {
constexpr int n=26, nb=12;
constexpr M full=(1u<<26)-1;
constexpr M priv=31u|(31u<<10), centre=priv<<5;
constexpr M isolated=63u<<20;
struct Possible {
    M m[n]{};
    void erase(int i,M ban) {
        LOOP(j,m[i]&ban)m[pick(j)]&=~b(i);
        m[i]&=~ban;
    }
};
struct Check : Verify {
    int mode=0;
    M frequencies[n]{};
    U angle=0,degree=0,terminal=0,cases=0;
    // Representative outside-neighbour sets of private ray 0.
    static constexpr M labels[]={
        1u<<20,1u<<10,9u<<20,(1u<<10)|(1u<<20),5u<<10,1u<<15,
        (1u<<10)|(9u<<20),(5u<<10)|(1u<<20),(1u<<15)|(1u<<20),(1u<<18)|(1u<<10)
    };
    // Rows give the image of each of the five centres, -1 for unmatched.
    static constexpr int matches[][5]={
        {0,-1,-1,-1,-1},{0,2,-1,-1,-1},{0,-1,2,-1,-1},
        {0,2,4,-1,-1},{0,2,-1,3,-1},{0,2,4,1,-1},{0,2,4,1,3}
    };
    bool eligible(int i,M outside)const{
        if(mode>=10)return true;
        int p=wt(outside&priv),c=wt(outside&centre),h=wt(outside&isolated);
        assert(((i<10?1023u:1023u<<10)&outside)==0);
        for(int j=0;j<=mode;++j){
            M u=labels[j];
            if(p<=wt(u&priv)&&c<=wt(u&centre)&&h<=wt(u&isolated))return true;
        }
        return false;
    }
    void order(Possible& p)const{
        bool changed;
        do{
            changed=false;
            for(int j=25;j>=20;--j)for(int i=20;i<j;++i){
                bool twin=inc[i]==inc[j];
                if(!twin&&!(i==20&&j==23))continue;
                M early=(g[i]&~original[i])|p.m[i];
                if(!early)continue;
                M cutoff=twin?leftof(pick(early)+1):leftof(min(i,pick(early)));
                if(p.m[j]&cutoff){p.erase(j,cutoff);changed=true;}
            }
        }while(changed);
    }
    bool reserve(Possible& p,const M* touched,M required)const{
        int room[n];
        for(int i=0;i<n;++i){
            room[i]=nb-((centre&b(i))?5:6)-wt(touched[i]);
            LOOP(j,g[i]&~original[i])
                room[i]=min(room[i],8-wt(touched[i]|touched[pick(j)]));
            if(room[i]<0)return false;
        }
        for(int r=0;r<nb;++r){
            M F=B[r],closed=0;
            int missing[n];
            LOOP(k,F){
                int i=pick(k);closed|=touched[i];
                int cnt=0;
                LOOP(u,g[i]&~F){
                    LOOP(z,inc[pick(u)])if(!(B[pick(z)]&F)){
                        ++cnt;break;
                    }
                }
                missing[i]=max(0,2-cnt);
            }
            auto balance=[&](M slots){
                int debt=0;
                LOOP(k,F)debt+=max(0,missing[pick(k)]-int(bool(k&-k&slots)));
                return nb-wt(closed)-wt(slots)-min(4,debt);
            };
            M demand=required&F;
            if(balance(demand)<0)return false;
            LOOP(k,F){
                int i=pick(k);
                room[i]=min(room[i],1+balance(demand|b(i)));
            }
        }
        for(int i=0;i<n;++i){
            M reach=g[i]|b(i);
            LOOP(q,g[i])reach|=g[pick(q)];
            LOOP(q,p.m[i]){
                int j=pick(q);
                if(((g[j]|b(j))&reach)||int(frequencies[j])>room[i]||
                    wt(touched[i])+wt(touched[j])>8)p.erase(i,b(j));
            }
        }
        return true;
    }
    bool ranks(Possible& p)const{
        if(mode>=10)return true;
        LOOP(q,priv){
            int i=pick(q);
            M now=g[i]&~original[i];
            if(!eligible(i,now))return false;
            LOOP(z,p.m[i])if(!eligible(i,now|b(pick(z))))p.erase(i,b(pick(z)));
        }
        return true;
    }
    bool priced(Possible& p,const M* taken,M& required)const{
        static constexpr int private_price[]={0,15553,31105,33729,36353,41000};
        static constexpr int shared_price[]={31105,53473,62210};
        int bound[n],score[n],sum=0;
        for(int i=0;i<n;++i){
            bound[i]=6-wt(taken[i]);
            LOOP(q,g[i]&~original[i])
                bound[i]=min(bound[i],8-wt(taken[i]|taken[pick(q)]));
            if(bound[i]<0)return false;
            LOOP(q,p.m[i])if(wt(inc[pick(q)])>bound[i])p.erase(i,b(pick(q)));
        }
        for(int i=0;i<n;++i){
            int r=wt(g[i]&~original[i]);
            score[i]=-1;
            for(int a=0;a<=min(wt(p.m[i]&~centre),bound[i]);++a){
                for(int c=0;c<=min(wt(p.m[i]&centre),(bound[i]-a)/2);++c){
                    int m=r+a+c;
                    assert(m<=(frequencies[i]==2?2:5));
                    int z=frequencies[i]==2?shared_price[m]:private_price[m];
                    score[i]=max(score[i],z);
                }
            }
            assert(score[i]>=0);sum+=score[i];
        }
        if(sum<1000000)return false;
        for(int i=0;i<n;++i)if(frequencies[i]==2&&g[i]==original[i]&&sum-score[i]+31105<1000000)
            required|=b(i);
        return true;
    }
    void visit(Possible p,int x=-1,int y=-1){
        const M token=proof.read();
        if(token==0){
            assert(!(x<0?signs.init(g,B):signs.extend(g,x,y)));++parities;return;
        }
        M taken[n]{},required=0;
        for(int i=0;i<n;++i){
            LOOP(q,g[i])taken[i]|=inc[pick(q)];
            if(frequencies[i]==1&&g[i]==original[i])required|=b(i);
        }
        if(token==0xffffffffu){
            bool fail=false;
            for(int i=0;i<n;++i){
                if(wt(taken[i])>8)fail=true;
                LOOP(q,g[i]&~original[i])if(wt(taken[i]|taken[pick(q)])>8)fail=true;
            }
            assert(fail);++bad;return;
        }
        bool ok=reserve(p,taken,required);
        if(token==0xfffffffbu){assert(!ok);++bad;return;}
        assert(ok);
        ok=ranks(p);
        if(token==0xfffffff9u){assert(!ok);++bad;return;}
        assert(ok);
        ok=priced(p,taken,required);
        if(token==0xfffffff8u){assert(!ok);++angle;return;}
        assert(ok);
        order(p);
        assert(x<0?signs.init(g,B):signs.extend(g,x,y));
        auto step=[&](int i,int j){
            assert((p.m[i]&b(j))&&(p.m[j]&b(i)));
            int old=signs.top;
            g[i]|=b(j);g[j]|=b(i);
            visit(p,i,j);
            g[i]^=b(j);g[j]^=b(i);
            signs.pop(old);p.erase(i,b(j));
        };
        if(token<=full){
            for(int i=0;i<nb;++i)assert(wt(token&B[i])==1);
            LOOP(q,token){
                int i=pick(q);assert(!(g[i]&token));
                LOOP(z,(q&(q-1))&p.m[i])step(i,pick(z));
            }
            ++terminal;return;
        }
        assert(!(token&0x0ffffc00u));
        int hint=token>>28,i=(token>>5)&31,j=token&31;
        assert(i<n&&j<n);
        if(hint==4){
            assert(i==0&&(required&b(j)));
            LOOP(q,p.m[j])step(j,pick(q));
        }else{
            assert(hint==6||hint==7);
            if(hint==6)assert(i<j&&frequencies[i]==1&&inc[i]==inc[j]);
            else assert(i==20&&j==23);
            M next=g[j]&~original[j];assert(next);
            int first=pick(next);assert(hint==6||first<i);
            M before=leftof(first+(hint==7));
            assert(!(g[i]&~original[i]&before));
            LOOP(q,p.m[i]&before)step(i,pick(q));
        }
        ++degree;
    }
    void run(int role){
        mode=role;ord=n;layer=nb;
        int len=0;
        for(int offset:{0,10})for(int i=0;i<5;i++)
            B[len++]=b(offset+i)|b(offset+5+i)|b(offset+5+(i+1)%5);
        B[len++]=7u<<20;B[len++]=7u<<23;
        assert(len==nb);
        Possible p;
        for(int i=0;i<n;++i){
            g[i]=inc[i]=0;
            for(int j=0;j<nb;++j)if(B[j]&b(i)){
                g[i]|=B[j]&~b(i);
                inc[i]|=b(j);
            }
            frequencies[i]=wt(inc[i]);
            assert(frequencies[i]==1+unsigned(bool(centre&b(i))));
            original[i]=g[i];p.m[i]=full;
        }
        auto add=[&](int i,int j){g[i]|=b(j);g[j]|=b(i);};
        if(role<10){
            LOOP(q,labels[role])add(0,pick(q));
            p.erase(0,full);
        }else{
            for(int j=0;j<5;j++)if(matches[role-10][j]>=0)add(5+j,15+matches[role-10][j]);
        }
        for(int i=5;i<10;i++)p.erase(i,31u<<15);
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            int common=wt(g[i]&g[j]);
            assert(common<=1);
            if((g[i]&b(j))&&!(original[i]&b(j)))assert(!common);
        }
        assert(!signs.top);
        visit(p);
        proof.end();
        assert(steps==parities+bad+angle+degree+terminal);
        cout<<"Case "<<role<<" words "<<steps<<" signs "<<parities<<" capacity "<<bad
            <<" angle "<<angle<<" need "<<degree<<" marking "<<terminal<<endl;
    }
} check;
}
int main(int argc,char** argv){
    assert(argc==3);
    int i=atoi(argv[1]);assert(0<=i&&i<17);
    stream=gzopen(argv[2],"rb");assert(stream);
    check.run(i);
}
