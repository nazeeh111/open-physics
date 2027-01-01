// Replay traces with fixed mark zero. No octant or frame rejection is used.
#define main ordinary_cover_main
#include "cover.cpp"
#undef main
#include <set>
#include <numeric>
U caps=0,shorter=0;
struct Seed: Verify {
#ifdef SEVEN
    vector<pair<int,int>> sorted;
#endif
    bool refute(M on,int fuel)const{
        // Choose an uncovered triple with at least two blocked members.
        M off=0;
        LOOP(p,on)off|=g[pick(p)];
        if(on&off)return true;
        if(!fuel)return false;
        M pending=0;
        for(int t=0;t<layer;++t)if(!(B[t]&on)){
            M x=B[t]&off;
            if(wt(x)==3)return true;
            if(wt(x)==2)pending|=B[t]^x;
        }
        if(fuel==1)return false;
        LOOP(q,pending)if(refute(on|b(pick(q)),fuel-1))return true;
        return false;
    }
    bool component()const{
        // Scale 90000 divides all denominators.
        constexpr int W=90000;
        int l[MAX]{},h[MAX]{};
        l[0]=h[0]=W;
        for(int j=1;j<ord;++j)if(!(g[0]&b(j))){
           M pair=1|b(j);
           h[j]=W;
           for(int k=2;k<=5;++k)if(refute(pair,k)){
              int cap[]={0,0,10000,18000,28017,44100};
              h[j]=cap[k];break;
           }
        }
        for(int pass=0;pass<100;++pass){
            bool change=false;
            for(int v=0;v<ord;++v){
                int a=l[v],c=h[v];
                LOOP(p,g[v])c=min(c,W-l[pick(p)]);
                LOOP(t,inc[v]){
                    M others=B[pick(t)]^b(v);
                    int i=pick(others),j=pick(others&(others-1));
                    a=max(a,W-h[i]-h[j]);
                    c=min(c,W-l[i]-l[j]);
                }
                if(a>c)return true;
                if(a!=l[v]||c!=h[v]){change=true;l[v]=a;h[v]=c;}
            }
            if(!change)break;
        }
        return false;
    }
    bool solves(M pending,M allowed)const{
       if(!pending)return true;
       M best=0;int cost=4;
       LOOP(k,pending){
           M q=allowed&B[pick(k)];
           if(!q)return false;
           if(wt(q)<cost){cost=wt(q);best=q;}
       }
       LOOP(x,best){
           int v=pick(x);
           if(solves(pending&~inc[v],allowed&~g[v]))return true;
       }
       return false;
    }
    void visit(Fixed ban,int x=-1,int y=-1){
        M h=proof.read();
        assert(h!=0xfffffffd);
        bool ok=x<0?signs.init(g,B):signs.extend(g,x,y);
        if(h==0){assert(!ok);++parities;return;}
        assert(ok);
        if(h==0xfffffffa){assert(component());++caps;return;}
        if(h==0xfffffffe){emit();++graphs;return;}
        if(h>=0x90000000u&&h<0x90000000u+M(ord)){
            int i=h&31;assert(i);
            assert(!solves(leftof(layer)&~inc[i],leftof(ord)&~(1|g[0]|b(i))));
            ++shorter;return;
        }
        M choices[MAX]{};
        M seed=leftof(ord)&~(1|g[0]);
        for(int i=1;i<ord;++i)if(g[i]!=original[i])seed&=~b(i);
        for(int i=0;i<ord;++i){
           M near=g[i]|b(i);
           for(int r=0;r<2;++r){
               M t=near;
               LOOP(v,t)near|=g[pick(v)];
           }
           M avail=i?(leftof(ord)&~g[0]):seed;
           if(i&&(g[i]&1))avail=0;
           else if(i&&g[i]!=original[i])avail&=~1u;
           choices[i]=avail&~(near|ban.excluded[i]);
        }
        auto remove=[&](int j,M forbidden){
           M take=choices[j]&forbidden;
           LOOP(v,take)choices[pick(v)]&=~b(j);
           choices[j]^=take;
           return bool(take);
        };
        for(bool updated=true;updated;){
           updated=false;
#if defined(SEVEN) || defined(INHERIT)
           for(int j=1;j<ord;++j)if(wt(inc[j])==1){
#else
           for(int j=ord-1;j>=1;--j)if(wt(inc[j])==1){
#endif
              LOOP(y0,original[j]&leftof(j)){
                 int i=pick(y0);if(inc[i]!=inc[j])continue;
                 M allowed=choices[i]|(g[i]&~original[i]);
                 if(allowed)updated|=remove(j,leftof(pick(allowed)+1));
              }
           }
#ifdef SEVEN
           for(auto [i,j]:sorted){
#else
           for(int j=ord-3;j>=tail;j-=3)for(int i=tail;i<j;i+=3){
#endif
              M p=choices[i]|(g[i]&~original[i]);
              if(p)updated|=remove(j,leftof(i)&leftof(pick(p)));
           }
        }
#if defined(SEVEN) || defined(INHERIT)
        // Every exclusion already proved remains true in every child.
        for(int i=0;i<ord;++i)ban.excluded[i]|=leftof(ord)&~choices[i];
#endif
        auto add=[&](int i,int j){
            assert(choices[i]&b(j));assert(choices[j]&b(i));
            int pos=signs.top;
            g[i]|=b(j);g[j]|=b(i);
            visit(ban,i,j);
            signs.pop(pos);
            g[i]^=b(j);g[j]^=b(i);
            ban.excluded[i]|=b(j);ban.excluded[j]|=b(i);
        };
        if(h<0x40000000u){
            assert((h&1)&&!(h&~leftof(ord)));
            for(int i=0;i<layer;++i)assert(wt(h&B[i])==1);
            LOOP(v,h){
                int i=pick(v);assert(!(g[i]&h));
                LOOP(z,choices[i]&(v&(v-1)))add(i,pick(z));
            }
            return;
        }
        assert(!(h&0x0ffffc00u));
        int i=(h>>5)&31,j=h&31;
        assert(j<ord&&i<ord);
        M list=choices[j];
        if((h>>28)==4){
            assert(!i&&wt(g[j])<(j?3:2));
        }else{
            bool diff=(h>>28)==7;
#ifdef SEVEN
            if(diff)assert(find(sorted.begin(),sorted.end(),make_pair(i,j))!=sorted.end());
#else
            if(diff)assert(tail<=i&&i<j&&(i-tail)%3==0&&(j-tail)%3==0);
#endif
            else assert((h>>28)==6&&i<j&&inc[i]==inc[j]&&wt(inc[i])==1);
            M prev=g[j]&~original[j];assert(prev);
            if(diff)assert(pick(prev)<i);
            M need=leftof(pick(prev)+int(diff));
            assert(!(need&(g[i]&~original[i])));
            list=choices[i]&need;j=i;
        }
        LOOP(q,list)add(j,pick(q));
    }
    void begin(){
       ++indexno;
       if((indexno-1)%npart!=U(part))return;
       ++checks;
       tail=ord;
       memset(inc,0,sizeof(inc));memset(g,0,sizeof(g));
       for(int i=0;i<layer;++i){
          bool alone=true;
          for(int j=0;j<layer;++j)if(j!=i&&(bases[i]&bases[j]))alone=false;
          if(alone){assert(bases[i]==(7u<<(ord-tail)));tail-=3;}
       }
       for(int i=0;i<layer;++i){
          M m=bases[i],z=ord-tail;
          B[i]=((m>>z)<<1)|((m&leftof(z))<<tail);
          assert(wt(B[i])==3&&!(B[i]&~leftof(ord))&&!(B[i]&1));
          LOOP(q,B[i]){
             int v=pick(q);assert(!(g[v]&B[i]));
             inc[v]|=b(i);g[v]|=B[i]^b(v);
          }
       }
       for(int i=0;i<ord;++i){
          assert(bool(inc[i])==(i>0));
          original[i]=g[i];
       }
       assert(!signs.top);
       visit(Fixed{});
       signs.pop(0);
    }
} attempt;
#ifdef SEVEN
#include "seedmain.hpp"
#else
ifstream written;
void listroots(int v,int t,int pos,size_t row){
    if(!v||!t){
        if(!v&&!t){
           int p,q;
           assert(written>>p>>q);assert(p==ord-1&&q==layer);
           for(int j=0;j<layer;++j){
               int a;assert(written>>a);assert(0<=a&&a<32768);
               assert(bases[j]==(b(a&31)|b((a>>5)&31)|b(a>>10)));
           }
           attempt.begin();
        }
        return;
    }
    for(int x=pos;x<int(files.size());++x){
        auto& r=files[x];
        if(r.n>v||r.t>t||(r.n==v)!=(r.t==t))continue;
        for(size_t a=x==pos?row:0;a<r.count();++a){
            for(int j=0;j<r.t;++j){
                M h=r.rows[r.t*a+j];
                bases[layer-t+j]=(b(h&31)|b((h>>5)&31)|b(h>>10))<<(ord-1-v);
            }
            listroots(v-r.n,t-r.t,x,a);
        }
    }
}
int main(int argc,char **argv){
    assert(argc==5);part=atoi(argv[1]);npart=atoi(argv[2]);assert(0<=part&&part<npart);
    const uint16_t endian=1;
    assert(*reinterpret_cast<const unsigned char*>(&endian)==1);
#ifdef SEEDEQ
    const int minray=20,maxray=20;
    const U expected=1905;
#else
    const int minray=4,maxray=19;
    const U expected=1211;
#endif
    Inventory inv;inv.load("cert/basis26.sha256",maxray-1);
    for(int v=3;v<maxray;++v)for(int t=1;t<v;++t){
        auto g=inv.read<uint16_t>("scratch/basis26",v,t);
        if(!g.empty())files.push_back({v,t,std::move(g)});
    }
    written.open(argv[3]);assert(written);
    stream=gzopen(argv[4],"rb");assert(stream);gzbuffer(stream,1<<18);
    for(ord=minray;ord<=maxray;++ord){
        for(layer=6;layer<ord-1;++layer)listroots(ord-1,layer,0,0);
        if(ord>=13)cerr<<ord<<" after "<<indexno<<" roots "<<checks<<" checked "<<steps<<" words "<<caps<<" angle "<<shorter<<" deletion "<<graphs<<" exposed "<<elapsed()<<" seconds"<<endl;
    }
    written>>ws;assert(written.eof()&&!written.bad());
    assert(indexno==expected&&checks==(indexno+unsigned(npart-1-part))/unsigned(npart));
    proof.end();
    assert(!fflush(stdout)&&!ferror(stdout));
    cerr<<"END "<<checks<<" roots "<<steps<<" words "<<parities<<" sign "<<caps<<" angle "<<shorter<<" deletion "<<graphs<<" exposed"<<endl;
    assert(!fflush(stderr)&&!ferror(stderr));
    return 0;
}

#endif
