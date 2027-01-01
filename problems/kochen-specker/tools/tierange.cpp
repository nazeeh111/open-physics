// Start from the inventory, place every possible pair of diagonals,
// check the edge splits and verify each short contradiction from scratch.
#define main plain_cover
#include "cover.cpp"
#undef main
#include <iostream>
#include <set>
struct Extra:Verify{
    M ends[2],reserved;
    U force=0,cols=0,ordered=0,deg=0;
    int cap=0;
    bool shortPair()const{
        set<M> reach{ends[0],ends[1]};
        for(int r=1;r<=cap;++r){
            set<M> more;
            for(M on:reach){
                M forbidden=0;
                LOOP(v,on)forbidden|=g[pick(v)];
                assert(!(forbidden&on));
                for(int j=0;j<layer;++j)if(!(B[j]&on)){
                    M v=B[j]&~forbidden;
                    if(!v)return true;
                    if(wt(v)==1)more.insert(on|v);
                }
            }
            reach.swap(more);
        }
        return false;
    }
    void replay(Fixed den,int x=-1,int y=-1){
        M h=proof.read();
        bool ok=x<0?signs.init(g,B):signs.extend(g,x,y);
        if(!h){assert(!ok);++parities;return;}
        assert(ok);
        if(h==0xfffffffau){assert(shortPair());++force;return;}
        if(h==0xfffffffeu){
            printf("D %x %x ",ends[0],ends[1]);emit();++graphs;return;
        }
        M options[MAX]{};
        for(int i=0;i<ord;++i){
            M near=b(i);
            for(int k=0;k<3;++k)LOOP(v,near)near|=g[pick(v)];
            options[i]=leftof(ord)&~(near|den.excluded[i]);
        }
        auto twin=[&](int i,int j){
            return wt(inc[i])==1&&inc[i]==inc[j]&&!((b(i)|b(j))&reserved);
        };
        for(bool changed=true;changed;){
            changed=false;
            auto prune=[&](int i,int j,bool group){
                M bounds=options[i]|(g[i]&~original[i]);
                if(!bounds)return;
                M avoid=leftof(pick(bounds)+int(!group));
                if(group)avoid&=leftof(i);
                M gone=options[j]&avoid;
                LOOP(r,gone)options[pick(r)]&=~b(j);
                if(gone){options[j]^=gone;changed=true;}
            };
            for(int j=1;j<ord;++j)for(int i=0;i<j;++i)if(twin(i,j))prune(i,j,false);
            for(int i=tail;i<ord;i+=3)for(int j=i+3;j<ord;j+=3)prune(i,j,true);
        }
        for(int i=0;i<ord;++i)den.excluded[i]|=leftof(ord)&~options[i];
        auto extend=[&](int i,int j){
            assert((options[i]&b(j))&&(options[j]&b(i)));
            int old=signs.top;
            g[i]|=b(j);g[j]|=b(i);
            replay(den,i,j);
            signs.pop(old);
            g[i]^=b(j);g[j]^=b(i);
            den.excluded[i]|=b(j);den.excluded[j]|=b(i);
        };
        if(h<0x40000000u){
            ++cols;
            assert(!(h&~leftof(ord))&&((h&reserved)==ends[0]||(h&reserved)==ends[1]));
            for(int i=0;i<layer;++i)assert(wt(h&B[i])==1);
            LOOP(v,h){
                assert(!(h&g[pick(v)]));
                LOOP(q,(v&(v-1))&options[pick(v)])extend(pick(v),pick(q));
            }
            return;
        }
        int i=(h>>5)&31,j=h&31;
        assert(!(h&0x0ffffc00u)&&i<ord&&j<ord);
        if((h>>28)==4){
            ++deg;assert(!i&&!(b(j)&reserved)&&wt(g[j])<3);
            LOOP(q,options[j])extend(j,pick(q));
        }else{
            ++ordered;
            assert(i<j);bool group=h>>28==7;
            if(group)assert(i>=tail&&(i-tail)%3==0&&(j-tail)%3==0);
            else assert(h>>28==6&&twin(i,j));
            M found=g[j]&~original[j];assert(found&&(!group||pick(found)<i));
            M filter=leftof(pick(found)+int(group));
            assert(!(filter&g[i]&~original[i]));
            LOOP(q,options[i]&filter)extend(i,pick(q));
        }
    }
    void row(){
        ++checks;
        int lone=0;
        for(int i=0;i<layer;++i){
            bool single=true;
            for(int j=0;j<layer;++j)if(i!=j&&(bases[i]&bases[j]))single=false;
            if(single){assert(bases[i]==(7u<<lone));lone+=3;}
        }
        tail=ord-lone;
        memset(inc,0,sizeof(inc));memset(g,0,sizeof(g));
        for(int j=0;j<layer;++j){
            B[j]=0;
            LOOP(v,bases[j])B[j]|=b((pick(v)+tail)%ord);
            LOOP(w,B[j]){
               int i=pick(w);assert(!(g[i]&B[j]));
               g[i]|=B[j]^b(i);inc[i]|=b(j);
            }
        }
        for(int i=0;i<ord;++i){assert(inc[i]);original[i]=g[i];}
        for(int i=0;i<layer;++i)for(int j=i+1;j<layer;++j){
            M m=B[i]&B[j];if(!m)continue;
            assert(wt(m)==1);
            reserved=B[i]|B[j];
            LOOP(v,B[j]^m){
                ends[0]=b(pick(B[i]^m))|b(pick(v));ends[1]=reserved^m^ends[0];
                assert(!signs.top);
                ++indexno;replay(Fixed{});signs.pop(0);
            }
        }
    }
} test;
void lists(int n,int t,int at=0,size_t rec=0){
    if(!n||!t){
        if(!n&&!t)test.row();
        return;
    }
    for(int j=at;j<int(files.size());++j){
        auto& f=files[j];if(f.n>n||f.t>t)continue;
        for(size_t k=j==at?rec:0;k<f.count();++k){
           for(int i=0;i<f.t;++i){
              M r=f.rows[k*f.t+i];
              bases[layer-t+i]=(b(r&31)|b((r>>5)&31)|b(r>>10))<<(ord-n);
           }
           lists(n-f.n,t-f.t,j,k);
        }
    }
}
int main(int argc,char**argv){
    assert(argc==4);ord=atoi(argv[1]);test.cap=atoi(argv[2]);
    assert(ord>=5&&ord<=22&&test.cap>=0&&test.cap<=5);
    const uint16_t x=1;assert(*reinterpret_cast<const unsigned char*>(&x)==1);
    Inventory I;I.load("cert/basis26.sha256",ord);
    for(int i=3;i<=ord;++i)for(int j=1;j<i;++j){
        auto p=I.read<uint16_t>("scratch/basis26",i,j);
        if(!p.empty())files.push_back({i,j,std::move(p)});
    }
    stream=gzopen(argv[3],"rb");assert(stream);
    for(layer=2;layer<ord;++layer)lists(ord,layer);
    proof.end();assert(!ferror(stdout)&&!fflush(stdout));
    assert(steps==test.force+test.cols+test.deg+test.ordered+graphs+parities);
    cerr<<"Passed "<<ord<<" cap "<<test.cap<<" roots "<<checks<<" choices "<<indexno<<" words "<<steps<<" signs "<<parities<<" forced "<<test.force<<" markings "<<test.cols<<" degree "<<test.deg<<" ordering "<<test.ordered<<" remaining "<<graphs<<endl;
    return 0;
}
