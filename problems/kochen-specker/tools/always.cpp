// Independent readback for a mandatory mark. Restore a colour assignment
// with the selected vertex omitted. No SAT or arrangement generator code.
#define main general_trace
#include "cover.cpp"
#undef main
#include <iostream>
#include <set>
struct Mandatory:Verify{
    int pole,groups;
#ifdef PRICE
    vector<pair<int,int>> leaves;
    U charge=0;
    bool seedLoss(int i,int j)const{
        int need=0;M present=b(i);
        for(int k=0;k<layer;++k)if(!(B[k]&(b(i)|b(j)))){
            ++need;present|=B[k];
        }
        return need<8||wt(present)<20||(wt(present)==20&&need!=11);
    }
#endif
    U poses=0,early=0,degree=0,colours=0,angles=0,order=0;
    bool obstruction()const{
        LOOP(x,g[pole]){
            int i=pick(x),need=0,covered=0;
            M v=b(i);
            for(int j=0;j<layer;++j)if(!(B[j]&b(i))){
                ++need;v|=B[j];
            }
            covered=wt(v);
            if(need<8||covered<20)return true;
#ifdef PRICE
            if(covered==20&&need!=11)return true;
#endif
        }
        return false;
    }
    bool angle(int x)const{
        // For a known zero ray x infer bounds on all squared projections.
        // Enumerate in order of increasing number of forced steps.
        int lo[MAX]{},hi[MAX]{};
        for(int v=0;v<ord;++v){
            if(x==v)lo[v]=hi[v]=90000;
            else if(!(g[v]&b(x))){
                set<M> live{b(x)|b(v)};
                hi[v]=90000;
                for(int h=1;h<=5&&!live.empty();++h){
                    set<M> next;
                    bool hit=false;
                    for(M a:live){
                        M off=0;LOOP(i,a)off|=g[pick(i)];
                        assert(!(a&off));
                        for(int j=0;j<layer;++j)if(!(B[j]&a)){
                            M m=B[j]&~off;
                            if(!m){hit=true;break;}
                            if(wt(m)==1)next.insert(m|a);
                        }
                        if(hit)break;
                    }
                    if(hit){
                        constexpr int cap[]={0,0,10000,18000,28017,44100};
                        assert(h>=2);hi[v]=cap[h];break;
                    }
                    live.swap(next);
                }
            }
        }
        for(int round=0;round<100;++round){
            bool changed=false;
            for(int i=ord-1;i>=0;--i){
               int a=lo[i],h=hi[i];
               LOOP(u,g[i])h=min(h,90000-lo[pick(u)]);
               LOOP(z,inc[i]){
                   M r=B[pick(z)]^b(i);
                   int j=pick(r),k=pick(r&(r-1));
                   a=max(a,90000-hi[j]-hi[k]);h=min(h,90000-lo[j]-lo[k]);
               }
               if(a>h)return true;
               if(a!=lo[i]||h!=hi[i]){lo[i]=a;hi[i]=h;changed=true;}
            }
            if(!changed)return false;
        }
        return false;
    }
    bool twins(int i,int j)const{
        return i<j&&i!=pole&&j!=pole&&inc[i]==inc[j]&&wt(inc[i])==1;
    }
    void read(Fixed ban,M hint,int x=-1,int y=-1){
        bool ok=x<0?signs.init(g,B):signs.extend(g,x,y);
        if(!hint){assert(!ok);++parities;return;}
        assert(ok);
        if(hint==0xfffffffeu){printf("A %d ",pole);emit();++graphs;return;}
        if((hint>>28)==8){
            int q=hint&31;
            assert(hint==0x80000000u+q&&q<ord&&(g[pole]&b(q))&&angle(q));++angles;return;
        }
        M options[MAX]{};
        for(int i=0;i<ord;++i)if(i!=pole){
            M f=b(i);
            for(int d=1;d<=3;++d){
                M before=f;
                LOOP(t,before)f|=g[pick(t)];
            }
            options[i]=leftof(ord)&~(f|ban.excluded[i]|b(pole));
        }
        bool update=true;
        while(update){
            update=false;
            auto cut=[&](int i,int j,bool alt){
                M before=options[i]|(g[i]&~original[i]);
                if(!before)return;
                M forbidden=leftof(pick(before)+!alt);
                if(alt)forbidden&=leftof(i);
                M gone=options[j]&forbidden;
                if(!gone)return;
                LOOP(v,gone)options[pick(v)]&=~b(j);
                options[j]&=~gone;update=true;
            };
            for(int j=1;j<ord;++j)for(int i=0;i<j;++i)if(twins(i,j))cut(i,j,false);
            for(int i=groups;i<ord;i+=3)for(int j=i+3;j<ord;j+=3)cut(i,j,true);
#ifdef PRICE
            for(auto [i,j]:leaves)cut(i,j,true);
#endif
        }
        for(int i=0;i<ord;++i)ban.excluded[i]|=leftof(ord)&~options[i];
        auto branch=[&](int i,int j){
            assert((options[i]&b(j))&&(options[j]&b(i)));
            int pos=signs.top;
            g[i]|=b(j);g[j]|=b(i);read(ban,proof.read(),i,j);
            signs.pop(pos);g[i]^=b(j);g[j]^=b(i);
            ban.excluded[i]|=b(j);ban.excluded[j]|=b(i);
        };
        if(hint<0x40000000u){
            ++colours;
            assert(!(hint&(b(pole)|~leftof(ord))));
            for(int i=0;i<layer;++i)assert(wt(B[i]&hint)==1);
            LOOP(z,hint){
                int i=pick(z);assert(!(g[i]&hint));
                LOOP(q,(z&(z-1))&options[i])branch(i,pick(q));
            }
            return;
        }
        int i=(hint>>5)&31,j=hint&31;
        assert(i<ord&&j<ord&&!(hint&0x0ffffc00u));
#ifdef PRICE
        if((hint>>28)==9){
            assert(g[pole]&b(i));assert(j!=pole&&j!=i&&wt(inc[j])==1&&!(g[i]&b(j)));
            assert(seedLoss(i,j)&&!(g[j]&~original[j]&~g[i]));
            ++degree;++charge;
            LOOP(q,options[j]&~g[i])branch(j,pick(q));
            return;
        }
#endif
        if((hint>>28)==4){
            ++degree;assert(!i&&j!=pole&&wt(g[j])<3);
            LOOP(q,options[j])branch(j,pick(q));
        }else{
            ++order;bool alt=(hint>>28)==7;
            if(alt){
                bool permutable=groups<=i&&i<j&&(i-groups)%3==0&&(j-groups)%3==0;
#ifdef PRICE
                permutable=permutable||find(leaves.begin(),leaves.end(),make_pair(i,j))!=leaves.end();
#endif
                assert(permutable);
            }
            else assert((hint>>28)==6&&twins(i,j));
            M known=g[j]&~original[j];
            assert(known&&(!alt||pick(known)<i));
            M wanted=leftof(pick(known)+int(alt));
            assert(!(wanted&g[i]&~original[i]));
            LOOP(q,options[i]&wanted)branch(i,pick(q));
        }
    }
    void row(){
        ++poses;int lonely=0;
        for(int i=0;i<layer;++i){
           bool free=true;
           for(int j=0;j<layer;++j)if(i!=j&&(bases[i]&bases[j]))free=false;
           if(free){assert(bases[i]==(7u<<lonely));lonely+=3;}
        }
        tail=ord-lonely;
        memset(inc,0,sizeof(inc));memset(g,0,sizeof(g));
        for(int j=0;j<layer;++j){
            B[j]=0;
            LOOP(x,bases[j])B[j]|=b((pick(x)+tail)%ord);
            LOOP(x,B[j]){int v=pick(x);assert(!(B[j]&g[v]));inc[v]|=b(j);g[v]|=B[j]^b(v);}
        }
        for(int i=0;i<ord;++i){assert(inc[i]);original[i]=g[i];}
        for(pole=0;pole<ord;++pole){
            if(pole>tail)continue;
            if(wt(inc[pole])==1){
                bool eq=false;
                for(int j=0;j<pole;++j)if(inc[j]==inc[pole])eq=true;
                if(eq)continue;
            }
            ++indexno;if((indexno-1)%npart!=U(part))continue;
            ++checks;
            groups=tail+(pole==tail?3:0);
            M h=proof.read();
            if(h==0xfffffffcu){assert(obstruction());++early;continue;}
            if(h==0xfffffffdu){++missing;printf("H %d %d %llu %d ",ord,layer,(unsigned long long)indexno,pole);for(int j=0;j<layer;++j)printf(" %x",B[j]);puts("");continue;}
#ifdef PRICE
            leaves.clear();
            // The owner is fixed. Its bases with two private vertices can
            // be exchanged whenever neither private vertex is the pole.
            for(int v=0;v<ord;++v)if(wt(inc[v])>=2){
                vector<int> first;
                LOOP(q,inc[v]){
                    M pair=B[pick(q)]^b(v);
                    if(pair&b(pole))continue;
                    int i=pick(pair),j=pick(pair&(pair-1));
                    if(wt(inc[i])==1&&wt(inc[j])==1)first.push_back(i);
                }
                sort(first.begin(),first.end());
                for(int i:first)for(int j:first)if(i<j)leaves.emplace_back(i,j);
            }
#endif
            assert(!signs.top);read(Fixed{},h);signs.pop(0);
        }
    }
} test;
void choices(int n,int t,int first=0,size_t at=0){
    if(!t||!n){
        if(!t&&!n)test.row();
        return;
    }
    for(int i=first;i<int(files.size());++i){
        const auto& f=files[i];
        if(f.t>t||f.n>n||(f.n==n)!=(f.t==t)||(f.n<n&&2*f.n>n))continue;
        for(size_t j=i==first?at:0;j<f.count();++j){
            for(int k=0;k<f.t;++k){
                int v=f.rows[j*f.t+k];
                bases[layer-t+k]=(b(v&31)|b((v>>5)&31)|b(v>>10))<<(ord-n);
            }
            choices(n-f.n,t-f.t,i,j);
        }
    }
}
int main(int argc,char**argv){
    assert(argc==7);
    ord=atoi(argv[1]);int lo=atoi(argv[2]),hi=atoi(argv[3]);
    part=atoi(argv[4]);npart=atoi(argv[5]);
    assert(5<=ord&&ord<=25&&1<=lo&&lo<=hi&&hi<ord&&0<=part&&part<npart);
    const uint16_t x=1;assert(*reinterpret_cast<const unsigned char*>(&x)==1);
    Inventory I;I.load("cert/basis26.sha256",ord);
    for(int v=3;v<=ord;++v)for(int j=1;j<v;++j){
        auto p=I.read<uint16_t>("scratch/basis26",v,j);
        if(!p.empty())files.push_back({v,j,std::move(p)});
    }
    stream=gzopen(argv[6],"rb");assert(stream);
    for(layer=lo;layer<=hi;++layer){
        choices(ord,layer);
        cerr<<"through "<<layer<<" positions "<<test.poses<<" roots "<<indexno<<" checked "<<checks<<" words "<<steps<<" graphs "<<graphs<<" holes "<<missing<<" time "<<elapsed()<<endl;
    }
    proof.end();assert(!ferror(stdout)&&!fflush(stdout));
    assert(steps==test.early+test.colours+test.degree+test.angles+test.order+graphs+parities+missing);
    cerr<<"END "<<ord<<" positions "<<test.poses<<" roots "<<indexno<<" checked "<<checks<<" words "<<steps<<" early "<<test.early<<" signs "<<parities<<" angle "<<test.angles<<" markings "<<test.colours<<" degree "<<test.degree<<" order "<<test.order<<" graphs "<<graphs<<" holes "<<missing<<endl;
    return missing?2:0;
}
