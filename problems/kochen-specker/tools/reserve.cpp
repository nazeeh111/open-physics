// Replay a forward-reservation trace on the 26-ray, 12-basis layer.
// Share the inventory loader and the path-sign eliminator, never the search.
#define main ordinary_reader
#include "cover.cpp"
#undef main

constexpr int N12=26,T12=12;
struct Options12 {
    M m[N12]{};
    void remove(int i,M group){
        LOOP(x,m[i]&group)m[pick(x)]&=~b(i);
        m[i]&=~group;
    }
};

struct Tree12 : Verify {
    M require, shared;
    int freq[N12],capacity[N12];
    void symmetry(Options12& possible){
        bool edited;
        do{
            edited=false;
            for(int k=twincount-1;k>=0;--k){
                auto [i,j]=twin[k];
                M prev=(g[i]&~original[i])|possible.m[i];
                if(!prev)continue;
                M gone=possible.m[j]&leftof(pick(prev)+1);
                if(gone){possible.remove(j,gone);edited=true;}
            }
            for(int j=N12-3;j>tail;j-=3)for(int i=tail;i<j;i+=3){
                M prev=(g[i]&~original[i])|possible.m[i];
                if(!prev)continue;
                M gone=possible.m[j]&leftof(i)&leftof(pick(prev));
                if(gone){possible.remove(j,gone);edited=true;}
            }
        }while(edited);
    }
    bool available(Options12& C,const M* taken,M& need){
        // Count actual bases, including the reservations for compulsory edges.
        int space[N12];
        M reached[N12];
        for(int i=0;i<N12;++i){
            if(g[i]==original[i]&&(require&b(i)))need|=b(i);
            space[i]=capacity[i]-wt(taken[i]);
            LOOP(x,g[i]&~original[i])
                space[i]=min(space[i],T12-4-wt(taken[i]|taken[pick(x)]));
            if(space[i]<0)return false;
            M seen=b(i)|g[i];
            LOOP(x,g[i])seen|=g[pick(x)];
            reached[i]=seen;
        }
        for(int j=0;j<T12;++j){
            M F=B[j],covered=0;
            int deficit[N12];
            LOOP(x,F){
                int i=pick(x);
                covered|=taken[i];
                int contacts=0;
                LOOP(y,g[i]&~F){
                    LOOP(h,inc[pick(y)])if(!(B[pick(h)]&F)){
                        ++contacts;
                        break;
                    }
                }
                deficit[i]=max(0,2-contacts);
            }
            auto rest=[&](M demand){
                int unpaid=0;
                LOOP(x,F)unpaid+=max(0,deficit[pick(x)]-int(bool(demand&b(pick(x)))));
                return T12-wt(covered)-wt(demand)-min(4,unpaid);
            };
            M wanted=need&F;
            if(rest(wanted)<0)return false;
            LOOP(x,F){
                int i=pick(x);
                space[i]=min(space[i],1+rest(wanted|b(i)));
            }
        }
        for(int i=0;i<N12;++i){
            assert(space[i]>=0);
            LOOP(x,C.m[i]){
                int k=pick(x);
                if(freq[k]>space[i]||wt(taken[i])+wt(taken[k])>T12-4||
                   ((g[k]|b(k))&reached[i]))C.remove(i,b(k));
            }
        }
        return true;
    }
    void read12(Options12 C,M code,int x=-1,int y=-1){
        assert(code!=0xfffffffdu);
        if(code==0xfffffffeu){emit();++graphs;return;}
        if(code==0){
            assert(!(x<0?signs.init(g,B):signs.extend(g,x,y)));
            ++parities;return;
        }
        M touched[N12]{},need=0;
        for(int i=0;i<N12;++i)LOOP(j,g[i])touched[i]|=inc[pick(j)];
        if(code==0xffffffffu){
            bool fail=false;
            for(int i=0;i<N12;++i){
                if(wt(touched[i])>T12-4)fail=true;
                LOOP(q,g[i]&~original[i])if(wt(touched[i]|touched[pick(q)])>T12-4)fail=true;
            }
            assert(fail);++bad;return;
        }
        bool room=available(C,touched,need);
        if(code==0xfffffffbu){assert(!room);++bad;return;}
        assert(room);
        assert(x<0?signs.init(g,B):signs.extend(g,x,y));
        symmetry(C);
        auto branch=[&](int i,int j){
            assert((C.m[i]&b(j))&&(C.m[j]&b(i)));
            int save=signs.top;
            g[i]|=b(j);g[j]|=b(i);
            read12(C,proof.read(),i,j);
            g[i]^=b(j);g[j]^=b(i);signs.pop(save);
            C.remove(i,b(j));
        };
        if(code<0x40000000u){
            assert(code<1u<<N12);
            for(int i=0;i<T12;++i)assert(wt(code&B[i])==1);
            LOOP(q,code){
                int j=pick(q);
                assert(!(g[j]&code));
                LOOP(v,(q&(q-1))&C.m[j])branch(j,pick(v));
            }
            return;
        }
        assert(!(code&0x0ffffc00u));
        int type=code>>28,i=(code>>5)&31,j=code&31;
        assert(i<N12&&j<N12);
        M choices=0;
        int v=j;
        switch(type){
          case 4:case 8:
            assert(i==0&&(need&b(j))&&g[j]==original[j]);
            choices=C.m[j];break;
          case 5:
            assert(i!=j&&!(g[i]&b(j))&&!(original[i]&g[j]));
            assert(wt(touched[i]|inc[j])>T12-4);
            choices=C.m[j]&original[i];break;
          case 6:case 7:{
            assert(i<j);
            if(type==6)assert(inc[i]==inc[j]&&freq[i]==1);
            else assert(i>=tail&&(i-tail)%3==0&&(j-tail)%3==0);
            M other=g[j]&~original[j];assert(other);
            if(type==7)assert(pick(other)<i);
            M before=leftof(pick(other)+(type==7));
            assert(!(before&g[i]&~original[i]));
            choices=before&C.m[i];v=i;break;
          }
          default:abort();
        }
        LOOP(h,choices)branch(v,pick(h));
    }
    void run12(){
        if(indexno++%npart!=U(part))return;
        ++checks;
        tail=N12;require=shared=0;
        memset(g,0,sizeof g);memset(inc,0,sizeof inc);
        for(int j=0;j<T12;++j){
            bool alone=true;
            for(int k=0;k<T12;++k)if(j!=k&&(bases[j]&bases[k]))alone=false;
            if(alone){
                assert(bases[j]==(7u<<(N12-tail)));
                tail-=3;
            }
        }
        Options12 C;
        for(int j=0;j<T12;++j){
            M s=bases[j];
            B[j]=(s>>(N12-tail))|((s&leftof(N12-tail))<<tail);
            assert(wt(B[j])==3&&B[j]<1u<<N12);
            LOOP(x,B[j]){
                int i=pick(x);
                assert(!(g[i]&B[j]));
                g[i]|=B[j]^b(i);inc[i]|=b(j);
            }
        }
        twincount=0;
        for(int i=0;i<N12;++i){
            original[i]=g[i];freq[i]=wt(inc[i]);assert(freq[i]);
            if(freq[i]>1)shared|=b(i);
            for(int j=0;j<i;++j)if(inc[i]==inc[j])twin[twincount++]={j,i};
            C.m[i]=leftof(N12);
            capacity[i]=T12-5;
#ifdef STRONG12
            if(freq[i]==1)--capacity[i];
#endif
        }
        for(int i=0;i<N12;++i)
            if(freq[i]==1||wt(original[i]&shared)<=1)require|=b(i);
        M word=proof.read();
        if(word==0xfffffffdu){
            printf("H %d %d %llu",ord,layer,(unsigned long long)indexno);
            for(int k=0;k<T12;++k)printf(" %x",B[k]);
            puts("");++missing;return;
        }
        assert(!signs.top);
        read12(C,word);
        signs.pop(0);
    }
} checker12;

void generate12(size_t pos,size_t offset,int n,int t){
    if(n==0&&t==0){checker12.run12();return;}
    for(size_t j=pos;j<files.size();++j){
        const auto& a=files[j];
        if(a.n>n)break;
        if(a.t>t||((a.n==n)!=(a.t==t)))continue;
        if(a.n<n&&a.n>n-a.n)continue;
        for(size_t r=j==pos?offset:0;r<a.count();++r){
            for(int i=0;i<a.t;++i){
                M v=a.rows[r*a.t+i];
                bases[T12-t+i]=(b(v&31)|b((v>>5)&31)|b(v>>10))<<(N12-n);
            }
            generate12(j,r,n-a.n,t-a.t);
        }
    }
}

int main(int argc,char **argv){
    assert(argc==6);
    ord=N12;layer=T12;
    part=atoi(argv[1]);npart=atoi(argv[2]);assert(0<=part&&part<npart);
    stream=gzopen(argv[3],"rb");assert(stream);
    load(argv[4],argv[5],T12,T12);
    generate12(0,0,N12,T12);
    proof.end();
    assert(indexno==7962&&checks>0&&!ferror(stdout)&&!fflush(stdout));
    cerr<<"Twelve "<<checks<<" checked "<<steps<<" words "<<parities<<" signs "<<bad<<" frames "<<graphs<<" emitted "<<missing<<" missing"<<endl;
    return missing?2:0;
}
