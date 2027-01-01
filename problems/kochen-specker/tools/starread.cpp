// Verify a single continuation from the twelve-basis directory.
// The ordinary reservation checks below match reserve.cpp. The new tests
// use the actual incidence masks of the surviving bases.
#define main ordinary_reader
#include "cover.cpp"
#undef main
#include <sstream>
#include <string>

constexpr int N12=26,T12=12;
struct Options12 {
    M m[N12]{};
    void remove(int i,M group){
        LOOP(x,m[i]&group)m[pick(x)]&=~b(i);
        m[i]&=~group;
    }
};

struct StarCheck : Verify {
    U projection=0,forced=0,blocker=0;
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

    bool project(Options12& C,const M* touched){
        // A pole with six remaining bases and a triply repeated
        // direction cannot lose another base. Losing one of those
        // three would force an unpaired common perpendicular.
        for(int v=0;v<N12;v++){
            M away=leftof(T12)&~touched[v];
            int count=wt(away);
            if(count>6)continue;
            assert(count>=5);
            int full=0;
            for(int w=0;w<N12;w++){
                int hits=wt(inc[w]&away);
                if(hits<count-3)continue;
                if(hits>count-3||++full>(count==6?1:min(2,freq[v])))return false;
                C.remove(v,C.m[v]);
                M linked=original[v]&g[w];
                if(!linked)continue;
                assert(wt(linked)==1);
                int first=pick(linked);
                M pair=original[v]&original[first];
                assert(wt(pair)==1);
                int second=pick(pair);
                for(int side:{first,second}){
                    int cap=side==first?count-2:2;
                    int present=wt(touched[side]&away);
                    if(present>cap)return false;
                    LOOP(q,C.m[side]){
                        int k=pick(q);
                        if(wt(inc[k]&away)+present>cap)C.remove(side,b(k));
                    }
                }
            }
        }
        return true;
    }
    void read12(Options12 C,M code,int x=-1,int y=-1){
        assert(code!=0xfffffffdu);
        assert(code!=0xfffffffeu);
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
        bool projected=project(C,touched);
        if(code==0xfffffff9u){assert(!projected);++projection;return;}
        assert(projected);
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
        if(code>>28==9){
            // Force coverage of one untouched basis from one side
            // of the paired group. The other side is out of options.
            assert(!(code&0x0ff00000u));
            int v=(code>>15)&31,w=(code>>10)&31,j=(code>>5)&31,y=code&31;
            assert(v<N12&&w<N12&&j<T12&&y<N12);
            M away=leftof(T12)&~touched[v];
            assert((wt(away)==5||wt(away)==6)&&wt(away&inc[w])==wt(away)-3);
            assert(away&b(j));
            M linked=original[v]&g[w];assert(wt(linked)==1);
            M pair=linked|(original[v]&original[pick(linked)]);
            assert(wt(pair)==2&&(pair&b(y)));
            int z=pick(pair^b(y));
            assert(!(B[j]&(g[y]|g[z]|C.m[z])));
            ++forced;
            LOOP(h,B[j]&C.m[y])branch(y,pick(h));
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
          case 10:{
            // Keep the option of making j perpendicular to the pole i.
            assert(freq[i]==3&&i!=j&&!(g[i]&b(j)));
            M alive=leftof(N12)&~(g[i]|b(i));
            assert(!(g[j]&~original[j]&alive));
            int contexts=0;
            LOOP(k,inc[j])if(B[pick(k)]&alive&shared&~b(j))++contexts;
            assert(contexts<=1);
            choices=C.m[j]&~g[i];
            ++blocker;
            break;
          }
          default:abort();
        }
        LOOP(h,choices)branch(v,pick(h));
    }

    void begin(){
        string line,extra;
        assert(getline(cin,line));
        istringstream in(line);
        string kind;
        assert(in>>kind>>ord>>layer>>indexno);
        assert(kind=="H"&&ord==N12&&layer==T12&&indexno>0&&indexno<=7962);
        for(int j=0;j<T12;j++){
            assert(in>>hex>>B[j]&&wt(B[j])==3&&B[j]<b(N12));
            LOOP(x,B[j]){
                int v=pick(x);
                assert(!(g[v]&B[j]));
                g[v]|=B[j]^b(v);inc[v]|=b(j);
            }
        }
        assert(!(in>>extra)&&in.eof()&&!getline(cin,extra)&&cin.eof());
        Options12 C;
        for(int i=0;i<N12;i++){
            original[i]=g[i];freq[i]=wt(inc[i]);assert(freq[i]>=1&&freq[i]<=3);
            if(freq[i]>1)shared|=b(i);
            for(int j=0;j<i;j++)assert(wt(g[i]&g[j])<=1);
            for(int j=0;j<i;j++)if(inc[i]==inc[j])twin[twincount++]={j,i};
            C.m[i]=leftof(N12);
            capacity[i]=freq[i]==1?T12-6:T12-5;
        }
        for(int i=0;i<N12;i++)
            if(freq[i]==1||wt(g[i]&shared)<=1)require|=b(i);
        tail=N12;
        for(int j=0;j<T12;j++)if(!(B[j]&shared))tail-=3;
        for(int i=tail;i<N12;i+=3){
            assert(freq[i]==1&&B[pick(inc[i])]==(7u<<i));
            assert(!(B[pick(inc[i])]&shared));
        }
        read12(C,proof.read());
        proof.end();
        cout<<indexno<<" "<<steps<<" "<<parities<<" "<<bad<<" "<<projection<<" "
            <<forced<<" "<<blocker<<endl;
    }
};
static StarCheck tree;
int main(int argc,char**argv){
    assert(argc==2);
    stream=gzopen(argv[1],"rb");assert(stream);
    tree.begin();
}
