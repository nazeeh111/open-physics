// Verify a split tree for one of the remaining 26-ray arrangements.
// Reuse only the byte reader, bit primitives and determinant parity kernel.
#define main earlier_main
#include "cover.cpp"
#undef main
using Score=int64_t;
constexpr int N=26,T=11;
constexpr Score floorValue=-100000000000LL;
struct Candidates{
    M rows[N];
    void remove(int i,M other){
        LOOP(p,other&rows[i])rows[pick(p)]&=~b(i);
        rows[i]&=~other;
    }
};
struct Options{
    Score amount[5][3][2];
    // A small rectangular maximum by direct enumeration.
    Score maxcost(int u,int v,int U,int V,int low)const{
        Score best=floorValue;
        for(int p=u;p<=U;++p)for(int q=v;q<=V;++q)
            best=max(best,amount[p][q][low]);
        return best;
    }
};
struct Reader{
    Parity parity;
    M triangles[T]{},inc[N]{},graph[N]{},initial[N]{},type[3]{};
    int mult[N]{},arms[N]{},tail=N;
    Score shift,h[3][3]{};
    Options costs[N];
    vector<pair<int,int>> twins;
    U priceLeaves=0,signLeaves=0,frameLeaves=0,branchCount=0;
    void setup(){
        ord=N;layer=T;M all=0;
        for(int i=0;i<T;++i){
            M& W=triangles[i];assert(cin>>W);
            assert(wt(W)==3&&W<1u<<N);all|=W;
            LOOP(u,W){
                int j=pick(u);
                assert(!(initial[j]&W));
                initial[j]|=W^b(j);inc[j]|=b(i);
            }
        }
        assert(all==leftof(N));
        for(int i=0;i<N;++i){
            graph[i]=initial[i];
            mult[i]=wt(inc[i]);assert(mult[i]==1||mult[i]==2);
            type[mult[i]]|=b(i);
            if(mult[i]==1)for(int j=0;j<i;++j)
                if(inc[j]==inc[i])twins.emplace_back(j,i);
        }
        assert(wt(type[2])==7);
        for(M z:triangles)if(!(z&type[2]))tail-=3;
        for(int i=tail;i<N;i+=3)assert(find(triangles,triangles+T,M(7)<<i)!=triangles+T);
        assert(cin>>shift&&abs(shift)<=30000000);
        for(int i=1;i<=2;i++)for(int j=1;j<=2;j++)
            assert(cin>>h[i][j]&&0<=h[i][j]&&h[i][j]<=30000000);
        for(int i=0;i<N;++i){
            int a=arms[i]=wt(type[2]&initial[i]),k=mult[i];
            bool aligned=false;
            for(M w:triangles)if((w&b(i))&&!(w&type[1]))aligned=true;
            // Prices in millionths, independently verified by elevencheck.py.
            const int single[]={0,15553,31105,33729,36353};
            const int pair[5][5]={{0,23494,46988,55552,62210},{15553,38203,54599,62210},
                                  {31105,53473,62210},{46658,62210},{62210}};
            for(int p=0;p<=4;++p)for(int q=0;q<=2;++q)for(int light:{0,1}){
                Score& val=costs[i].amount[p][q][light];val=floorValue;
                int load=a+p+2*q;
                if(load>4-light||(!(p+q)&&(k==1||a<=1)))continue;
                int d=p+q;
                int raw=k==1?single[d]:pair[a][d];
                if(k==2&&a==2&&d==1&&aligned)raw=46658;
                assert(raw>0);
                val=raw*1000+shift*(k==1?-q:p);
                if(load==4)val-=p*h[k][1]+q*h[k][2];
                else val+=p*h[1][k]+q*h[2][k];
            }
        }
        string end;assert(!(cin>>end)&&cin.eof());
    }
    void sym(Candidates& C)const{
        // Keep a lexicographically largest edge list. Iterate to stability.
        bool changed;
        do{
            changed=false;
            for(auto [i,j]:twins){
                M m=C.rows[i]|(graph[i]&~initial[i]);
                if(!m)continue;
                M dead=C.rows[j]&leftof(pick(m)+1);
                if(dead){C.remove(j,dead);changed=true;}
            }
            for(int j=N-3;j>tail;j-=3)for(int i=tail;i<j;i+=3){
                M m=C.rows[i]|(graph[i]&~initial[i]);
                if(!m)continue;
                M dead=C.rows[j]&leftof(i)&leftof(pick(m));
                if(dead){C.remove(j,dead);changed=true;}
            }
        }while(changed);
    }
    bool angular(Candidates& C,const M* touched,M& need)const{
        M four=0;
        for(int i=0;i<N;++i){
            int load=wt(touched[i])-mult[i];
            if(load>4)return false;
            if(load==4)four|=b(i);
        }
        int used1[N],used2[N],light[N];
        Score top[N],sum=0;
        for(int i=0;i<N;++i){
            M now=graph[i]&~initial[i],allowed=now|C.rows[i];
            int upper1=min(4,wt(allowed&type[1])),upper2=min(2,wt(allowed&type[2]));
            used1[i]=wt(now&type[1]);used2[i]=wt(now&type[2]);light[i]=bool(now&four);
            top[i]=costs[i].maxcost(used1[i],used2[i],upper1,upper2,light[i]);
            if(top[i]==floorValue)return false;
            sum+=top[i];
        }
        if(sum<1000000000LL)return false;
        // Test one hypothetical extra end at a time. We may ignore all
        // remaining capacity restrictions to obtain this weaker bound.
        for(int i=0;i<N;++i){
            Score lower=1000000000LL-(sum-top[i]);
            if(graph[i]==initial[i]&&costs[i].amount[0][0][0]<lower)need|=b(i);
            for(int k=1;k<=2;++k){
                if(!(C.rows[i]&type[k]))continue;
                if(costs[i].maxcost(used1[i]+(k==1),used2[i]+(k==2),4,2,light[i])<lower)
                    C.remove(i,type[k]);
            }
        }
        return true;
    }
    bool reserve(Candidates& C,const M* touched,M& need)const{
        // Given the touched bases, compute the maximum cost of the
        // NEXT incident edge by paying for the other demands first.
        int space[N];
        for(int i=0;i<N;++i){
            if(graph[i]==initial[i]&&(mult[i]==1||arms[i]<2))need|=b(i);
            space[i]=6-wt(touched[i]);
            LOOP(e,graph[i]&~initial[i])space[i]=min(space[i],7-wt(touched[i]|touched[pick(e)]));
            if(space[i]<0)return false;
        }
        for(M W:triangles){
            M seen=0;
            int def[N]={};
            LOOP(u,W){
                int i=pick(u);
                seen|=touched[i];
                int contacts=0;
                LOOP(j,graph[i]&~W){
                    bool qualifies=false;
                    LOOP(q,inc[pick(j)])if(!(triangles[pick(q)]&W))qualifies=true;
                    contacts+=qualifies;
                }
                def[i]=max(0,2-contacts);
            }
            auto left=[&](M use){
                int lack=0;
                LOOP(u,W)lack+=max(0,def[pick(u)]-int(bool(use&b(pick(u)))));
                return T-wt(seen)-wt(use)-min(4,lack);
            };
            M demands=need&W;
            if(left(demands)<0)return false;
            LOOP(u,W){
                int i=pick(u);
                space[i]=min(space[i],left(demands|b(i))+1);
            }
        }
        for(int i=0;i<N;++i){
            assert(space[i]>=0);
            M close=graph[i]|b(i);
            for(int d=0;d<2;++d){
                M prev=close;
                LOOP(x,prev)close|=graph[pick(x)];
            }
            C.remove(i,close);
            LOOP(q,C.rows[i]){
                int j=pick(q);
                if(mult[j]>space[i]||wt(touched[i])+wt(touched[j])>7)C.remove(i,b(j));
            }
        }
        return true;
    }
    void visit(Candidates C,int x=-1,int y=-1){
        M code=proof.read();
        bool ok=x<0?parity.init(graph,triangles):parity.extend(graph,x,y);
        if(code==0){assert(!ok);++signLeaves;return;}
        assert(ok);
        M touched[N]={},need=0;
        bool illegal=false;
        for(int i=0;i<N;++i){
            LOOP(z,graph[i])touched[i]|=inc[pick(z)];
            illegal|=wt(touched[i])>7;
            LOOP(q,graph[i]&~initial[i]&leftof(i)){
                illegal|=wt(touched[i]|touched[pick(q)])>7;
            }
        }
        if(code==0xffffffffu){assert(illegal);++frameLeaves;return;}
        assert(!illegal);
        bool room=reserve(C,touched,need);
        if(code==0xfffffffbu){assert(!room);++frameLeaves;return;}
        assert(room);
        bool paid=angular(C,touched,need);
        if(code==0xfffffffau){assert(!paid);++priceLeaves;return;}
        assert(paid);
        sym(C);
        ++branchCount;
        auto child=[&](int u,int v){
            assert(C.rows[u]&b(v));
            int past=parity.top;
            graph[u]|=b(v);graph[v]|=b(u);
            visit(C,u,v);
            graph[u]^=b(v);graph[v]^=b(u);parity.pop(past);
            C.remove(u,b(v));
        };
        if(code<0x40000000u){
            assert(code<1u<<N);
            for(M W:triangles)assert(wt(W&code)==1);
            LOOP(a,code){
                int i=pick(a);assert(!(graph[i]&code));
                LOOP(q,C.rows[i]&(a&(a-1)))child(i,pick(q));
            }
            return;
        }
        assert(!(code&0x0ffffc00u));
        int mode=code>>28,i=(code>>5)&31,j=code&31;
        assert(i<N&&j<N);
        M list=0;int v=j;
        if(mode==4||mode==8){
            assert(!i&&(need&b(j))&&initial[j]==graph[j]);
            list=C.rows[j];
        }else if(mode==5){
            assert(i!=j&&!(graph[i]&b(j))&&!(initial[i]&graph[j]));
            assert(wt(touched[i]|inc[j])>7);
            list=C.rows[j]&initial[i];
        }else{
            assert(i<j);
            if(mode==6)assert(inc[i]==inc[j]&&mult[i]==1);
            else assert(mode==7&&tail<=i&&(i-tail)%3==0&&(j-tail)%3==0);
            M other=graph[j]&~initial[j];assert(other);
            if(mode==7)assert(pick(other)<i);
            M earlier=leftof(pick(other)+(mode==7));
            assert(!(earlier&graph[i]&~initial[i]));
            v=i;list=C.rows[i]&earlier;
        }
        LOOP(q,list)child(v,pick(q));
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    static Reader r;
    r.setup();
    stream=gzopen(argv[1],"rb");assert(stream);
    Candidates C{};
    for(int i=0;i<N;++i)C.rows[i]=leftof(N);
    r.visit(C);
    proof.end();
    assert(steps==r.priceLeaves+r.signLeaves+r.frameLeaves+r.branchCount);
    cout<<"PASS "<<steps<<" "<<r.priceLeaves<<" "<<r.signLeaves<<" "<<r.frameLeaves<<" "<<r.branchCount<<endl;
    return 0;
}
