// Given the possible internal graphs, realize all new vertices fixed
// by successive cross products. The old rays are kept for necessary tests.
#define main edit4_main
#include "cubeedit.cpp"
#undef main
#include <unordered_map>
#ifndef COUNT
#define COUNT 5
#endif
constexpr int K=COUNT;
using Key=array<V,K>;
set<V> pool,high;
set<Key> all;
using L=vector<V>;
L firsthigh,eachhigh;
map<V,L> ha,la;
int adj[K],type[K],tri[K],orderV[K],degrees[K];
V f[K];
Info info[K];
long long calls=0,done=0;
struct Entry {V v;Info d;};
Info lookup(V v){
    // Direct-mapped cache. An entry is used only on a full coordinate match.
    static Entry table[1<<18];
    unsigned h=2166136261u;
    for(long long a:v)h=(h^unsigned(a))*16777619u;
    Entry &e=table[(h^(h>>18))&((1u<<18)-1)];
    if(e.v==v)return e.d;
    Info d{};
    for(int i=0;i<49;++i)if(dot(v,H[i])==0){
        for(M m=d.adj;m;m&=m-1)if(!dot(H[__builtin_ctzll(m)],H[i]))d.basis=true;
        d.adj|=1ull<<i;++d.n;
    }
    e={v,d};return d;
}
int pop(int n){return __builtin_popcount(unsigned(n));}
int low(int n){return __builtin_ctz(unsigned(n));}
int bit(int i){return 1<<i;}
bool basisAt(int i,int placed){
    if(info[i].basis||tri[i])return true;
    int known=adj[i]&placed;
    while(known){
        int j=low(known);known&=known-1;
        if(info[i].adj&info[j].adj)return true;
    }
    return false;
}
bool accepts(int i,V v,int used){
    for(int j=0;j<K;++j)if(used&bit(j)){
        if(v==f[j]||bool(!dot(v,f[j]))!=bool(adj[i]&bit(j)))return false;
    }
    Info w=lookup(v);
    if(min(w.n,2)!=type[i]||w.n+degrees[i]<3)return false;
    f[i]=v;info[i]=w;int now=used|bit(i);
    for(int j=0;j<K;++j)if(now&bit(j)){
        if(basisAt(j,now))continue;
        if(!info[j].n)return false;
        int options=adj[j]&~now;
        while(options&&type[low(options)]==0)options&=options-1;
        if(!options)return false;
    }
    return true;
}
void record(){
    ++done;
    Key best;bool first=true;
    for(auto p:sym){
        Key g;
        for(int i=0;i<K;++i)g[i]=turn(f[i],p);
        sort(g.begin(),g.end());
        if(first||g<best)best=g;
        first=false;
    }
    all.insert(best);
}
const L& linked(V u,int c,L& temp){
    auto& d=c==2?ha:la;
    if(!d.count(u)){
        auto& a=d.size()<24000?d[u]:temp;
        if(c==2){
            for(auto v:eachhigh)if(!dot(v,u))a.push_back(v);
        }else{
            for(auto w:H){
                V v=cross(w,u);
                if(!pool.count(v)&&lookup(v).n==1)a.push_back(v);
            }
        }
        return a;
    }
    return d.at(u);
}
void walk(int used){
    if(used==bit(K)-1){record();return;}
    ++calls;
    int best=-1,bestscore=-1000;
    for(int i=0;i<K;++i)if(!(used&bit(i))){
        int k=pop(adj[i]&used);
        if(k+type[i]<2)continue;
        int s=k>=2?500:k?(type[i]==2?375:200):0;
        s+=degrees[i]*5;
        for(int j=0;j<K;++j)if((adj[i]&~used)&bit(j))s+=pop(adj[j]&used)*10+(type[j]==2?3:0);
        if(s>bestscore){best=i;bestscore=s;}
    }
    assert(best>=0);
    int q=adj[best]&used;
    auto assign=[&](V v){
        if(!pool.count(v)&&type[best]==2)return;
        if(accepts(best,v,used))walk(used|bit(best));
    };
    if(pop(q)>=2){
        V v=cross(f[low(q)],f[low(q&(q-1))]);
        if(!binary_search(H.begin(),H.end(),v))assign(v);
    }else{
        L temp;
        if(q){
            int j=low(q);
            bool mustShare=(!tri[best]&&type[best]==1&&!(adj[best]&~used));
            if(!basisAt(j,used)){
                int other=adj[j]&~(used|bit(best));
                while(other&&type[low(other)]==0)other&=other-1;
                if(!other)mustShare=true;
            }
            if(mustShare){
                for(M m=info[j].adj;m;m&=m-1){
                    V v=cross(f[j],H[__builtin_ctzll(m)]);
                    if(!binary_search(H.begin(),H.end(),v))assign(v);
                }
                return;
            }
        }
        const L& test=q?linked(f[low(q)],type[best],temp):used?eachhigh:firsthigh;
        for(const auto& v:test)assign(v);
    }
}
void build(){
    H.clear();
    set<V> old;
    for(int i=-2;i<=2;++i)for(int j=-2;j<=2;++j)for(int k=-2;k<=2;++k)if(i||j||k)old.insert(norm({i,j,k}));
    H.assign(old.begin(),old.end());
    V p{1,2,3};
    do{
        for(int i:{1,-1})for(int j:{1,-1})sym.push_back({p[0],p[1]*i,p[2]*j});
    }while(next_permutation(p.begin(),p.end()));
    pool=old;
    for(V a:H)for(V b:H)if(a<b)pool.insert(cross(a,b));
    for(V q:pool)if(!old.count(q)){
        eachhigh.push_back(q);
        if(minimal(array<V,1>{q}))firsthigh.push_back(q);
    }
    assert(H.size()==49&&eachhigh.size()==300);
}
int main(){
    build();int n=0;
    while(cin>>adj[0]){
        for(int i=1;i<K;++i)assert(cin>>adj[i]);
        for(int i=0;i<K;++i){
            assert(cin>>type[i]);
            degrees[i]=pop(adj[i]);tri[i]=0;
            for(int j=0;j<K;++j)if(adj[i]&bit(j))tri[i]|=adj[i]&adj[j];
        }
        calls=0;done=0;walk(0);
        cerr<<++n<<" calls "<<calls<<" valid "<<done<<" orbits "<<all.size()<<" cached "<<ha.size()+la.size()<<endl;
    }
    assert(cin.eof());
    for(auto r:all){
        for(auto q:r)cout<<q[0]<<' '<<q[1]<<' '<<q[2]<<' ';
        cout<<'\n';
    }
    cout.flush();assert(cout);cerr<<"END "<<n<<" cases "<<all.size()<<" orbits"<<endl;
    return 0;
}
