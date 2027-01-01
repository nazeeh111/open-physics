// Independent enumeration of fixed external vertices. Construct graphs
// directly and classify with exact canonical strings under permutation.
#include <cassert>
#include <iostream>
#include <vector>
#include <algorithm>
#include <array>
#include <numeric>
#include <map>
#include <set>
#include <cstdint>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
#ifndef KEX
#define KEX 5
#endif
constexpr int N=KEX;
using V=array<long long,3>;using U=uint64_t;
using Positions=array<V,N>;
using List=array<int,N>;
using Store=set<Positions>;
static_assert(N>=3&&N<=7);
int pop(U a){return __builtin_popcountll(a);}
int lowest(U a){assert(a);return __builtin_ctzll(a);}
__int128 dot(V v,V w){
    __int128 q=0;for(int i=0;i<3;++i)q+=__int128(v[i])*w[i];
    return q;
}
V ray(V q){
    long long d=0,first=0;
    for(auto x:q)if(x){
        if(!first)first=x;
        d=gcd(x,d);
    }
    assert(first);if(first<0)d=-d;
    for(auto& x:q)x/=d;
    return q;
}
V perpendicular(V p,V q){
    // Take out the content before converting a possibly large temporary.
    array<__int128,3> z;__int128 d=0;
    for(int i=0;i<3;++i){
        int a=(i+1)%3,b=(i+2)%3;
        z[i]=__int128(p[a])*q[b]-__int128(p[b])*q[a];
        auto y=z[i]<0?-z[i]:z[i];
        while(y){d%=y;swap(d,y);}
    }
    assert(d);
    V r;
    for(int i=0;i<3;++i){
        z[i]/=d;
        assert(z[i]>=-1000000000000000000ll&&z[i]<=1000000000000000000ll);
        r[i]=static_cast<long long>(z[i]);
    }
    return ray(r);
}
vector<V> box,hinges;
set<V> small;
struct Contacts { V point; U mask; };
Contacts saved[1<<18];
U old(V r){
    U x=(U(r[0])*101191u+U(r[1])*100043u+U(r[2])*60169u);
    auto& z=saved[(x^(x>>21))&((1u<<18)-1)];
    if(r==z.point)return z.mask;
    U yes=0;
    for(int i=0;i<49;++i)if(!dot(box[i],r))yes|=1ull<<i;
    z={r,yes};return yes;
}
bool pairAvailable(U m){
    for(U s=m;s;s&=s-1)for(U t=s&(s-1);t;t&=t-1)if(!dot(box[lowest(s)],box[lowest(t)]))return true;
    return false;
}
template<class F>void isometries(F act){
    V perm{0,1,2};
    do{
        for(int m=0;m<8;++m)act([&](V v){
            V output;
            for(int i=0;i<3;++i)output[i]=v[perm[i]]*((m&(1<<i))?1:-1);
            return ray(output);
        });
    }while(next_permutation(perm.begin(),perm.end()));
}
Store answers;
void finish(const Positions& p){
    Positions key=p;
    isometries([&](auto t){
        Positions q;
        transform(p.begin(),p.end(),q.begin(),t);
        sort(q.begin(),q.end());
        key=min(key,q);
    });
    answers.insert(key);
}
int cases=0,ordered=0;
long long total=0,hits=0;
map<pair<V,int>,vector<V>> options;
const vector<V>& adjacent(V a,int count,vector<V>& temporary){
    auto p=make_pair(a,count);
    if(!options.count(p)){
        auto& w=(options.size()<20000?options[p]:temporary);
        if(count==1){
            for(auto q:box){
                V r=perpendicular(q,a);
                if(!small.count(r)&&pop(old(r))==1)w.push_back(r);
            }
        }else{
            assert(count==2);
            for(auto q:hinges)if(!dot(a,q))w.push_back(q);
        }
        return w;
    }
    return options.at(p);
}
vector<V> representatives;
void solve(const List& G,const List& colour,const List& order,int k,Positions& data,int present){
    ++total;
    if(k==N){++hits;finish(data);return;}
    int p=order[k],m=G[p]&present;
    int after=present|(1<<p);
    auto place=[&](V v){
        if(small.count(v))return;
        U h=old(v);int d=pop(h);
        if(min(d,2)!=colour[p]||d+pop(G[p])<3)return;
        for(int i=0;i<N;++i)if(present>>i&1){
            if(data[i]==v||((G[p]>>i&1)!=int(dot(v,data[i])==0)))return;
        }
        data[p]=v;
        for(int i=0;i<N;++i)if(after>>i&1){
            U contacts=old(data[i]);
            bool possible=pairAvailable(contacts);
            for(int j=0;j<N&&!possible;++j)if(G[i]>>j&1){
                if(G[i]&G[j])possible=true;
                else if(after>>j&1)possible=bool(contacts&old(data[j]));
                else possible=contacts&&colour[j]!=0;
            }
            if(!possible)return;
        }
        solve(G,colour,order,k+1,data,after);
    };
    if(pop(m)>=2){
        int u=lowest(m),v=lowest(m&(m-1));
        place(perpendicular(data[u],data[v]));
    }else{
        // If the one already placed neighbour has no basis and this is
        // the only possible remaining contact, it needs a common old ray.
        if(m){
            int u=lowest(m);U t=old(data[u]);
            bool other=pairAvailable(t);
            for(int v=0;v<N;++v)if(G[u]>>v&1){
                if(G[u]&G[v])other=true;
                if(present>>v&1)other|=bool(old(data[v])&t);
                else if(v!=p&&colour[v]!=0)other=true;
            }
            if(!other){
                for(;t;t&=t-1)place(perpendicular(data[u],box[lowest(t)]));
                return;
            }
        }
        vector<V> temporary;
        const auto& L=m?adjacent(data[lowest(m)],colour[p],temporary):k?hinges:representatives;
        for(V v:L)place(v);
    }
}
map<pair<int,int>,int> residual;
void labels(const List& g,const vector<List>& sym){
    int count=1;for(int i=0;i<N;++i)count*=3;
    for(int n=0;n<count;++n){
        int left=n;List c{};bool good=true;int high=0;
        for(int i=0;i<N;++i){
            c[i]=left%3;left/=3;
            if(c[i]==2)++high;
            else if(c[i]+pop(g[i])<3)good=false;
        }
        if(!good)continue;
#ifndef HIGHIN
        if(high==N)continue;
#endif
        for(auto& perm:sym){
            List other;
            for(int i=0;i<N;++i)other[i]=c[perm[i]];
            if(other<c){good=false;break;}
        }
        if(!good)continue;
        for(int i=0;i<N;++i){
            bool has=c[i]==2;
            for(int j=0;j<N;++j)if(g[i]>>j&1)
               if((c[i]&&c[j])||(g[i]&g[j]))has=true;
            if(!has)good=false;
        }
        if(!good)continue;
        ++cases;
        int assigned=0;List order{};
        for(int k=0;k<N;++k){
            pair<int,int> priority{-1,-1};
            for(int i=0;i<N;++i)if(!(assigned>>i&1)){
                int x=pop(g[i]&assigned);
                if(x+c[i]<2)continue;
                int rank=x>=2?600:(x?c[i]==2?300:200:50);
                int close=0;
                for(int j=0;j<N;++j)if(g[i]>>j&1)
                    if(!(assigned>>j&1))close+=pop(g[j]&assigned);
                priority=max(priority,{rank+3*pop(g[i])+15*close,i});
            }
            if(priority.second<0)break;
            order[k]=priority.second;assigned|=1<<order[k];
        }
        residual[{high,N-pop(assigned)}]++;
        if(assigned==(1<<N)-1){
            ++ordered;
            Positions P{};
            solve(g,c,order,0,P,0);
            if(N>=7&&ordered%10==0)cerr<<"Through "<<ordered<<" determined, "<<total<<" nodes, "<<answers.size()<<" patterns"<<endl;
        }
    }
}
void graphs(){
    vector<pair<int,int>> pairs;
    for(int j=0;j<N;++j)for(int i=0;i<j;++i)pairs.emplace_back(i,j);
    for(int mask=0;mask<(1<<pairs.size());++mask){
        List g{},d{};
        for(int i=0;i<int(pairs.size());++i)if(mask>>i&1){
            auto [a,b]=pairs[i];g[a]|=1<<b;g[b]|=1<<a;
        }
        bool ok=true;
        for(int i=0;i<N;++i){
            d[i]=pop(g[i]);
            if(!d[i])ok=false;
            for(int j=0;j<i;++j)if(pop(g[i]&g[j])>1)ok=false;
        }
        if(!ok||!is_sorted(d.begin(),d.end(),greater<int>()))continue;
        List perm{};iota(perm.begin(),perm.end(),0);
        vector<List> sym;
        do{
            bool degree=true;
            for(int i=0;i<N;++i)if(d[i]!=d[perm[i]])degree=false;
            if(!degree)continue;
            List h{};
            for(int i=0;i<N;++i)for(int j=0;j<N;++j)if(g[perm[i]]>>perm[j]&1)h[i]|=1<<j;
            if(h>g){ok=false;break;}
            if(h==g)sym.push_back(perm);
        }while(next_permutation(perm.begin(),perm.end()));
        if(ok)labels(g,sym);
    }
}
int main(){
    for(int i=-2;i<=2;++i)for(int j=-2;j<=2;++j)for(int k=-2;k<=2;++k){
        if(i||j||k)small.insert(ray({i,j,k}));
    }
    box.assign(small.begin(),small.end());assert(box.size()==49);
    set<V> derived;
    for(auto u:box)for(auto v:box)if(u!=v){
        V p=perpendicular(u,v);if(!small.count(p))derived.insert(p);
    }
    hinges.assign(derived.begin(),derived.end());assert(hinges.size()==300);
    for(V p:hinges){
        assert(pop(old(p))<3||!pairAvailable(old(p)));
        V q=p;isometries([&](auto t){q=min(q,t(p));});
        if(q==p)representatives.push_back(q);
    }
    graphs();
    for(auto [q,v]:residual)cerr<<"high "<<q.first<<" unfixed "<<q.second<<" cases "<<v<<endl;
    for(auto& p:answers){for(auto& v:p)for(auto x:v)cout<<x<<' ';cout<<'\n';}
    cout.flush();assert(cout);
    cerr<<"END "<<N<<" shapes "<<cases<<" determined "<<ordered<<" nodes "<<total<<" realizations "<<hits<<" orbits "<<answers.size()<<endl;
    return 0;
}
