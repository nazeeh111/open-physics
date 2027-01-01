// Enumerate mixed cases when four positions lie outside the small cube.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=array<long long,3>;using M=unsigned long long;
using Group=array<V,4>;
__int128 dot(V a,V b){
    __int128 z=0;for(int i=0;i<3;++i)z+=__int128(a[i])*b[i];return z;
}
V norm(V r){
    auto d=gcd(gcd(r[0],r[1]),r[2]);assert(d!=0);
    for(auto x:r)if(x){if(x<0)d=-d;break;}
    for(auto& z:r)z/=d;return r;
}
V cross(V a,V b){
    array<__int128,3> raw{};
    for(int k=0;k<3;++k){
        int i=(k+1)%3,j=(k+2)%3;
        raw[k]=__int128(a[i])*b[j]-__int128(a[j])*b[i];
    }
    __int128 scale=0;
    for(auto x:raw){
        if(x<0)x=-x;
        while(x){auto rem=scale%x;scale=x;x=rem;}
    }
    assert(scale);
    for(auto x:raw)if(x){if(x<0)scale=-scale;break;}
    V v;
    for(int i=0;i<3;++i){
        auto x=raw[i]/scale;
        assert(-1000000000000000000ll<=x&&x<=1000000000000000000ll);
        v[i]=static_cast<long long>(x);
    }
    return v;
}
struct Info{
    M adj=0;int n=0;bool basis=false;
};
vector<V> H;
vector<V> sym;
map<V,Info> cache;
const Info& get(V v){
    auto it=cache.find(v);
    if(it!=cache.end())return it->second;
    Info d{};
    for(int i=0;i<int(H.size());++i)if(!dot(v,H[i])){
        d.adj|=1ull<<i;++d.n;
        for(int j=0;j<i;++j)if((d.adj>>j&1)&&!dot(H[j],H[i]))d.basis=true;
    }
    return cache.emplace(v,d).first->second;
}
bool valid(const Group& g){
    Info d[4];
    for(int i=0;i<4;++i)d[i]=get(g[i]);
    for(int i=0;i<4;++i){
       int count=d[i].n;
       bool tri=d[i].basis;
       for(int j=0;j<4;++j)if(i!=j&&!dot(g[i],g[j])){
           ++count;
           if(d[i].adj&d[j].adj)tri=true;
           for(int k=0;k<j;++k)if(!dot(g[k],g[i])&&!dot(g[k],g[j]))tri=true;
       }
       if(!tri||count<3)return false;
    }
    return true;
}
V turn(V v,V op){
    V w{};for(int i=0;i<3;++i)w[i]=(op[i]<0?-1:1)*v[abs(op[i])-1];return norm(w);
}
template<size_t N>bool minimal(array<V,N> g){
    for(auto op:sym){
        array<V,N> r;
        for(size_t i=0;i<N;++i)r[i]=turn(g[i],op);
        sort(r.begin(),r.end());
        if(r<g)return false;
    }
    return true;
}
set<Group> yes;
void consider(Group g){
    if(!valid(g))return;
    Group s=g;
    for(auto op:sym){
        Group r;
        for(int i=0;i<4;++i)r[i]=turn(g[i],op);
        sort(r.begin(),r.end());
        s=min(s,r);
    }
    yes.insert(s);
}
void write(const set<Group>& q){
    for(auto g:q){
        for(auto x:g)cout<<x[0]<<" "<<x[1]<<" "<<x[2]<<" ";
        cout<<"\n";
    }
}
int main(int argc,char**argv){
    assert(argc==2);int m=atoi(argv[1]);
    set<V> base,high;
    for(int i=-2;i<=2;++i)for(int j=-2;j<=2;++j)for(int k=-2;k<=2;++k){
        V x{i,j,k};if(!dot(x,x))continue;
        V z=norm(x);if(m==49||dot(z,z)<=6)base.insert(z);
    }
    H.assign(base.begin(),base.end());assert((int)H.size()==m);
    V perm{1,2,3};
    do{
        for(int x:{1,-1})for(int y:{1,-1})sym.push_back({perm[0],x*perm[1],y*perm[2]});
    }while(next_permutation(perm.begin(),perm.end()));
    for(auto a:H)for(auto b:H)if(a<b){
       auto z=cross(a,b);if(!base.count(z))high.insert(z);
    }
    auto fresh=[&](V v){return !high.count(v)&&!base.count(v);};
    int free=0;
    for(auto a:high)if(get(a).basis&&get(a).n>=3)++free;
    cerr<<"base "<<H.size()<<" high "<<high.size()<<" independent "<<free<<endl;
    for(auto a:high)for(auto b:high)if(a<b&&minimal(array<V,2>{a,b})){
        set<V> low;auto x=cross(a,b);if(fresh(x))low.insert(x);
        for(auto y:{a,b})for(auto h:H){
            auto v=cross(y,h);if(fresh(v))low.insert(v);
        }
        for(auto v:low)for(auto w:low)if(v<w&&!dot(v,w))consider({a,b,v,w});
    }
    cerr<<"two high "<<yes.size()<<endl;write(yes);yes.clear();
    for(auto a:high)for(auto b:high)if(a<b&&minimal(array<V,2>{a,b})){
        V x=cross(a,b);if(!fresh(x))continue;
        for(auto c:high)if(c!=a&&c!=b)consider({a,b,c,x});
    }
    cerr<<"three high "<<yes.size()<<endl;write(yes);cout.flush();assert(cout);
    return 0;
}
