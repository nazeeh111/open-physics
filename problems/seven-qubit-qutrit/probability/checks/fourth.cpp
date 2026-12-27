// Generate neutral monomials, the two sets of identities and the
// fourth trace. Compute each nonnegative square separately.
// All arithmetic on large dyadic weights is performed in rank.py.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <iostream>
#include <vector>
#include <set>
#include <map>
#include <cassert>
#include <numeric>
#include <cstdint>
#include <array>
#include <unordered_map>
using namespace std;
using ll=long long;
using Z=uint64_t;
using Quad=array<int,4>;
using Triple=array<int,3>;
using Charge=array<int,7>;
using Term=pair<int,int>;
int fac[8]={1,1,2,6,24,120,720,5040};
vector<int> T,P; int d[128]; // charge with site 0 at least significant bits
int count(int x){return __builtin_popcount(x);}
template<class A> int charge(const A& v){
    int q=0;for(int a:v)q+=d[a];return q;
}
Charge profile(int n){
    Charge z{};for(int i=0;i<7;i++)z[i]=(n>>(3*i))&7;
    return z;
}
template<class A> int orbit(A w){
    int s=fac[w.size()];sort(w.begin(),w.end());
    int t=0; for(int i=0;i<(int)w.size();i++){
        t=(i&&w[i]==w[i-1])?t+1:1;
        s/=t;
    }return s;
}
using Mat=map<int,vector<Quad>>;
Mat groups(int neg){
    Mat a;
    for(int u:T)for(int v:T)for(int w:T)for(int x:T){
        // negative slots are last
        Quad L={u,v,w,x};
        if(!is_sorted(L.begin(),L.end()-neg)||!is_sorted(L.end()-neg,L.end()))continue;
        int q=charge(L);
        for(int i=4-neg;i<4;i++)q+=d[127]-2*d[L[i]];
        Charge z=profile(q);
        if(is_sorted(z.begin(),z.end()))a[q].push_back(L);
    }
    return a;
}
Z pack(Quad a,Quad b){
    sort(a.begin(),a.end());sort(b.begin(),b.end());
    if(a>b)swap(a,b);
    Z k=0;for(int x:a)k=(k<<7)+x;
    for(int x:b)k=(k<<7)+x;
    return k;
}
int swapcoord(int x,int i){
    if(((x>>i)^(x>>(i+1)))&1)x^=(3<<i);return x;
}
vector<pair<Quad,Quad>> reps;
unordered_map<Z,int> id;
int n;
void library(Mat& g){
    for(auto& [k,V]:g){
        auto u=profile(k);
        for(auto a:V) for(auto b:V)if(a<=b){
            Z t=pack(a,b);if(id.count(t))continue;
            int c=reps.size();reps.emplace_back(a,b);
            id[t]=c;
            vector<pair<Quad,Quad>> Q={{a,b}};
            for(size_t j=0;j<Q.size();j++){
                for(int l=0;l<6;l++)if(u[l]==u[l+1]){
                    auto L=Q[j];
                    for(int& x:L.first)x=swapcoord(x,l);
                    for(int& x:L.second)x=swapcoord(x,l);
                    Z r=pack(L.first,L.second);
                    auto h=id.emplace(r,c);
                    if(h.second)Q.push_back(L);
                    else assert(h.first->second==c);
                }
            }
        }
    }
    n=reps.size();
    cerr<<"dictionary "<<id.size()<<" moments "<<n<<endl;assert(n<65535);
}
using Perm=array<unsigned char,128>;
unordered_map<int,Perm> table;
int idx(Quad a,Quad b){
    int v=charge(a);
    assert(charge(b)==v);
    auto h=table.find(v);
    if(h==table.end()){
        Charge p=profile(v),order={0,1,2,3,4,5,6};
        stable_sort(order.begin(),order.end(),[&](int i,int j){return p[i]<p[j];});
        Perm t={};
        for(int i=0;i<7;i++)t[1<<order[i]]=1<<i;
        for(int l=1;l<128;l++)t[l]=t[l&-l]|t[l&(l-1)];
        h=table.emplace(v,t).first;
    }
    for(auto &x:a)x=h->second[x];
    for(auto &x:b)x=h->second[x];
    return id.at(pack(a,b));
}
using Vrow=map<int,ll>;
using Row=vector<pair<int,ll>>;
Row primitive(const Vrow& x){
    ll g=0;Row q; for(auto [i,v]:x)if(v){q.emplace_back(i,v);g=gcd(g,v);}
    if(g){
        if(q[0].second<0)g=-g;
        for(auto& h:q)h.second/=g;
    }
    return q;
}
void print(const Vrow& x){
    int k=0;for(auto [i,v]:x)if(v)k++;cout<<k;
    for(auto [i,v]:x)if(v)cout<<" "<<i<<" "<<v;cout<<"\n";
}
void equalities(){
    map<int,vector<Triple>> G;
    for(int a:T)for(int b:T)for(int c:T)if(a<=b&&b<=c)
        G[d[a]+d[b]+d[c]].push_back({a,b,c});
    map<Row,vector<int>> H;
    for(auto& [u,R]:G){
        Charge p=profile(u);if(!is_sorted(p.begin()+2,p.end()))continue;
        for(auto a:R){
            auto [e,f,g]=a;
            if(is_sorted(p.begin(),p.end())){
                for(auto b:R)if(a<=b){
                    auto [j,k,l]=b;
                    for(int v:P){
                        Vrow z;
                        for(int t:T)z[idx({e,f,g,t},{j,k,l,t})]+=((t&v)==v?6:-1);
                        auto norm=primitive(z);if(!norm.empty())H.emplace(norm,vector<int>{v,e,f,g,j,k,l});
                    }
                }
            }
            if(p[0]==3||p[1]==0)continue;
            auto it=G.find(u+d[1]-d[2]);if(it==G.end())continue;
            for(auto b:it->second){
                auto [j,k,l]=b;
                Vrow z;
                for(int s:P)if((s&3)==0)z[idx({e,f,g,1|s},{j,k,l,2|s})]++;
                auto norm=primitive(z);if(!norm.empty())H.emplace(norm,vector<int>{0,e,f,g,j,k,l});
            }
        }
    }
    cerr<<"equalities "<<H.size()<<endl;assert(H.size()==756);
    for(auto &[r,k]:H){
        cout<<r.size();for(auto [i,v]:r) cout<<" "<<i<<" "<<v;cout<<"\n";
    }
}
// The off-diagonal (p,q) entry for adjacent pairs is the sum of
// conjugate(c_{p+i}) * c_{q+i} over i outside their union.
bool adjacent(int a,int b){return count(a&b)==1;}
vector<Term> edge[128][128];
void objectives(Mat& groups0){
    Vrow norm,fourth;
    for(auto& [q,G]:groups0)for(auto a:G)
        norm[idx(a,a)]+=(ll)orbit(profile(q))*orbit(a);
    for(int a:P)for(int b:P)if(adjacent(a,b))
        for(int i=1;i<=64;i*=2)if(!((a|b)&i))
            edge[a][b].push_back({b|i,a|i});
    // There are 210 ordered first edges. Relabel just the first edge.
    const int p=3,q=5;
    for(int r:P)for(int t:P){
        if(!adjacent(q,r)||!adjacent(r,t)||!adjacent(t,p))continue;
        for(auto [a,e]:edge[p][q])for(auto [b,f]:edge[q][r])
            for(auto [c,g]:edge[r][t])for(auto [d,h]:edge[t][p])
                fourth[idx({a,b,c,d},{e,f,g,h})]+=210;
    }
    print(norm);print(fourth);
    cerr<<"normalization, fourth trace: "<<norm.size()<<" "<<fourth.size()<<endl;
}

int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    for(int v=0;v<128;v++){
        for(int i=0;i<7;i++)if(v&(1<<i))d[v]|=1<<(3*i);
        if(count(v)==2)P.push_back(v);
        if(count(v)==3)T.push_back(v);
    }
    auto G=groups(0);library(G);
    assert(n==589);
    objectives(G);
    equalities();
    vector<pair<int,vector<Quad>>> pool;
    for(int neg=0;neg<=2;neg++){
        if(neg)G=groups(neg);
        for(auto& item:G)pool.emplace_back(neg,item.second);
    }
    // At most 2000 entries of magnitude <= 20000 in a probe.
    // Hence each coefficient is bounded by 1.6 * 10^15.
    map<int,vector<uint16_t>> look;
    for(int s=0;s<110;s++){
        int g,m;
        cin>>g>>m;
        assert(cin && g>=0 && g<(int)pool.size() && m>=1 && m<=2000);
        auto& [neg,Tup]=pool[g];
        assert((int)Tup.size()==m);
        vector<ll> u(m);
        for(ll& w:u){cin>>w;assert(cin && -20000<=w && w<=20000);}
        auto& grid=look[g];
        if(grid.empty()){
            for(int i=0;i<m;i++)for(int j=0;j<=i;j++){
                Quad a=Tup[i],b=Tup[j];
                for(int k=4-neg;k<4;k++)swap(a[k],b[k]);
                grid.push_back(idx(a,b));
            }
        }
        vector<ll> z(n);
        size_t t=0;
        for(int i=0;i<m;i++)for(int j=0;j<=i;j++){
            z[grid[t++]]+=u[i]*u[j]*(i==j?1:2);
        }
        Vrow row;
        for(int i=0;i<n;i++)if(z[i])row[i]=z[i];
        print(row);
    }
    cin>>ws;
    assert(cin.eof());
    cerr<<"squares 110, groups used "<<look.size()<<endl;
}
