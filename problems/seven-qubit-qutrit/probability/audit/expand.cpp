// Independent replay: expand the matrix operations and whole square probes.
// Lookup by sorting seven columns after all 4!^2 x 2 slot actions.
// No moment assembly, group projection, or SDP code is used here.
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
#include <numeric>
#include <unordered_map>
using namespace std;
using L=long long;
using U=uint64_t;
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using W=array<int,4>;
using vec=vector<L>;
U scatter[128];
unordered_map<U,int> labels;
vector<int> triples,pairs;
int n;
U canon(U k){
    array<uint8_t,7> c;
    for(int i=0;i<7;i++) c[i]=static_cast<uint8_t>(k>>(8*i));
    sort(c.begin(),c.end());
    U q=0;
    for(int u:c)q=q*256+u;
    return q;
}
U enc(int i){
    assert(i>=0&&i<128&&__builtin_popcount(i)==3);
    return scatter[i];
}
int findmon(U positive,U negative){
    auto q=labels.find(canon(positive|(negative<<4)));
    if(q==labels.end()){cerr<<"nonneutral or unlisted monomial\n";abort();}
    return q->second;
}
U mon(const W& a){
    U r=0;for(int i=0;i<4;i++)r|=enc(a[i])<<i;
    return r;
}
void dictionary(){
    cin>>n;assert(n==589);
    for(int s=0;s<n;s++){
        W a,b;
        for(int& j:a)cin>>j;for(int& j:b)cin>>j;
        sort(a.begin(),a.end());sort(b.begin(),b.end());
        for(int i=1;i<=64;i*=2){
            int v=0;
            for(int j:a)v+=!!(i&j);
            for(int j:b)v-=!!(i&j);
            assert(!v);
        }
        do{
          do{
            U x=mon(a),y=mon(b);
            for(U t:{canon(x|(y<<4)),canon(y|(x<<4))}){
                auto q=labels.emplace(t,s);
                assert(q.first->second==s);
            }
          }while(next_permutation(b.begin(),b.end()));
        }while(next_permutation(a.begin(),a.end()));
    }
    assert(cin);
    cerr<<"signature count "<<labels.size()<<endl;
}
struct Factor{U x,y;};
void dump(const vec& z){
    for(L g:z)cout<<g<<' ';cout<<'\n';
}
void objectives(){
    vector<Factor> R;
    for(int a:triples)for(int b:triples){
        U x=enc(a)+2*enc(b);R.push_back({x,x});
    }
    vec norm(n),fourth(n);
    for(auto u:R)for(auto v:R)
        norm[findmon(u.x+(v.x<<2),u.y+(v.y<<2))]++;
    // For all 441 ordered endpoints, sum the squared modulus of
    // the entry of the square of the Hermitian matrix.  No reduction
    // on the endpoint pair or on intermediate sites.
    for(int p:pairs)for(int r:pairs){
        vector<Factor> path;
        for(int q:pairs){
            if(__builtin_popcount(q^p)!=2||__builtin_popcount(q^r)!=2)continue;
            for(int a:triples)if((a&q)==q){
                int x=a^q;
                if(x&p)continue;
                for(int b:triples)if((b&q)==q){
                    int y=b^q;
                    if(y&r)continue;
                    path.push_back({enc(a)+2*enc(r|y),enc(p|x)+2*enc(b)});
                }
            }
        }
        for(auto u:path)for(auto v:path)
            fourth[findmon(u.x+(v.y<<2),u.y+(v.x<<2))]++;
    }
    dump(norm);dump(fourth);
    cerr<<"expanded normalization and all 441 squared entries\n";
}
void equations(){
    int l;cin>>l;assert(l>0);
    for(int idx=0;idx<l;idx++){
        int r;W a,b;
        cin>>r;for(int i=0;i<3;i++)cin>>a[i];for(int i=0;i<3;i++)cin>>b[i];
        vec row(n);
        if(r){
            assert(r>0&&r<128&&__builtin_popcount(r)==2);
            for(int t:triples){
                a[3]=b[3]=t;
                row[findmon(mon(a),mon(b))]+=((t&r)==r?6:-1);
            }
        }else{
            for(int p:pairs)if(!(p&3)){
                a[3]=1|p;b[3]=2|p;
                row[findmon(mon(a),mon(b))]++;
            }
        }
        L g=0;for(L w:row)g=gcd(g,w);assert(g>0);
        for(L w:row)if(w){if(w<0)g=-g;break;}
        for(L& w:row)w/=g;
        dump(row);
    }
    cerr<<"expanded "<<l<<" equalities\n";
}
void squares(){
    int l;cin>>l;
    for(int s=0;s<l;s++){
        int f,d;cin>>f>>d;assert(f>=0&&f<=4&&d>0&&d<=2000);
        struct Term{L c;U a,b;};
        vector<Term> Q;
        for(int h=0;h<d;h++){
            int w;cin>>w;assert(w>=-20000&&w<=20000);
            U a=0,b=0;
            for(int j=0;j<4;j++){
                int t;cin>>t;
                if(j<f)b|=enc(t)<<(j+4-f);
                else a|=enc(t)<<(j-f);
            }
            Q.push_back({w,a,b});
        }
        vec row(n);
        for(auto u:Q)for(auto v:Q)row[findmon(u.a|v.b,u.b|v.a)]+=u.c*v.c;
        dump(row);
    }
    cerr<<"expanded "<<l<<" squares\n";
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int j=0;j<128;j++){
        if(__builtin_popcount(j)==2)pairs.push_back(j);
        if(__builtin_popcount(j)==3)triples.push_back(j);
        for(int k=0;k<7;k++)if(j>>k&1)scatter[j]|=U(1)<<(8*k);
    }
    dictionary();equations();squares();objectives();
    assert(cin);cin>>ws;assert(cin.eof());
}
