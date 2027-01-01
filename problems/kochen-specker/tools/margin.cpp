// Verify a common cover for all old sets with a fixed new supplement.
// The q values always name deleted old rays. No new ray is omitted.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <map>
#include <set>
#include <vector>
#include <unordered_map>
#include <iostream>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using U=uint64_t;using V=array<int64_t,3>;
int bits(U m){return __builtin_popcountll(m);}
int first(U m){assert(m);return __builtin_ctzll(m);}
U b(int i){return U(1)<<i;}
int64_t inner(const V& v,const V& w){return v[0]*w[0]+v[1]*w[1]+v[2]*w[2];}
constexpr int Base=49;
struct Problems{
    int n,k;
    V v[64];
    U adj[64];
    vector<U> old,added,links;
    map<U,U> common;
    vector<U> start;
    long long uses=0,written=0,blocks=0;
    void rays(int i,int last){
        for(;i<last;++i){
            for(int64_t& a:v[i])assert(cin>>a&&-12000<=a&&a<=12000);
            assert(inner(v[i],v[i])>0);
        }
    }
    void collect(){
        old.clear();added.clear();links.clear();
        fill(begin(adj),end(adj),0);
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            auto q=inner(v[i],v[j]);
            assert(q*q<inner(v[i],v[i])*inner(v[j],v[j]));
            if(!q){
                adj[i]|=b(j);adj[j]|=b(i);
                links.push_back(b(i)|b(j));
                for(int h=0;h<j;++h)if(!inner(v[h],v[i])&&!inner(v[h],v[j]))
                    (i<Base?old:added).push_back(b(h)|b(i)|b(j));
            }
        }
        assert(old.size()==26);
    }
    bool extend(U off,U on)const{
        for(U t:added)if(!(t&(on|off))){
            U options=t&~(b(Base)-1);
            while(options){
                int v=first(options);options&=options-1;
                if(!(adj[v]&on)&&extend(off,on|b(v)))return true;
            }
            return false;
        }
        return true;
    }
    void startcase(){
        int count;assert(cin>>k>>count&&1<=k&&k<=12&&count>0);n=k+Base;
        rays(0,Base);
        for(int i=0;i<count;++i){
            U q,m;assert(cin>>q>>m&&q<b(Base)&&m<b(Base)&&!(m&q));
            assert(common.emplace(q,m).second);
            start.push_back(q);
        }
    }
    void check(int ix){
        rays(Base,n);
        collect();
        char c;int id;assert(cin>>c>>id&&c=='G'&&id==ix);
        vector<U> F=start;
        map<U,U> W;
        size_t nb=0;
        while(cin>>c){
            if(c=='E')break;
            U x;assert(cin>>x&&x<b(Base));
            if(c=='W'){
                U y;assert(cin>>y&&y<b(n)&&!(x&y));
                for(auto e:links)assert((e&y)!=e);
                for(auto t:old)assert(t&(x|y));
                for(auto t:added)assert(t&(x|y));
                assert(W.emplace(x,y).second);
            }else{
                assert(c=='B'&&bits(x)>30-k);
                ++nb;
                // Maintain the minimal sets that hit all blocks so far.
                unordered_map<U,U> tails;
                vector<U> G;
                for(U v:F)if(U q=v&x){
                    G.push_back(v);
                    if(!(q&(q-1)))tails[v^q]|=q;
                }
                for(U v:F)if(!(v&x)){
                    U left=x;
                    for(U t=v;;t=(t-1)&v){
                        auto it=tails.find(t);
                        if(it!=tails.end())left&=~it->second;
                        if(!left||!t)break;
                    }
                    while(left){
                        G.push_back(v|(left&-left));left&=left-1;
                    }
                }
                F.swap(G);
            }
        }
        size_t r,s,t;
        assert(c=='E'&&cin>>r>>s>>t&&r==nb&&s==W.size()&&t==F.size());
        written+=s;blocks+=r;
        for(U x:F){
           if(W.erase(x))continue;
           auto a=common.find(x);assert(a!=common.end());
           assert(extend(x,a->second));++uses;
        }
        assert(W.empty());
    }
};
int main(){
    int count;assert(cin>>count&&count>0);
    Problems P;P.startcase();
    for(int i=1;i<=count;++i){
        P.check(i);
        if(!(i%500))cerr<<i<<" verified"<<endl;
    }
    cin>>ws;assert(cin.eof()&&!cin.bad());
    cout<<"END "<<count<<" cases "<<P.blocks<<" blocks "<<P.written<<" explicit colourings "<<P.uses<<" extensions"<<endl;
    assert(cout);return 0;
}
