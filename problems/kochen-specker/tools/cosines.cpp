// Independent interval verifier for the 20-ray equality calculation.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using I=int64_t;using M=uint32_t;
static constexpr I W=900000000;
#ifndef DIM
#define DIM 20
#endif
static constexpr int N=DIM;
static_assert(N<=30);
static int count(M a){return __builtin_popcount(a);}
static M bit(int i){return M(1)<<i;}
inline int first(M a){return __builtin_ctz(a);}
#define EACH(x,s) for(M x=(s);x;x&=x-1)
int vertices(int i,int j){return min(i,j)+N*max(i,j);}
int cases=0,leaves=0;
struct Fail{};
struct Item { I lo=0,hi=W; };
struct Data {
  array<Item,N*N> x;
  bool dirty=false;
  void restrict(int i,I a,I b){
      Item &v=x[i];
      if(a>v.lo){v.lo=a;dirty=true;}
      if(b<v.hi){v.hi=b;dirty=true;}
      if(v.lo>v.hi||(v.lo>=W&&i%N!=i/N))throw Fail{};
  }
  void fit(int i,int j,int k){
      restrict(i,W-x[j].hi-x[k].hi,W-x[j].lo-x[k].lo);
  }
  // Must have x[k]=(1-x[i])(1-x[j]). Orient each propagation separately.
  void lowerUpper(int i,int j,int k){
      auto X=x[k],Y=x[j];
      I d=W-Y.lo,e=W-Y.hi;
      if(d<=0||X.hi<=0)throw Fail{};
      I upper=W-X.lo*W/d;
      I lower=e?W-(X.hi*W+e-1)/e:0;
      restrict(i,lower,upper);
  }
};
struct Check {
    array<M,N> adj;
    vector<M> tri;
    vector<array<int,3>> eq,multi;
    vector<array<int,2>> sep;
    int derived(int i,int j)const{
        if(adj[i]&bit(j))return 0;
        set<M> current{bit(i)|bit(j)};
        for(int cost=1;cost<=5&&!current.empty();++cost){
            set<M> next;
            for(M m:current){
                M ban=0;
                EACH(v,m)ban|=adj[first(v)];
                assert(!(m&ban));
                for(M a:tri)if(!(a&m)){
                    M left=a&~ban;
                    if(!left)return cost;
                    if(count(left)==1)next.insert(m|left);
                }
            }
            current.swap(next);
        }
        return 6;
    }
    void init(Data& now){
        for(int i=0;i<N;++i){
            assert(adj[i]<bit(N)&&!(adj[i]&bit(i)));
            for(int j=0;j<i;++j){
                assert(bool(adj[i]&bit(j))==bool(adj[j]&bit(i)));
                assert(count(adj[i]&adj[j])<=1);
            }
        }
        for(int i=0;i<N;++i)EACH(b,adj[i]& (bit(i)-1)){
            int j=first(b);
            for(int u=0;u<N;++u)sep.push_back({vertices(u,i),vertices(u,j)});
            EACH(a,adj[j]&adj[i]& (bit(j)-1)){
               int k=first(a);tri.push_back(bit(i)|bit(j)|bit(k));
               for(int u=0;u<N;++u)eq.push_back({vertices(u,i),vertices(u,j),vertices(u,k)});
            }
            EACH(r,adj[i]^bit(j))EACH(s,adj[j]^bit(i)){
               int l=first(r),h=first(s);
               if(l!=h)multi.push_back({vertices(l,j),vertices(h,i),vertices(l,h)});
            }
        }
        for(int i=0;i<N;++i){
            now.restrict(vertices(i,i),W,W);
            for(int j=0;j<i;++j){
                constexpr I c[]={0,0,W/9,W/5,3113*W/10000,49*W/100,W};
                now.restrict(vertices(i,j),0,c[derived(i,j)]);
            }
        }
    }
    bool impossible(Data s)const{
        try{
            for(int t=0;t<200;++t){
               s.dirty=false;
               for(auto [i,j,k]:multi){
                  s.lowerUpper(i,j,k);s.lowerUpper(j,i,k);
                  auto a=s.x[i],b=s.x[j];
                  s.restrict(k,(W-a.hi)*(W-b.hi)/W,((W-a.lo)*(W-b.lo)+W-1)/W);
                  if(!s.x[k].hi)throw Fail{};
               }
               for(auto [i,j]:sep){
                   s.restrict(j,0,W-s.x[i].lo);s.restrict(i,0,W-s.x[j].lo);
               }
               for(auto [i,j,k]:eq){
                   s.fit(i,j,k);s.fit(j,i,k);s.fit(k,i,j);
               }
               if(!s.dirty)break;
            }
        }catch(Fail){return true;}
        return false;
    }
    void visit(Data s,int depth)const{
        int c;assert(cin>>c);
        if(!c){++leaves;assert(impossible(s));return;}
        int i,j;I mid;
        assert(c==1&&depth<64&&cin>>i>>j>>mid);
        assert(0<=i&&i<j&&j<N&&0<mid&&mid<W/10);
        int z=vertices(i,j);Data right=s;
        s.x[z].hi=min(s.x[z].hi,10*mid);
        right.x[z].lo=max(s.x[z].lo,10*mid);
        // All subintervals are closed, so the cut itself is checked.
        assert(s.x[z].lo<=s.x[z].hi&&right.x[z].lo<=right.x[z].hi);
        visit(s,depth+1);visit(right,depth+1);
    }
};
int main(){
    int n;
    while(cin>>n){
        assert(n==N);
        Check item;Data first;
        for(M& e:item.adj)assert(cin>>e);
        item.init(first);item.visit(first,0);++cases;
    }
    assert(cin.eof()&&cases);
    cout<<cases<<" cases checked with "<<leaves<<" interval leaves\n";
    return 0;
}
