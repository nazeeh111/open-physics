// Exact extension question for k<=5 bases with two or three available rays.
// Outer loop runs through base-intersection graphs of the available rays.
// Inner loop kills independent transversals using candidate contacts.
#include <algorithm>
#include <array>
#include <map>
#include <set>
#include <vector>
#include <cstdio>
#include <cassert>
#include <cstdlib>
#include <string>
using namespace std;
using W=uint32_t;
inline W b(int u){return 1u<<u;}
inline int id(W m){assert(m);return __builtin_ctz(m);}
inline int len(W m){return __builtin_popcount(m);}
#define FOR(l,m) for(W l=(m);l;l&=l-1)
using Table=array<W,20>;
using Lists=array<W,6>;
int n,k;Lists L;Table g,J;
vector<W> init;
long long nodes=0,roots=0,emits=0;
map<string,int> results;
bool legal(){
 for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(len(g[i]&g[j])>1)return false;
 for(int i=0;i<k;++i)for(int j=0;j<i;++j)if(len(L[i]&L[j])>1)return false;
 return true;
}
W near(int i){
 W f=g[i]|b(i);
 FOR(x,g[i])f|=g[id(x)];
 W u=f;
 FOR(x,f&~(g[i]|b(i)))u|=g[id(x)];
 return u;
}
void transversals(W mark,W hit,W closed){
 if(!hit){init.push_back(mark);return;}
 FOR(y,L[id(hit)]&~closed){
    int u=id(y);transversals(mark|b(u),hit&~J[u],closed|g[u]);
 }
}
int depth(W mark,W block){
 W opts=0;
 for(int j=0;j<k;++j)if(!(L[j]&mark)){
   W q=L[j]&~block;
   if(!q)return 1;
   if(len(q)==1)opts|=q;
 }
 int cost=100;
 FOR(v,opts)cost=min(cost,1+depth(mark|b(id(v)),block|g[id(v)]));
 return cost;
}
void output(){
 ++emits;
 int single=0,shared=0,extra=0;string best="~";
 for(int j=0;j<k;++j){
    single+=len(L[j])==2;
    vector<int> steps;
    FOR(q,L[j]){
       int i=id(q);
       steps.push_back(depth(b(i),g[i]));
    }
    sort(steps.rbegin(),steps.rend());
    string s=to_string(steps.size());
    for(int x:steps)s+=char('0'+min(x,9));
    best=min(best,s);
 }
 for(int i=0;i<n;++i){
    shared+=len(J[i])-1;
    FOR(q,g[i]& (b(i)-1))if(!(J[id(q)]&J[i]))++extra;
 }
 string key=to_string(k)+" bases, "+to_string(single)+" binary, "+to_string(shared)+" repetitions, "+to_string(extra)+" additional pairs, split "+best;
 ++results[key];
 if(getenv("EMIT")){
    printf("%d %d",n,k);
    for(int j=0;j<k;++j)printf(" %x",L[j]);
    for(int i=0;i<n;++i)printf(" %x",g[i]);
    puts("");
 }
}
void dfs(Table opt,const vector<W>& marks){
 ++nodes;
 int best=1000;W select=0;
 for(auto q:marks){
    int v=0;FOR(x,q)v+=len(opt[id(x)]&x);
    if(!v)return;
    if(v<best){select=q;best=v;if(v==1)break;}
 }
 if(!select){output();return;}
 FOR(x,select){
   int i=id(x);
   FOR(y,opt[i]&x){
      int j=id(y);assert(j>i);
      opt[i]^=b(j);opt[j]^=b(i);
      g[i]|=b(j);g[j]|=b(i);
      Table next=opt;
      for(int v=0;v<n;++v)next[v]&=~near(v);
      vector<W> stay;
      W both=b(i)|b(j);
      for(W q:marks)if((q&both)!=both)stay.push_back(q);
      dfs(next,stay);
      g[j]^=b(i);g[i]^=b(j);
   }
 }
}
bool build(W type,const Lists& E){
    n=0;J.fill(0);L.fill(0);g.fill(0);
    auto clique=[&](W S){FOR(t,S)if(S&~E[id(t)])return false;return true;};
    // Each maximal clique of at least two bases has a unique common ray.
    for(W h=1;h<b(k);++h)if(len(h)>=2&&clique(h)){
       bool maximal=true;
       FOR(v,(b(k)-1)^h)if(!(h&~E[id(v)]))maximal=false;
       if(maximal){
          FOR(v,h)L[id(v)]|=b(n);
          J[n++]=h;
       }
    }
    for(int i=0;i<k;++i){
       int r=2+((type>>i)&1);
       if(len(L[i])>r)return false;
       while(len(L[i])<r){
          J[n]=b(i);L[i]|=b(n);++n;
       }
       FOR(v,L[i])g[id(v)]|=L[i]^b(id(v));
    }
    if(!legal())return false;
    for(int i=0;i<k;++i)for(int j=0;j<i;++j)assert(bool(L[i]&L[j])==bool(E[i]&b(j)));
    return true;
}
W code(W type,const Lists& E,const array<int,6>& q){
    W r=0;
    for(int i=0;i<k;++i)r=2*r+bool(type&b(q[i]));
    for(int i=0;i<k;++i)for(int j=0;j<i;++j)r=2*r+bool(E[q[i]]&b(q[j]));
    return r;
}
int main(int argc,char**argv){
    int top=argc>=2?atoi(argv[1]):5;
    assert(top>0&&top<=5);
    for(k=1;k<=top;++k){
       W size=b(k*(k-1)/2);
       for(W type=0;type<b(k);++type)for(W group=0;group<size;++group){
           Lists e{};int edge=0;
           for(int i=0;i<k;++i){
              e[i]=b(i);
              for(int j=0;j<i;++j,++edge)if(group&b(edge)){
                 e[i]|=b(j);e[j]|=b(i);
              }
           }
           array<int,6> q{0,1,2,3,4,5};
           W z=code(type,e,q);bool keep=true;
           while(next_permutation(q.begin(),q.begin()+k))if(code(type,e,q)<z){keep=false;break;}
           if(!keep||!build(type,e))continue;
           ++roots;
           init.clear();transversals(0,b(k)-1,0);
           Table opt{};
           for(int j=0;j<n;++j)opt[j]=(b(n)-1)&~near(j);
           dfs(opt,init);
       }
       fprintf(stderr,"k<=%d roots %lld nodes %lld graphs %lld\n",k,roots,nodes,emits);
       if(k<=4)assert(!emits);
    }
    for(auto& item:results)fprintf(stderr,"%s: %d\n",item.first.c_str(),item.second);
}
