// Integer elimination on equal products of sines. Output is a list of
// weighted length-three paths. No LP library or external graph code.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <vector>
#include <numeric>
#include <chrono>
#include <random>
#include <string>
using namespace std;
using M=uint32_t;
using I=long long;
using W=__int128_t;
using Path=array<int,4>;
static int fst(M v){return __builtin_ctz(v);}
static M bit(int i){return M(1)<<i;}
#define LOOP(t,m) for(M t=(m);t;t&=t-1)
struct Bound{};
using P=pair<int,I>;
using Vec=vector<P>;
const int WIDTH=1024;
static int key(int i,int j){return min(i,j)*32+max(i,j);}
struct Row {
 Vec a,w;
 I get(int k)const{
  for(auto [id,u]:a){if(id==k)return u;if(id>k)break;}
  return 0;
 }
 void mix(const Row& b,I x,I y){
   I f=gcd(x,y);x/=f;y/=f;
   I d=0;
   auto sub=[&](Vec& l,const Vec& r){
    Vec v;v.reserve(l.size()+r.size());
    auto j=r.begin();
    auto put=[&](int i,W z){
      if(z){
       if(z>(W(1)<<55)||z<-(W(1)<<55))throw Bound();
       if(d!=1)d=gcd(d,I(z));
       v.emplace_back(i,I(z));
      }
    };
    for(auto [i,s]:l){
     while(j!=r.end()&&j->first<i){put(j->first,W(y)*j->second);++j;}
     W z=W(x)*s;
     if(j!=r.end()&&j->first==i){z+=W(y)*j->second;++j;}
     put(i,z);
    }
    for(;j!=r.end();++j)put(j->first,W(y)*j->second);
    l.swap(v);
   };
   sub(a,b.a);sub(w,b.w);
   if(d>1){for(auto& p:a)p.second/=d;for(auto& p:w)p.second/=d;}
 }
};
struct Graph {
 int n;
 M g[32]{};
 bool strict[2*WIDTH]{};
 vector<Path> paths;
 Graph(const string& line){
   n=line[0]-63;assert(n>=1&&n<=31);
   assert(int(line.size())==1+(n*(n-1)+11)/12);
   int k=0;
   for(int j=0;j<n;++j)for(int i=0;i<j;++i,++k)if((line[1+k/6]-63)&(32>>(k%6))){
      g[i]|=bit(j);g[j]|=bit(i);
   }
   for(int q=0;q<n;++q)LOOP(e,g[q]&~(bit(q)-1)){
    int r=fst(e);
    LOOP(x,g[q]^bit(r))LOOP(y,g[r]^bit(q))if(fst(x)!=fst(y)){
      int p=fst(x),t=fst(y);
      assert(!(g[p]&bit(t)));
      paths.push_back({p,q,r,t});
      strict[key(p,t)]=strict[key(p,t)+WIDTH]=true;
    }
   }
 }
 Vec solve(int pass)const{
   int list[2*WIDTH];iota(list,list+2*WIDTH,0);
   mt19937 rng(17+pass);
   if(pass)shuffle(list+WIDTH,list+2*WIDTH,rng);
   bool required[2*WIDTH];
   for(int i=0;i<2*WIDTH;++i)required[list[i]]=strict[i];
   vector<Row> rows(2*WIDTH);
   vector<int> ix;
   vector<int> order(paths.size());iota(order.begin(),order.end(),0);
   if(pass)shuffle(order.begin(),order.end(),rng);
   auto check=[&](const Row& s)->Vec{
     if(s.a.empty())return {};
     bool any=false,neg=s.a.front().second<0;
     for(auto [i,c]:s.a){if((c<0)!=neg)return {};any|=required[i];}
     if(!any)return {};
     Vec out=s.w;if(neg)for(auto& z:out)z.second*=-1;return out;
   };
   for(int id:order){
     auto [p,q,r,t]=paths[id];
     Row now;
     now.a.emplace_back(key(p,t),1);now.w.emplace_back(id,1);
     if(!(g[p]&bit(r)))now.a.emplace_back(list[WIDTH+key(p,r)],-1);
     if(!(g[q]&bit(t)))now.a.emplace_back(list[WIDTH+key(q,t)],-1);
     sort(now.a.begin(),now.a.end());
     while(!now.a.empty()){
       if(auto pf=check(now);!pf.empty())return pf;
       auto [i,c]=now.a.front();
       if(rows[i].a.empty()){rows[i]=std::move(now);ix.push_back(i);break;}
       if(now.a.size()<rows[i].a.size()||(now.a.size()==rows[i].a.size()&&now.w.size()<rows[i].w.size()))swap(rows[i],now);
       now.mix(rows[i],rows[i].a.front().second,-now.a.front().second);
     }
   }
   sort(ix.rbegin(),ix.rend());
   for(int i:ix){
     Row& r=rows[i];int last=i;
     for(;;){
       int j=-1;I a=0;
       for(auto [k,c]:r.a)if(k>last&&!rows[k].a.empty()){j=k;a=c;break;}
       if(j<0)break;
       r.mix(rows[j],rows[j].a.front().second,-a);last=j;
       if(auto pf=check(r);!pf.empty())return pf;
     }
   }
   // Dual simplex. The strict columns may all be bounded below by 1,
   // since there are finitely many and the equations are homogeneous.
   for(int t=0;t<3000;++t){
     int i=-1;
     for(int k:ix)if(i==-1||k<i){
       W z=0;
       for(auto [j,c]:rows[k].a)if(required[j])z+=c;
       if(z*rows[k].get(k)>0)i=k;
     }
     if(i<0)return {};
     const I sign=rows[i].get(i);
     int j=-1;I mul=0;
     for(auto [q,t]:rows[i].a)if((t<0)!=(sign<0)){j=q;mul=t;break;}
     if(j<0)return check(rows[i]);
     for(int k:ix)if(k!=i){
       if(I z=rows[k].get(j)){
         rows[k].mix(rows[i],mul,-z);
         if(auto pf=check(rows[k]);!pf.empty())return pf;
       }
     }
     rows[j]=std::move(rows[i]);
     *find(ix.begin(),ix.end(),i)=j;
   }
   return {};
 }
};
int main(int argc,char**argv){
 auto start=chrono::steady_clock::now();
 int idx=0,failed=0,large=0;
 for(int h=1;h<argc;++h){
   ifstream f(argv[h]);assert(f);
   string line;int nline=0;
   while(f>>line){
     ++idx;++nline;
     Graph a(line);Vec proof;
     for(int run=0;run<4;++run){
       try{proof=a.solve(run);break;}catch(Bound&){++large;}
     }
     printf("[%d,",idx);
     if(!proof.empty()){
       printf("[");bool first=true;
       for(auto [i,z]:proof){
        auto [p,q,r,t]=a.paths[i];
        printf("%s[%d,%d,%d,%d,%lld]",first?"":",",p,q,r,t,z);first=false;
       }
       printf("]");
     }else{printf("null");++failed;}
     puts("]");
     if(idx%500==0){fprintf(stderr,"%d unresolved %d overflows %d time %.1f\n",idx,failed,large,chrono::duration<double>(chrono::steady_clock::now()-start).count());fflush(stdout);}
   }
   fprintf(stderr,"%s: %d, cumulative %d unresolved %d overflows %d\n",argv[h],nline,idx,failed,large);
 }
}
