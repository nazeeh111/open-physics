// Count unlabelled square-free unions of triangles by their connected components.
// Edges of the intersection graph of the bases determine the shared rays.
// No code for graph generation, labelling or isomorphism is imported.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <vector>
using namespace std;
using M=uint32_t;
using U=uint64_t;
static inline int len(M m){return __builtin_popcount(m);}
static inline int first(M m){return __builtin_ctz(m);}
static inline M bit(int i){return M(1)<<i;}
#define EACH(t,m) for(M t=(m);t;t&=t-1)
int N,cut=-1,parts=1,part=0,maxB=30,emit=0,minB=0;
U tot[32][32],calls=0,iso=0,raw=0,roots=0;
auto start=chrono::steady_clock::now();
struct State{
 int n,b;
 M base[32]; // incident rays
 M inc[32];  // incident bases
 M dg[32];   // dual graph on bases
 M g[32];    // orthogonality edges within bases
};
static U combine(U x){
 x^=x>>32; x*=0xd6e8feb86659fd93ULL;x^=x>>32;
 return x;
}
// Canonical form of a graph with a set of flagged vertices.
// Individualization/refinement, with twin pruning. Equal codes imply isomorphism.
using Code=vector<M>;
Code canon(const State& s,Code cells) {
 for(;;){
  Code out;
  for(M cell:cells){
   if(!(cell&(cell-1))){out.push_back(cell);continue;}
   map<Code,M> groups;
   EACH(k,cell){
    M x=s.dg[first(k)]; Code k0;
    for(M z:cells)k0.push_back(len(x&z));
    groups[k0]|=k&-k;
   }
   for(auto &g:groups)out.push_back(g.second);
  }
  if(out.size()==cells.size())break;
  cells.swap(out);
 }
 int loc=-1,sz=100;
 for(int j=0;j<int(cells.size());++j)if(1<len(cells[j])&&len(cells[j])<sz){sz=len(cells[j]);loc=j;}
 if(loc<0){
  Code r;
  for(M i:cells){
   M v=0;for(M j:cells)v=(v<<1)|bool(s.dg[first(i)]&j);
   r.push_back(v);
  }
  return r;
 }
 Code best;
 M done=0;
 EACH(x,cells[loc]){
  M a=x&-x;int j=first(x);
  bool twin=false;
  EACH(y,done)if(!((s.dg[j]^s.dg[first(y)])&~(a|(y&-y)))){twin=true;break;}
  if(twin)continue;
  done|=a;
  Code next=cells; next[loc]^=a;next.insert(next.begin()+loc,a);
  auto u=canon(s,next);
  if(best.empty()||u<best)best=std::move(u);
 }
 return best;
}
Code form(const State& s,M marked){
 ++iso;Code z{marked};
 if(M m=(bit(s.b)-1)^marked) z.push_back(m);
 auto x=canon(s,z);x.push_back(len(marked));return x;
}
// Equivalence is certified by a full adjacency-preserving bijection.
// The fingerprints merely shrink its search domains. Their collisions are harmless.
struct Auto{
 const State& s;
 M domain[32],image[32];
 bool search(M pending,M used){
  if(!pending)return true;
  int best=33,x=-1;M opts=0;
  EACH(k,pending){
   int i=first(k);
   M a=domain[i]&~used;
   if(!a)return false;
   EACH(t,s.dg[i]&~pending)a&=s.dg[first(image[first(t)])];
   int sz=len(a);if(!sz)return false;
   if(sz<best){x=i;opts=a;best=sz;if(sz==1)break;}
  }
  EACH(k,opts){
   image[x]=k&-k;
   if(search(pending^bit(x),used|image[x]))return true;
  }
  return false;
 }
 bool equivalent(M a,M b){
  if(a==b)return true;
  if(len(a)!=len(b))return false;
  M full=bit(s.b)-1;
  U h[32];
  for(int i=0;i<s.b;++i)h[i]=combine(1+len(s.dg[i]));
  for(int r=0;r<2;++r){
   U tmp[32];
   for(int i=0;i<s.b;++i){
    U c=h[i]*1234567;EACH(k,s.dg[i])c+=h[first(k)];
    tmp[i]=combine(c);
   }
   memcpy(h,tmp,s.b*sizeof(U));
  }
  for(int i=0;i<s.b;++i){
   M group=0;
   EACH(t,((bit(i)&a)?b:(full^b)))if(h[first(t)]==h[i])group|=t&-t;
   if(!group)return false;
   domain[i]=group;
  }
  return search(full,0);
 }
};
// Removing a basis must leave a connected intersection graph.
bool removable(const State& s,int x){
 M rest=(bit(s.b)-1)^bit(x);
 if(!rest)return true;
 M need=s.dg[x],seen=0,front=need&-need;
 while(front){
  seen|=front;if(!(need&~seen))return true;
  M f=0;EACH(t,front)f|=s.dg[first(t)];
  front=f&rest&~seen;
 }
 return false;
}
// Primary invariant: prefer removing many private rays, then small dual degree.
int weight(const State& s,int x){
 int k=0;EACH(t,s.base[x])k+=!!(s.inc[first(t)]&~bit(x));
 return 32*k+len(s.dg[x]);
}
U index_d(const State& s,int x){
 U h=0;
 EACH(t,s.dg[x])h+=combine(1+weight(s,first(t)));
 return h;
}
bool accepted(const State& s){
 const int y=s.b-1,score=weight(s,y);
 M ties=bit(y);
 for(int x=0;x<y;++x){
  int d=len(s.dg[x]);
  if(d==1&&score>33)return false;
  if((score>>5)==1 && d>(score&31))continue;
  int w=weight(s,x);
  if(w>score || (w>=64 && !removable(s,x))) continue;
  if(w<score)return false;
  ties|=bit(x);
 }
 ties^=bit(y);if(!ties)return true;
 U key=index_d(s,y);
 EACH(t,ties){
  U k=index_d(s,first(t)); if(k<key)return false;
  if(k>key)ties^=t&-t;
 }
 if(!ties)return true;
 // Stronger invariant used only when local signatures tie.
 U colors[32],tmp[32];
 for(int j=0;j<s.b;++j)colors[j]=combine(1+weight(s,j));
 for(int round=0;round<5;++round){
  for(int j=0;j<s.b;++j){
   U k=colors[j]*41;
   EACH(i,s.dg[j])k+=colors[first(i)];
   tmp[j]=combine(k);
  }
  EACH(t,ties){
   U v=tmp[first(t)];if(v<tmp[y])return false;
   if(v>tmp[y])ties^=t&-t;
  }
  if(!ties)return true;
  memcpy(colors,tmp,sizeof(U)*s.b);
 }
 Auto aut{s,{},{}};
 EACH(t,ties)if(aut.equivalent(bit(y),t&-t))ties^=t&-t;
 if(!ties)return true;
 auto target=form(s,bit(y));
 EACH(t,ties)if(form(s,t&-t)<target)return false;
 return true;
}
// One set of old rays per parent orbit. Degree-one twins have identical incidence.
// A mark on all their incident bases encodes a set of pairwise distant chosen rays.
struct Seen { U h; M mark; };
void augment(const State& s);
void child(const State& p,M old,int fresh,vector<Seen>& seen,U* sig){
 ++raw;
 M mark=0; U h=0;
 EACH(t,old){int i=first(t);mark|=p.inc[i];h+=sig[i];}
 State s=p;
 M nb=old|((bit(fresh)-1)<<p.n);
 int j=p.b;
 s.n+=fresh;s.base[j]=nb;s.dg[j]=mark;++s.b;
 EACH(t,mark)s.dg[first(t)]|=bit(j);
 EACH(t,nb){
  int v=first(t);
  if(v>=p.n){s.inc[v]=0;s.g[v]=0;}
  s.inc[v]|=bit(j);
  s.g[v]|=nb^bit(v);
 }
 if(!accepted(s))return;
 for(auto &r:seen)if(h==r.h){
  Auto aut{p,{},{}};if(aut.equivalent(mark,r.mark))return;
 }
 seen.push_back(Seen{h,mark});
 augment(s);
}
void augment(const State& s){
 // Enumeration splits are indexed before counting the subtree.
 if(s.b==cut && int(roots++%parts)!=part)return;
 if(s.b>=cut||part==0)++tot[s.n][s.b];
 if(emit && s.n==N && s.b>=minB && (s.b>=cut || part==0)){
   printf("%d %d",s.n,s.b);for(int i=0;i<s.b;++i)printf(" %x",s.base[i]);puts("");
 }
 if(++calls%5000000==0){
  fprintf(stderr,"%.1fs nodes=%llu tested=%llu IR=%llu\n",chrono::duration<double>(chrono::steady_clock::now()-start).count(),(unsigned long long)calls,(unsigned long long)raw,(unsigned long long)iso);fflush(stderr);
 }
 if(s.b>=maxB)return;
 int n=s.n;M duplicate=0,all=bit(n)-1;
 for(int i=0;i<s.b;++i){
  M privateRays=0;
  EACH(k,s.base[i])if(s.inc[first(k)]==bit(i))privateRays|=k&-k;
  duplicate|=privateRays&(privateRays-1);
  if(n==N && len(privateRays)>=2 && s.b>1)return;
 }
 // At the order limit, a removable basis with two private rays cannot
 // be made competitive by joining a single ray of it unless it becomes a cut.
 M choices=all&~duplicate;
 U ds[32],sig[32]; M far[32];
 for(int j=0;j<s.b;++j)ds[j]=combine(weight(s,j)+1);
 EACH(i,choices){
   int x=first(i);U val=0;
   EACH(y,s.inc[x]){
     int a=first(y);U h=ds[a];
     EACH(z,s.dg[a])h+=ds[first(z)]*1234567;
     val+=combine(h);
   }
   sig[x]=combine(val);
   M block=bit(x)|s.g[x];
   EACH(y,s.g[x])block|=s.g[first(y)];
   M t=block;
   EACH(y,t&~s.g[x]&~bit(x))block|=s.g[first(y)];
   far[x]=choices&~block;
 }
 vector<Seen> seen;
 EACH(i,choices){
  int x=first(i);M v=bit(x);
  if(n+2<=N)child(s,v,2,seen,sig);
  M r=far[x]&i;
  EACH(j,r){
   int y=first(j);M w=v|bit(y);
   if(n+1<=N)child(s,w,1,seen,sig);
   EACH(k,j&far[y])child(s,w|(k&-k),0,seen,sig);
  }
 }
}
int main(int argc,char**argv){
 if(argc<2)return 1;
 N=atoi(argv[1]);assert(N>=3&&N<=30);
 if(argc>=5){cut=atoi(argv[2]);part=atoi(argv[3]);parts=atoi(argv[4]);}
 if(argc>=6)maxB=atoi(argv[5]);
 if(argc>=7){emit=1;minB=atoi(argv[6]);}
 State s{};s.n=3;s.b=1;s.base[0]=7;
 for(int v=0;v<3;++v){s.inc[v]=1;s.g[v]=7^bit(v);}
 augment(s);
 for(int i=3;i<=N;++i)for(int j=1;j<32;++j)if(tot[i][j])printf("C %d %d %llu\n",i,j,(unsigned long long)tot[i][j]);
 fprintf(stderr,"%.2fs calls=%llu tested=%llu IR=%llu roots=%llu\n",chrono::duration<double>(chrono::steady_clock::now()-start).count(),(unsigned long long)calls,(unsigned long long)raw,(unsigned long long)iso,(unsigned long long)roots);
}
