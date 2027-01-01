// Edge-completion search. State at each call consists of a graph and
// the remaining eligible pairs. All cut rules are necessary for a
// minimum system. Graphs with no independent transversal are saved.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>
#include <numeric>
#include <zlib.h>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using M=uint32_t;
using U=uint64_t;
static constexpr int MAX=30;
static M bit(int x){return 1u<<x;}
static M low(int i){return bit(i)-1;}
static int id(M x){return __builtin_ctz(x);}
static int len(M x){return __builtin_popcount(x);}
#define EACH(t,m) for(M t=(m);t;t&=t-1)
auto start=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
struct Counters{
 U n=0,nodes=0,step=0,phase=0,weak=0,trivial=0,tri=0,over=0,candidates=0,vs=0;
 void show(int t){
  fprintf(stderr,"T%d rows %llu visits %llu branches %llu parity %llu degree %llu marks %llu score %llu V %llu hard %llu outputs %llu ts %.2f\n",t,(unsigned long long)n,(unsigned long long)nodes,(unsigned long long)step,(unsigned long long)phase,(unsigned long long)weak,(unsigned long long)trivial,(unsigned long long)tri,(unsigned long long)vs,(unsigned long long)over,(unsigned long long)candidates,elapsed());fflush(stderr);
 }
} countlog;
M cap=1000000000;
constexpr M BAD=0xffffffff,FINAL=0xfffffffe,HOLE=0xfffffffd;
gzFile dump=nullptr;
vector<M> trace;
void token(M x){if(dump)trace.push_back(x);}
void finish(bool hard){
 if(!dump)return;
 if(hard){trace.clear();trace.push_back(HOLE);}
 assert(!trace.empty() && trace.size()<500000000);
 auto bytes=trace.size()*sizeof(M);
 if(gzwrite(dump,trace.data(),unsigned(bytes))!=int(bytes))abort();
 trace.clear();
}
U indexcase=0;
struct Mat {
 // A fan is a two-edge path with endpoints i and j. Its centre is
 // determined by the endpoints. Its sign is the sign of [i,centre,j].
 static constexpr int LIM=448,K=7;
 struct Row{
   U w[K];
   inline void flip(int i){w[i>>6]^=U(1)<<(i&63);}
 };
 Row mat[LIM];
 U used[K];
 uint16_t angle[32][32];
 M known[1024];
 int setvar[LIM],seteq[LIM];
 int var=0,nrow=0,neq=0;
 void reset(){
   memset(used,0,sizeof used);memset(known,0,sizeof known);
   var=nrow=neq=0;
 }
 struct Save{int v,r,e;};
 Save record()const{return {var,nrow,neq};}
 void undo(Save trail){
   while(neq>trail.e)known[seteq[--neq]]=0;
   while(nrow>trail.r){
     int k=setvar[--nrow];used[k>>6]^=U(1)<<(k&63);
   }
   var=trail.v;
 }
 inline void orient(int i,int j,int x){angle[i][j]=x;angle[j][i]=x^1;}
 bool impose(int a,int b,int x,int y){
   if(a>b)swap(a,b);
   int k=(a<<5)+b;
   M code=known[k];
   if(!code){seteq[neq++]=k;known[k]=(x<<10)|y;return true;}
   int q=code&1023,p=code>>10;
   Row r{};
   r.flip(x>>1);r.flip(y>>1);r.flip(p>>1);r.flip(q>>1);
   r.w[0]|=(x^y^p^q)&1;
   for(int j=var/64;j>=0;--j){
      while(U u=r.w[j]){
         int i=63-__builtin_clzll(u);
         int pos=i+64*j;
         if(pos==0)return false;
         if(!(used[j]&(U(1)<<i))){
           setvar[nrow++]=pos;used[j]|=U(1)<<i;mat[pos]=r;return true;
         }
         for(int h=0;h<=j;++h)r.w[h]^=mat[pos].w[h];
      }
   }
   return true;
 }
 bool root(int n,const M* g){
   reset();
   for(int i=0;i<n;++i){
     EACH(x,g[i]){
       int j=id(x);
       EACH(y,x&(x-1)){
         int k=id(y);
         if(g[j]&bit(k)){
            if(i<j){
              int v=2*(++var);
              orient(i,k,v);orient(j,i,v);orient(k,j,v);
            }
         }else orient(j,k,2*(++var));
       }
     }
   }
   assert(var<LIM);
   for(int i=0;i<n;++i)EACH(e,g[i]&~low(i)){
     int j=id(e);
     EACH(x,g[i]^bit(j)){
        int a=id(x);int p=angle[a][j];
        EACH(y,(g[j]^bit(i))&~bit(a)){
           int b=id(y);
           if(!impose(a,b,p,angle[i][b]))return false;
        }
     }
   }
   return true;
 }
 bool more(int i,int j,const M* g){
   // The new edge i-j is not yet in g and lies on no triangle.
   EACH(x,g[i])orient(id(x),j,2*(++var));
   EACH(y,g[j])orient(i,id(y),2*(++var));
   assert(var<LIM);
   EACH(x,g[i]){
     int a=id(x),p=angle[a][j];
     EACH(y,g[j])if(!impose(a,id(y),p,angle[i][id(y)]))return false;
   }
   for(int k=0;k<2;++k){
     EACH(y,g[i]){
       int b=id(y),p=angle[b][j];
       EACH(x,g[b]^bit(i)){
         int a=id(x);
         if(!impose(a,j,angle[a][i],p))return false;
       }
     }
     swap(i,j);
   }
   return true;
 }
};
struct State{
 M allowed[MAX];
 int8_t used[MAX];
};
struct Clause{
 int k=1000;
 M marks=0;
 int degree=-1;
 M proof=0;
};
struct Solve {
 int n=0,t=0,limit=0;
 M g[MAX],base[MAX],inc[MAX],tri[MAX];
 int freq[MAX],side[MAX],load0[MAX],weight[MAX];int ntwin=0;
 pair<int,int> twin[MAX];
 M large=0;int isolate=0;

#ifdef FORWARD
 M demand=0,atMost[31]{};
 int side0[30][30]{};
#endif
 Mat a;
 U visited=0;
 bool hard=false;
 void setup(int order,int k,const uint16_t *list){
   n=order;t=k;limit=t-4;visited=0;hard=false;ntwin=0;large=0;
   memset(g,0,sizeof g);memset(inc,0,sizeof inc);
   isolate=0;
#ifdef ORDER
   M once=0,shared=0;
   for(int r=0;r<t;++r){
      M q=list[r];M w=bit(q&31)|bit((q>>5)&31)|bit(q>>10);
      shared|=w&once;once|=w;
   }
   for(int r=0;r<t;++r){
      M q=list[r];M w=bit(q&31)|bit((q>>5)&31)|bit(q>>10);
      if(!(w&shared)){assert(w==(7u<<isolate));isolate+=3;}
   }
#endif
   for(int r=0;r<t;++r){
     int x=list[r]&31,y=(list[r]>>5)&31,z=list[r]>>10;
     assert(x<y&&y<z&&z<n);
     int delta=z<isolate?n-isolate:-isolate;
     M b=bit(x+delta)|bit(y+delta)|bit(z+delta);tri[r]=b;
     EACH(v,b){
       int i=id(v);
       assert(!(g[i]&b));g[i]|=b^bit(i);inc[i]|=bit(r);
     }
   }
   for(int i=0;i<n;++i){
     assert(inc[i]);freq[i]=len(inc[i]);base[i]=g[i];
     if(freq[i]>1)large|=bit(i);
     if(freq[i]==1)EACH(a,g[i]&low(i))if(inc[id(a)]==inc[i]){
        twin[ntwin++]={id(a),i};
     }
   }
   for(int i=0;i<t;++i){
      int total=0;EACH(v,tri[i])total+=freq[id(v)];
      load0[i]=total-2;
   }
   for(int i=0;i<n;++i){
      side[i]=len(g[i]&large);
      weight[i]=len(g[i]);
   }
#ifdef FORWARD
   demand=0;
   for(int k=0;k<=n;++k){
      atMost[k]=0;
      for(int i=0;i<n;++i)if(freq[i]<=k)atMost[k]|=bit(i);
   }
   for(int i=0;i<n;++i){
      if(freq[i]==1||side[i]<=1)demand|=bit(i);
      EACH(j,inc[i])side0[id(j)][i]=side[i]-len((tri[id(j)]^bit(i))&large);
   }
#endif
 }
 bool tight(const State& s)const{
   for(int i=0;i<n;++i)if(freq[i]<3&&s.used[i]>=limit)return false;
   for(int j=0;j<t;++j){
     int open=t+2*load0[j],needed=0;
     EACH(k,tri[j]){
       int i=id(k);
       open-=s.used[i];
       int sides=side[i]-len((tri[j]^bit(i))&large)+len(g[i])-weight[i];
       needed+=max(0,2-sides);
     }
     if(open<4&&open<needed)return false;
   }
   return true;
 }
#ifdef FORWARD
 bool power(State& s,M& need)const{
    int room[MAX],extra[MAX];
    need=0;
    for(int i=0;i<n;++i){
       extra[i]=len(g[i])-weight[i];
       if(!extra[i]&&(demand&bit(i)))need|=bit(i);
       room[i]=limit-1-s.used[i];
#ifdef STRONG12
       assert(n==26&&t==12);
       if(freq[i]==1)--room[i];
#endif
       if(room[i]<0)return false;
       EACH(k,g[i]^base[i]){
          int j=id(k);
          room[i]=min(room[i],limit+freq[i]+freq[j]-s.used[i]-s.used[j]);
       }
    }
    for(int j=0;j<t;++j){
       M req=need&tri[j];
       int spare=t+2*load0[j]-len(req),unmet=0;
       M payback=0;
       EACH(v,tri[j]){
          int i=id(v);
          spare-=s.used[i];
          int delta=2-side0[j][i]-extra[i];
          if(delta>0){
            unmet+=delta-int((need>>i)&1);
            payback|=bit(i);
          }
       }
       if(spare<min(4,unmet))return false;
       EACH(v,tri[j]){
          int i=id(v);
          int cap=spare-min(4,unmet-int(((payback&~req)>>i)&1))+int((req>>i)&1);
          room[i]=min(room[i],cap);
       }
    }
    for(int i=0;i<n;++i){
       assert(0<=room[i]&&room[i]<=n);
       erase(s,i,~atMost[room[i]]);
    }
    return true;
 }
#endif
 void output()const{
   printf("C %d %d %llu",n,t,(unsigned long long)indexcase);
   for(int i=0;i<n;++i)printf(" %x",g[i]);
   puts("");
 }
 // Permanent forbiddances from paths of length <=3, symmetric by construction.
 M close(int i)const{
   M b=g[i]|bit(i),c=b;
   EACH(k,g[i])c|=g[id(k)];
   M d=c;EACH(k,c&~b)d|=g[id(k)];
   return d;
 }
 // Every vertex leaves four untouched bases, as does every extra pair.
 bool root(State& s)const{
   for(int i=0;i<n;++i){
     int score=-freq[i];
     EACH(x,g[i])score+=freq[id(x)];
     if(score>limit)return false;
     s.used[i]=score;s.allowed[i]=low(n)&~close(i);
   }
   for(int i=0;i<n;++i){
     EACH(j,s.allowed[i]&~low(i)){
        int b=id(j);
        if(s.used[i]+s.used[b]>limit){s.allowed[i]^=bit(b);s.allowed[b]^=bit(i);}
     }
   }
   return true;
 }
 static inline void erase(State& s,int i,M v){
   M dead=s.allowed[i]&v;
   EACH(j,dead)s.allowed[id(j)]^=bit(i);
   s.allowed[i]^=dead;
 }
 void attach(State& s,int x,int y){
   // Before insertion, old distances to x and y add to at most two
   // for every pair lost on account of a new length-three path.
   M fx=g[x]|bit(x),fy=g[y]|bit(y);
   M nx=fx,ny=fy;
   EACH(k,g[x]){int a0=id(k);nx|=g[a0];erase(s,a0,fy);}
   EACH(k,g[y]){int a0=id(k);ny|=g[a0];erase(s,a0,fx);}
   erase(s,x,ny);erase(s,y,nx);
   g[x]|=bit(y);g[y]|=bit(x);
   s.used[x]+=freq[y];s.used[y]+=freq[x];
 }
 bool restrict_at(State& s,int i)const{
   int room=limit-s.used[i];
   EACH(k,g[i]^base[i]){
     int j=id(k);
     int slack=limit+freq[i]+freq[j]-s.used[i]-s.used[j];
     if(slack<0)return false;

   }
   if(room<0)return false;
   EACH(k,s.allowed[i]){
     int j=id(k);
     if(s.used[i]+s.used[j]>limit){
       s.allowed[j]^=bit(i);s.allowed[i]^=bit(j);
     }
   }
   return true;
 }
 // Given an independent partial marking, find a short positive clause.
 void mark(const State& s,M pending,M opts,M picked,int cost,Clause& best)const{
   if(!pending){
     best={cost,picked,-1,picked};return;
   }
   M choices=0;int top=4;
   EACH(b,pending){
     M m=tri[id(b)]&opts;int d=len(m);if(!d)return;
     if(d<top){choices=m;top=d;if(d==1)break;}
   }
   EACH(r,choices){
     int v=id(r);
     int c=cost+len(picked&s.allowed[v]);
     if(c>=best.k)continue;
     M next=opts&~g[v];
     if(c+1==best.k)next&=~s.allowed[v];
     mark(s,pending&~inc[v],next,picked|bit(v),c,best);
     if(!best.k)return;
   }
 }
 void branch(int x,int y,const State& w){
   ++countlog.nodes;
   if(++visited>cap){hard=true;return;}
   State s=w;
   if(x>=0){
     auto checkpoint=a.record();
     if(!a.more(x,y,g)){
       ++countlog.phase;token(0);a.undo(checkpoint);return;
     }
     attach(s,x,y);
     if(!restrict_at(s,x)||!restrict_at(s,y)){++countlog.tri;token(BAD);}
     else scan(s);
     g[x]^=bit(y);g[y]^=bit(x);a.undo(checkpoint);
   }else scan(s);
 }
#ifdef ELEVEN
 #include "costs.hpp"
#endif
 void scan(State& s){
#ifdef FORWARD
   M need;
   if(!power(s,need)){token(0xfffffffbu);++countlog.tri;return;}
#elif defined(SHARP)
   if(!tight(s)){token(0xfffffffcu);++countlog.tri;return;}
#endif
#ifdef ELEVEN
   if(!payable(s,need)){token(0xfffffffau);++countlog.tri;return;}
#endif
   Clause c;
   // Lex leader for private twins in one basis. The two sets of
   // external neighbours are disjoint and must have ordered minima.
   if(ntwin){
     bool change;
     do{
        change=false;
        for(int k=0;k<ntwin;++k){
           auto [i,j]=twin[k];
           M prev=(g[i]^base[i])|s.allowed[i];
           if(prev){
             M q=low(id(prev)+1);
             if(s.allowed[j]&q){change=true;erase(s,j,q);}
           }
        }
        for(int i=n-isolate;i<n-3;i+=3){
           M prev=(g[i]^base[i])|s.allowed[i];
           if(!prev)continue;
           M q=low(min(i,id(prev)));
           for(int j=i+3;j<n;j+=3)if(s.allowed[j]&q){change=true;erase(s,j,q);}
        }
     }while(change);
   }
#ifdef FORWARD
   EACH(q,need){
     int i=id(q);
#else
   for(int i=0;i<n;++i)if(freq[i]==1&&g[i]==base[i]){
#endif
     int cost=len(s.allowed[i]);
     if(cost<c.k)c={cost,s.allowed[i],i,(freq[i]==1?0x40000000u:0x80000000u)+M(i)};
   }
   for(int k=0;k<ntwin&&c.k;++k){
     auto [i,j]=twin[k];M has=g[j]^base[j];if(!has)continue;
     M before=low(id(has));
     if((g[i]^base[i])&before)continue;
     M choices=s.allowed[i]&before;
     int cost=len(choices);
     if(cost<c.k)c={cost,choices,i,0x60000000u+M(i*32+j)};
   }
   for(int i=n-isolate;i<n-3&&c.k;i+=3){
     for(int j=i+3;j<n;j+=3){
       M has=(g[j]^base[j])&low(i);
       if(!has)continue;
       M before=low(id(has)+1);
       if((g[i]^base[i])&before)continue;
       M choose=s.allowed[i]&before;
       if(len(choose)<c.k)c={len(choose),choose,i,0x70000000u+M(i*32+j)};
     }
   }
#ifndef NOV
   // If a frame through i and another ray w would leave fewer
   // than four untouched bases, w must meet a basis partner of i.
   if(c.k>1)for(int i=0;i<n&&c.k>1;++i){
     int slack=limit-s.used[i];
     if(slack>=6)continue;
     M others=(slack?large:low(n))&~(g[i]|bit(i));
     EACH(k,others){
       int w=id(k);
       if(freq[w]<=slack || (g[w]&base[i]))continue;
       if(freq[w]==slack+1 && (g[i]&base[w]))continue;
       M choices=s.allowed[w]&base[i];int cost=len(choices);
       if(cost<c.k)c={cost,choices,w,0x50000000u+M(i*32+w)};
       if(!cost)break;
     }
   }
#endif
   if(c.k>1)mark(s,low(t),low(n),0,0,c);
   if(c.k==1000){++countlog.candidates;token(FINAL);output();return;}
   token(c.proof);
   if(!c.k){
     if(c.proof<0x40000000u)++countlog.trivial;
     else if((c.proof>>28)==5)++countlog.vs;
     else ++countlog.weak;
     return;
   }
   ++countlog.step;
   if(c.degree>=0){
     int i=c.degree;
     EACH(e,c.marks){
       int j=id(e);branch(i,j,s);if(hard)return;
       s.allowed[i]^=bit(j);s.allowed[j]^=bit(i);
     }
   }else{
     EACH(e,c.marks){
       int i=id(e);
       EACH(b,s.allowed[i]&c.marks&~low(i)){
        int j=id(b);branch(i,j,s);if(hard)return;
        s.allowed[i]^=bit(j);s.allowed[j]^=bit(i);
       }
     }
   }
 }
 void run(int nn,int tt,const uint16_t* record){
   ++countlog.n;
   setup(nn,tt,record);State s{};
#ifdef ELEVEN
   read_costs();
#endif
   if(!root(s)){++countlog.tri;token(BAD);return;}
   if(!a.root(n,g)){++countlog.phase;token(0);return;}
   branch(-1,-1,s);
   if(hard){
      ++countlog.over;
      printf("H %d %d %llu",n,t,(unsigned long long)indexcase);for(int j=0;j<t;++j)printf(" %x",tri[j]);puts("");
   }
 }
};
#ifdef ELEVEN
#if !defined(FORWARD) || !defined(ORDER)
#error Compile the eleven-basis calculation with -DFORWARD -DORDER.
#endif
int main(int argc,char**argv){
   assert(argc==2);
   unsigned short triples[11];
   for(int i=0;i<11;++i){
      int t;assert(scanf("%d",&t)==1&&0<t&&t<32768);
      triples[i]=t;
   }
   dump=gzopen(argv[1],"wb2");assert(dump);gzbuffer(dump,262144);
   indexcase=1;
   static Solve solver;
   solver.run(26,11,triples);
   assert(!solver.hard&&countlog.candidates==0);
   finish(false);assert(gzclose(dump)==Z_OK);
   countlog.show(11);
   return 0;
}
#else
struct Packed{
 uint16_t t[30];
};
struct Records {
 string dir;
 vector<Packed> L[31][31];
 void load(int n,int lo,int hi){
  for(int k=3;k<=n;++k)for(int j=1;j<=k;++j){
    if(k==n?(j<lo||j>hi):(k+3>n||j>=hi))continue;
    string path=dir+"/b"+to_string(k)+"_"+to_string(j)+".bin";
    FILE*f=fopen(path.c_str(),"rb");if(!f)continue;
    assert(fseek(f,0,SEEK_END)==0);long size=ftell(f);
    assert(size>0&&size%(2*j)==0&&fseek(f,0,SEEK_SET)==0);
    vector<unsigned char> buffer(2*j*2048);auto& v=L[k][j];
    v.reserve(size/(2*j));
    while(size){
      int bytes=int(min<long>(size,buffer.size()));assert(fread(buffer.data(),1,bytes,f)==size_t(bytes));
      for(int i=0;i<bytes;i+=2*j){
       Packed a{};
       for(int r=0;r<j;++r)a.t[r]=buffer[i+2*r]+256*buffer[i+2*r+1];
       v.push_back(a);
      }
      size-=bytes;
    }
    fclose(f);
  }
 }
};
int n,sh=0,divisor=1,tLo=11,tHi=30;
Solve solver;
Records store;
uint16_t tmp[30];
void join(int off,int b,int lastN,int lastB,int lastI){
 if(off==n){
   if(b>=tLo&&b<=tHi&&indexcase++%divisor==U(sh)){
      solver.run(n,b,tmp);
      finish(solver.hard);
      if(getenv("EVERY")||countlog.n%(tLo<12?10:tLo==12?500:tLo==13?5000:100000)==0)countlog.show(b);
   }
   return;
 }
 if(b>=tHi)return;
 for(int k=lastN;k<=n-off;++k){
  if(n-off-k>0&&n-off-k<3)continue;
  for(int t=(k==lastN?lastB:1);t<=min(k,tHi-b);++t){
   const auto& v=store.L[k][t];
   if((n==off+k)!=(b+t==tHi))continue;
   if(n>off+k&&off+2*k>n)continue;
   int st=(lastN==k&&lastB==t?lastI:0);
   for(int i=st;i<int(v.size());++i){
    for(int j=0;j<t;++j)tmp[b+j]=v[i].t[j]+1057*off;
    join(off+k,b+t,k,t,i);
   }
  }
 }
}
int main(int argc,char**argv){
 assert(argc>=4);
 n=atoi(argv[1]);store.dir=argv[2];cap=atoi(argv[3]);
 if(argc>=6){sh=atoi(argv[4]);divisor=atoi(argv[5]);}
 if(argc>=8){tLo=atoi(argv[6]);tHi=atoi(argv[7]);}
 assert(n<=30&&0<=sh&&sh<divisor);
 if(argc>8){dump=gzopen(argv[8],"wb2");assert(dump);gzbuffer(dump,1024*256);}
 store.load(n,tLo,tHi);
 fprintf(stderr,"loaded ts %.2f\n",elapsed());
 for(int b=tLo;b<=tHi;++b){
   int lo=tLo,hi=tHi;tLo=b;tHi=b;
   countlog=Counters{};
   join(0,0,3,1,0);
   countlog.show(b);fflush(stdout);
   tLo=lo;tHi=hi;
 }
 if(dump)assert(gzclose(dump)==Z_OK);
 fprintf(stderr,"total index %llu\n",(unsigned long long)indexcase);
 return 0;
}
#endif
