// Verify coverage of an enumeration of connected basis structures.
// No augmentation ordering, canonical deletion or enumeration code is shared.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <chrono>
#include "bind.hpp"
using namespace std;
#ifdef NDEBUG
#error This verification requires assertions.
#endif
using M=uint32_t;
using U=uint64_t;
using I=__uint128_t;
static constexpr int NMAX=26;
static int sizeOf(M x){return __builtin_popcount(x);}
static M bit(int i){return M(1)<<i;}
static M rangeOf(int end){return bit(end)-1;}
static int least(M x){assert(x);return __builtin_ctz(x);}
#define LOOP(k,s) for(M k=(s);k;k&=k-1)
static U mix(U x){x^=x>>27;x*=0x3C79AC492BA7B653ULL;x^=x>>33;x*=0x1C69B3F74AC4AE35ULL;return x^(x>>27);}
I factorial[27];
I extend[27][28][3],eraseMass[27][28][3];
struct Group {
 int n,b;
 M v[26]{},g[26]{},e[26]{},J[26]{};
 U h[26]{};
 I freePerm=1;
 Group(int order,int triples,const unsigned char *p):n(order),b(triples){
  M used=0;
  for(int j=0;j<b;++j){
    int code=p[j*2]+256*p[2*j+1];
    int a=code%32,c=code/32%32,d=code/1024;
    assert(a<c&&c<d&&d<n);
    v[j]=bit(a)|bit(c)|bit(d);used|=v[j];
    LOOP(t,v[j]){
      int i=least(t);
      assert(!(g[i]&v[j]));
      g[i]|=v[j]^bit(i);e[i]|=bit(j);
    }
  }
  assert(used==rangeOf(n));
  for(int j=0;j<b;++j){
    int count=0;
    LOOP(t,v[j]){
      int i=least(t);
      J[j]|=e[i]^bit(j);
      count+=e[i]==bit(j);
    }
    freePerm*=factorial[count];
  }
  assert(connected(rangeOf(b)));
  for(int i=0;i<n;++i)for(int j=0;j<i;++j)assert(sizeOf(g[i]&g[j])<=1);
 }
 bool connected(M u)const{
  if(!u)return true;
  M seen=u&-u;
  for(;;){
    M d=seen;
    LOOP(k,seen)d|=J[least(k)]&u;
    if(d==seen)return d==u;
    seen=d;
  }
 }
 U hash(){
   for(int i=0;i<b;++i)h[i]=mix(9+sizeOf(J[i]));
   U tmp[26];
   for(int j=0;j<4;++j){
     for(int i=0;i<b;++i){
       U a=h[i]*101;
       LOOP(k,J[i])a+=h[least(k)];
       tmp[i]=mix(a);
     }
     memcpy(h,tmp,b*sizeof(U));
   }
   U s=0;for(int i=0;i<b;++i)s+=h[i];return s;
 }
 // Exact graph isomorphism subject to individualised vertices.
 bool iso(const Group& other,M *dom,M src,M dst,int *image)const{
  if(!src)return true;
  M options=0;int best=100,pt=-1;
  LOOP(m,src){
    int i=least(m);M w=dom[i]&dst;
    LOOP(t,J[i]&~src)w&=other.J[image[least(t)]];
    if(!w)return false;
    int c=sizeOf(w);if(c<best){pt=i;best=c;options=w;}
  }
  LOOP(k,options){
    image[pt]=least(k);
    if(iso(other,dom,src^bit(pt),dst^(k&-k),image))return true;
  }
  return false;
 }
 bool same(const Group& q)const{
   M dom[26]{};int im[26];
   for(int i=0;i<b;++i){
     for(int j=0;j<b;++j)if(h[i]==q.h[j]&&sizeOf(J[i])==sizeOf(q.J[j]))dom[i]|=bit(j);
     if(!dom[i])return false;
   }
   for(int i=0;i<b;++i)for(int j=0;j<i;++j)if(bool(J[i]&bit(j))!=bool(J[j]&bit(i)))abort();
   int a=0,d=0;for(int i=0;i<b;++i){a+=sizeOf(J[i]);d+=sizeOf(q.J[i]);}
   return a==d&&iso(q,dom,rangeOf(b),rangeOf(b),im);
 }
 I automorphisms()const{
  M dom[26]{};M free=0;int im[26];
  for(int i=0;i<b;++i){
    im[i]=i;
    for(int j=0;j<b;++j)if(h[i]==h[j])dom[i]|=bit(j);
    if(sizeOf(dom[i])>1)free|=bit(i);
  }
  I ans=freePerm;
  while(free){
    int i=least(free);M set=free&dom[i];int orbit=1;
    free^=bit(i);
    LOOP(k,set^bit(i)){
      int j=least(k);
      if((J[i]^J[j])&~(free|bit(i)))continue;
      im[i]=j;
      if(!((J[i]^J[j])&~(bit(i)|bit(j)))||iso(*this,dom,free,(free|bit(i))^bit(j),im))++orbit;
    }
    im[i]=i;ans*=orbit;
  }
  return ans;
 }
 void charge(int N){
   I aut=automorphisms();assert(aut&&factorial[n]%aut==0);
   if(b>1)for(int j=0;j<b;++j){
     M block=rangeOf(b)^bit(j);
     if(!connected(block))continue;
     int k=0;
     LOOP(t,v[j])if(e[least(t)]==bit(j))++k;
     assert(k<=2);eraseMass[n][b][k]+=factorial[n]/aut;
   }
   M next[26];
   int pairs=0,triples=0;
   for(int i=0;i<n;++i){
     M reached=bit(i);
     for(int step=0;step<3;++step){
       M w=reached;LOOP(t,reached)w|=g[least(t)];reached=w;
     }
     next[i]=rangeOf(i)&~reached;pairs+=sizeOf(next[i]);
     LOOP(j,next[i])triples+=sizeOf(next[i]&next[least(j)]);
   }
   int ways[3]={triples,pairs,n};
   for(int k=0;k<=2&&n+k<=N;++k){
     I denom=aut*factorial[k];
     assert(factorial[n+k]%denom==0);
     extend[n+k][b+1][k]+=ways[k]*(factorial[n+k]/denom);
   }
 }
};
string decimal(I n){if(n<10)return string(1,char('0'+n));return decimal(n/10)+char('0'+n%10);}
int main(int argc,char**argv){
 assert(argc==4);
 int N=atoi(argv[1]);assert(3<=N&&N<=NMAX);
 Inventory input;input.load(argv[3],N);
 string dir=argv[2];factorial[0]=1;for(int i=1;i<=N;++i)factorial[i]=i*factorial[i-1];
 auto start=chrono::steady_clock::now();
 U totals=0,checks=0,repeats=0;
 for(int n=3;n<=N;++n)for(int b=1;b<=n+1;++b){
   auto buf=input.read<unsigned char>(dir,n,b);
   size_t rows=buf.size()/(2*b);
   if(rows){
    assert(b<=n&&rows<=62000000);
    vector<pair<U,size_t>> sorted;sorted.reserve(rows);
    for(size_t r=0;r<rows;++r){
      Group g(n,b,&buf[Inventory::offset(b,r)]);U code=g.hash();
      sorted.emplace_back(code,r);g.charge(N);
    }
    sort(sorted.begin(),sorted.end());
    for(size_t i=1;i<rows;++i)if(sorted[i-1].first==sorted[i].first){
      Group g(n,b,&buf[Inventory::offset(b,sorted[i].second)]);g.hash();
      for(size_t j=i;j>0&&sorted[j-1].first==sorted[i].first;--j){
        Group q(n,b,&buf[Inventory::offset(b,sorted[j-1].second)]);q.hash();
        assert(!g.same(q));++repeats;
      }
    }
    totals+=rows;
   }
   if(b==1)assert(rows==size_t(n==3));
   if(rows)printf("%d %d %zu",n,b,rows);
   for(int k=0;k<=2;++k){
     I v=extend[n][b][k];
     if(rows)printf(" %s",decimal(v).c_str());
     if(v!=eraseMass[n][b][k]){
       fprintf(stderr,"Mismatch n=%d b=%d private=%d incoming=%s deletion=%s\n",n,b,k,decimal(v).c_str(),decimal(eraseMass[n][b][k]).c_str());return 3;
     }
     ++checks;
   }
   if(rows){puts("");assert(!ferror(stdout)&&!fflush(stdout));}
 }
 printf("passed %llu mass equalities, %llu connected structures, %llu collision comparisons, %.2fs\n",(unsigned long long)checks,(unsigned long long)totals,(unsigned long long)repeats,chrono::duration<double>(chrono::steady_clock::now()-start).count());
 assert(!ferror(stdout)&&!fflush(stdout));
}
