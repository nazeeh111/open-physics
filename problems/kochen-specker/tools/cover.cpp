// Read a stream of case splits, check their meaning against the given
// bases, and recompute every terminal exclusion. No solver code is used.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <zlib.h>
#include "bind.hpp"
using namespace std;
#ifdef NDEBUG
#error The proof checker requires assertions.
#endif
using M=uint32_t;
using U=uint64_t;
constexpr int MAX=26;
static int pick(M set){assert(set);return __builtin_ctz(set);}
static M b(int i){return 1u<<i;}
static M leftof(int i){return (1u<<i)-1;}
static int wt(M d){return __builtin_popcount(d);}
#define LOOP(t,m) for(M t=(m);t;t&=t-1)
auto start=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
int ord,layer;
U indexno=0;
int part=0,npart=1;
gzFile stream;
U steps=0,parities=0,bad=0,graphs=0,missing=0,checks=0;
struct ProofFile{
 static constexpr int L=1<<16;
 unsigned char bytes[L];
 int used=0,hi=0;
 M read(){
  if(used==hi){
   hi=gzread(stream,bytes,L);
   assert(hi>0&&hi%4==0);
   used=0;
  }
  const auto p=bytes+used;used+=4;++steps;
  return M(p[0])|(M(p[1])<<8)|(M(p[2])<<16)|(M(p[3])<<24);
 }
 void end(){
   assert(used==hi&&gzgetc(stream)==-1&&gzeof(stream));
   assert(gzclose(stream)==Z_OK);
 }
} proof;
// Bit for det(i,centre,j) with i<j. In a C4-free graph the endpoints
// determine the centre uniquely. We explicitly identify the cyclic
// signs at triangles. Dot signs of equal endpoint paths must agree.
struct Parity {
 struct Eq{
    U v[6]{};
    void flip(int c){v[c>>6]^=1ULL<<(c&63);}
 };
 Eq mat[327];
 M firstpath[MAX*MAX]{};
 bool filled[327]{};
 int inserted[925],top=0;
 void pop(int pos){
    while(top!=pos){
      int j=inserted[--top];
      if(j<0)firstpath[~j]=0;
      else filled[j]=false;
    }
 }
 int symbol(int i,int j)const{
   assert(i!=j);if(i>j)swap(i,j);
   return 1+j*(j-1)/2+i;
 }
 bool prove(Eq& r){
   // Use the smallest remaining column as pivot.
   for(int i=0;i<6;++i){
     while(U q=r.v[i]&(i?~U(0):~U(1))){
       int j=64*i+__builtin_ctzll(q);
       if(!filled[j]){inserted[top++]=j;mat[j]=r;filled[j]=true;return true;}
       // The constant in word zero participates even at a later pivot.
       for(int k=0;k<6;++k)r.v[k]^=mat[j].v[k];
     }
   }
   return !(r.v[0]&1);
 }
 bool path(int i,int j,int k,int l){
   if(i==l)return true;
   int x=symbol(i,k),y=symbol(j,l);
   int neg=(i>k)^(j>l);
   int p=min(i,l)*MAX+max(i,l);
   M old=firstpath[p];
   if(old==0){
      firstpath[p]=(x<<11)|(y<<1)|neg;
      inserted[top++]=~p;return true;
   }
   Eq row;
   row.flip(x);row.flip(y);row.flip(old>>11);row.flip((old>>1)&1023);
   row.v[0]|=(old^neg)&1;
   return prove(row);
 }
 bool init(const M* g,const M* triples){
   for(int i=0;i<layer;++i){
     M v=triples[i];
     int x=pick(v);v^=b(x);
     int y=pick(v),z=pick(v^b(y));
     // [x,z,y] = [y,x,z] = -[x,y,z]
     Eq r,s;
     r.flip(symbol(x,y));r.flip(symbol(y,z));
     s.flip(symbol(x,y));s.flip(symbol(x,z));s.flip(0);
     if(!prove(r)||!prove(s))return false;
   }
   for(int i=ord-1;i>=0;--i)LOOP(a,g[i]){
      int j=pick(a);
      LOOP(km,g[j]^b(i)){
        int k=pick(km);
        LOOP(lm,(g[k]^b(j))&leftof(i))
           if(!path(i,j,k,pick(lm)))return false;
      }
   }
   return true;
 }
 bool extend(const M* g,int x,int y){
   // x-y has already been inserted. Fix the edge direction, and
   // enumerate its three possible positions in a walk, also in reverse.
   LOOP(i,g[x]^b(y)){
     int u=pick(i);
     LOOP(k,g[u]^b(x))if(!path(y,x,u,pick(k)))return false;
     LOOP(k,g[y]^b(x))if(!path(u,x,y,pick(k)))return false;
   }
   LOOP(i,g[y]^b(x)){
     int u=pick(i);
     LOOP(k,g[u]^b(y))if(!path(x,y,u,pick(k)))return false;
   }
   return true;
 }
};
struct Fixed {
 M excluded[MAX]{};
};
struct Verify {
 M inc[MAX],g[MAX],original[MAX],B[MAX];
 int twincount=0,tail=0;
 pair<int,int> twin[MAX];
 Parity signs;
 void emit()const{
   printf("C %d %d %llu",ord,layer,(unsigned long long)indexno);
   for(int i=0;i<ord;++i)printf(" %x",g[i]);puts("");
 }
 void tree(Fixed denied,M hint,int x=-1,int y=-1){
   assert(hint!=0xfffffffd);
   if(hint==0){
     bool ok=x<0?signs.init(g,B):signs.extend(g,x,y);
     assert(!ok);++parities;return;
   }
   if(hint==0xfffffffe){emit();++graphs;return;}
   // Count the actual union of the touched sets, not a degree formula.
   M touched[MAX];int nbase[MAX];
   for(int i=0;i<ord;++i){
    M a=0;LOOP(q,g[i])a|=inc[pick(q)];
    touched[i]=a;nbase[i]=wt(a);
   }
   if(hint==0xffffffff){
     bool impossible=false;
     for(int i=0;i<ord;++i){
       impossible|=nbase[i]>layer-4;
       LOOP(k,g[i]&~original[i]&leftof(i))
          impossible|=wt(touched[i]|touched[pick(k)])>layer-4;
     }
     assert(impossible);++bad;return;
   }
   if(hint==0xfffffffcu){
      bool impossible=false;
      for(int i=0;i<ord;++i)if(wt(inc[i])<=2&&nbase[i]>layer-5)impossible=true;
      for(int k=0;k<layer;++k){
        M contacts=0;
        int need=0;
        LOOP(r,B[k]){
           int i=pick(r);contacts|=touched[i];
           int distinct=0;
           LOOP(w,g[i]&~B[k]){
             M bases=inc[pick(w)];bool outside=false;
             LOOP(q,bases)outside|=!(B[pick(q)]&B[k]);
             distinct+=outside;
           }
           need+=max(0,2-distinct);
        }
        if(layer-wt(contacts)<min(4,need))impossible=true;
      }
      assert(impossible);++bad;return;
   }
   // This branch did not claim a parity contradiction. A failed system
   // cannot make a negative answer false, but mismatched proofs are errors.
   assert(x<0?signs.init(g,B):signs.extend(g,x,y));
   M choices[MAX];
   for(int i=0;i<ord;++i){
     M dist2=b(i)|g[i];
     LOOP(q,g[i])dist2|=g[pick(q)];
     M near=dist2;LOOP(q,dist2&~g[i]&~b(i))near|=g[pick(q)];
     choices[i]=leftof(ord)&~(near|denied.excluded[i]);
     LOOP(q,choices[i]&leftof(i)){
        int k=pick(q);
        if(nbase[i]+nbase[k]>layer-4){choices[i]&=~b(k);choices[k]&=~b(i);}
     }
   }
   // If j's least outside neighbour must follow i's, it cannot be
   // at or before the earliest still possible outside neighbour of i.
   bool change;
   do{
     change=false;
     for(int j=twincount-1;j>=0;--j){
       auto [r,s]=twin[j];
       M a=choices[r]|(g[r]&~original[r]);
       if(!a)continue;
       M gone=choices[s]&leftof(pick(a)+1);
       if(gone){
         change=true;
         choices[s]^=gone;LOOP(k,gone)choices[pick(k)]&=~b(s);
       }
     }
     for(int j=ord-3;j>tail;j-=3)for(int i=tail;i<j;i+=3){
        M earlier=choices[i]|(g[i]&~original[i]);
        if(earlier){
          M gone=choices[j]&leftof(i)&leftof(pick(earlier));
          if(gone){change=true;choices[j]^=gone;LOOP(k,gone)choices[pick(k)]&=~b(j);}
        }
     }
   }while(change);
   auto recurse=[&](int u,int v){
     assert(choices[u]&b(v));
     int old=signs.top;
     g[u]|=b(v);g[v]|=b(u);
     tree(denied,proof.read(),u,v);
     signs.pop(old);
     g[u]&=~b(v);g[v]&=~b(u);
     denied.excluded[u]|=b(v);denied.excluded[v]|=b(u);
   };
   if(hint<0x40000000){
     // Every extension must break this particular colouring.
     assert(!(hint&~leftof(ord)));
     for(int j=0;j<layer;++j)assert(wt(B[j]&hint)==1);
     LOOP(q,hint){
       int i=pick(q);assert(!(g[i]&hint));
       LOOP(z,choices[i]&(q&(q-1)))recurse(i,pick(z));
     }
     return;
   }
   assert(!(hint&0x0ffffc00u));
   int kind=hint>>28,i=(hint&1023)>>5,j=hint&31;
   assert(j<ord&&i<ord);
   M list=choices[j];
   if(kind==4){
     assert(!i&&wt(g[j])<3);
   }else if(kind==5){
     assert(i!=j&&!(g[i]&b(j))&&!(g[j]&original[i]));
     assert(wt(touched[i]|inc[j])>layer-4);
     list&=original[i];
   }else{
     if(kind==6)assert(i<j&&inc[i]==inc[j]&&wt(inc[i])==1);
     else assert(kind==7&&tail<=i&&i<j&&(i-tail)%3==0&&(j-tail)%3==0);
     M c=g[j]&~original[j];assert(c);
     if(kind==7)assert(pick(c)<i);
     M earlier=leftof(pick(c)+(kind==7));
     assert(!(g[i]&~original[i]&earlier));
     list=choices[i]&earlier;j=i;
   }
   LOOP(q,list)recurse(j,pick(q));
 }
 void run(const M* Q){
   ++indexno;
   if((indexno-1)%npart!=U(part))return;
   ++checks;
   M hint=proof.read();
   if(hint==0xfffffffd){
     printf("H %d %d %llu",ord,layer,(unsigned long long)indexno);
     for(int r=0;r<layer;++r)printf(" %x",Q[r]);puts("");++missing;
     return;
   }
   memset(g,0,sizeof(g));memset(inc,0,sizeof(inc));
   tail=ord;
   if(getenv("ORDER")){
      for(int j=0;j<layer;++j){
         bool solus=true;
         for(int k=0;k<layer;++k)if(k!=j&&Q[k]&Q[j])solus=false;
         if(solus){
           assert(Q[j]==(7u<<(ord-tail)));tail-=3;
         }
      }
   }
   for(int i=0;i<layer;++i){
      M s=Q[i];
      if(tail!=ord)s=B[i]=(s>>(ord-tail))|((s&leftof(ord-tail))<<tail);
      else B[i]=s;
      assert(wt(s)==3 && !(s&~leftof(ord)));
      LOOP(a,s){
        int v=pick(a);inc[v]|=b(i);
        assert(!(s&g[v]));g[v]|=s&~b(v);
      }
   }
   twincount=0;
   for(int i=0;i<ord;++i){
     assert(inc[i]);original[i]=g[i];
     for(int v=0;v<i;++v)if(inc[i]==inc[v])twin[twincount++]={v,i};
   }
   assert(!signs.top);
   tree(Fixed{},hint);
   signs.pop(0);
   if(checks%100000==0)fprintf(stderr,"at %llu steps %llu seconds %.2f\n",(unsigned long long)checks,(unsigned long long)steps,elapsed());
 }
} verifier;
struct Bin{
 int n,t;vector<uint16_t> rows;
 size_t count()const{return rows.size()/t;}
};
vector<Bin> files;
void load(string dir,string manifest,int lo,int hi){
 Inventory input;input.load(manifest,ord);
 for(int k=3;k<=ord;++k)for(int j=1;j<=k;++j){
   if(k==ord?(j<lo||j>hi):(k+3>ord||j>=hi))continue;
   auto v=input.read<uint16_t>(dir,k,j);
   if(!v.empty())files.push_back({k,j,std::move(v)});
 }
}
M bases[MAX];
void listall(int r,size_t offset,int rays,int blocks){
 if(!rays||!blocks){if(!rays&&!blocks)verifier.run(bases);return;}
 for(int f=r;f<int(files.size());++f){
   const auto& z=files[f];int n=z.n,t=z.t;
   if(n>rays)break;
   if(t>blocks||((t==blocks)!=(n==rays))||(n<rays&&n*2>rays))continue;
   for(size_t i=f==r?offset:0;i<z.count();++i){
     for(int j=0;j<t;++j){
       M code=z.rows[i*t+j];
       bases[layer-blocks+j]=(b(code&31)|b((code>>5)&31)|b(code>>10))<<(ord-rays);
     }
     listall(f,i,rays-n,blocks-t);
   }
 }
}
int main(int argc,char**argv){
 assert(argc==9);
 ord=atoi(argv[1]);int lo=atoi(argv[3]),hi=atoi(argv[4]);
 assert(ord>=3&&ord<=MAX&&lo>0&&lo<=hi&&hi<=ord);
 part=atoi(argv[5]);npart=atoi(argv[6]);assert(npart>=1&&part>=0&&part<npart);
 const unsigned test=1;assert(*reinterpret_cast<const unsigned char*>(&test)==1);
 stream=gzopen(argv[7],"rb");assert(stream);gzbuffer(stream,1<<18);
 load(argv[2],argv[8],lo,hi);
 for(layer=lo;layer<=hi;++layer){
   U prev=indexno;listall(0,0,ord,layer);
   fprintf(stderr,"T%d universe %llu checked %llu steps %llu parity %llu frame %llu outputs %llu missing %llu seconds %.2f\n",layer,(unsigned long long)(indexno-prev),(unsigned long long)checks,(unsigned long long)steps,(unsigned long long)parities,(unsigned long long)bad,(unsigned long long)graphs,(unsigned long long)missing,elapsed());assert(!ferror(stdout)&&!fflush(stdout));
 }
 proof.end();
 assert(!ferror(stdout)&&!fflush(stdout));
 if(!missing){
   fprintf(stderr,"END %llu roots, %llu steps, %llu obligations\n",(unsigned long long)checks,(unsigned long long)steps,(unsigned long long)graphs);
   assert(!ferror(stderr)&&!fflush(stderr));
 }
 return missing?2:0;
}
