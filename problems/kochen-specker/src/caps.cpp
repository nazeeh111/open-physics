// Rational enclosures of the one-basis omission probability and the
// ordered disagreement probability for two bases sharing an axis.
#include <cstdint>
#include <algorithm>
#include <cstdio>
#include <cassert>
#include <array>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using Int=int64_t;
constexpr Int S=(1LL<<29);
constexpr Int Plo=1686629712, Phi=1686629714; // endpoints for pi in units of 1/S
constexpr Int N=1<<17, K=1024;
struct Range{Int l,h;};
Int up(Int n,Int d){assert(n>=0&&d>0);return (n+d-1)/d;}
Int root(Int p,Int q){
 // Floor of S*sqrt(p/q). Do not round the radicand before bracketing.
 using W=__int128_t;
 assert(p>=0&&p<=q&&q<=S&&q>0);
 W num=W(p)*S*S;
 Int lo=0,hi=S+1;
 while(hi-lo>1){Int k=(lo+hi)/2;if(W(k)*k*q<=num)lo=k;else hi=k;}
 assert(W(lo)*lo*q<=num&&W(hi)*hi*q>num);
 return lo;
}
Range atan_range(Int l,Int h){
 assert(l>=0&&l<=h&&h<S/2);
 Int a=l,b=h,m=l,n=h;
 for(Int j=1;j<=14;++j){
  a=(a*l/S)*l/S;b=up(up(b*h,S)*h,S);
  if(j%2){m-=up(b,2*j+1);n-=a/(2*j+1);}
  else{m+=a/(2*j+1);n+=up(b,2*j+1);}
 }
 // The first omitted term is negative, with magnitude < 2^-31/31.
 return {m-1,n};
}
Range asin_root(Int p,Int q){
 // asin(sqrt(p/q)) = 2 atan(sqrt(p/q)/(1+sqrt(1-p/q))).
 assert(0<=p&&2*p<=q&&q<=S);
 Int a=root(p,q),b=root(q-p,q);
 auto t=atan_range(a*S/(S+b+1),up((a+1)*S,S+b));
 return {2*t.l,2*t.h};
}
int main(){
 // Machin formula. Its exact rational check to finer accuracy is in tools/pi_check.py.
 static_assert(S%N==0);
 Int omit=0;array<Int,K> ordered{};
 for(Int i=0;i<N;++i){
  Int l=i*S/N,h=(i+1)*S/N,lo=l*l/S,hi=up(h*h,S);
  if(1000*hi>=128*S && 1000*lo<=483*S){
   Int p=max(128*S/1000,517*S/1000-hi),q=S-lo;
   if(2*p<q){
    Int d=asin_root(p,q).l;
    omit+=S-4*d*S/Phi;
   }
  }
  if(1000*hi<436*S||2*lo>=S)continue;
  auto lower=asin_root(max<Int>(0,S-2*hi),S-hi);
  auto upper=asin_root(S-2*lo,S-lo);
  Int r=lower.l,R=upper.h;
  Int end=1000*hi>=483*S?up(Phi,4):asin_root(up(128*S,1000),S-hi).h;
  if(end<=r)continue;
  for(Int j=0;j<K;j++){
   Int a=j*Plo/(4*K),b=up((j+1)*Phi,4*K);
   auto overlap=[&](Int x,Int y){return max<Int>(0,min(end,y+R)-max(r,x-R));};
   Int length=overlap(a,b)+overlap(Plo/2-b,up(Phi,2)-a);
   ordered[j]+=up(2*length*S,Plo);
  }
 }
 Int mismatch=*max_element(ordered.begin(),ordered.end());
 printf("Omission <= %lld / %lld. Ordered disagreement <= %lld / %lld.\n",
     (long long)omit,(long long)(N*S),(long long)mismatch,(long long)(N*S));
 assert(omit*100000<=7764*N*S);
 assert(mismatch*10000<=55*N*S);
 puts("Z <= 0.07764 and sigma <= 0.0055.");
}
