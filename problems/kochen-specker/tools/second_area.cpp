// Independent bound for joint contacts. Polar coordinates around the
// FIRST designated direction, not around the normal or the angle bisector.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <vector>
#include <cassert>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using L=int64_t;
using D=__int128_t;
const L U=1<<25;
L ceilQ(L n,L d){assert(d>0);return n>=0?(n+d-1)/d:-((-n)/d);}
L floorQ(L n,L d){return -ceilQ(-n,d);}
L timesL(L v,L w){return floorQ(v*w,U);}
L timesH(L v,L w){return ceilQ(v*w,U);}
L sqrtL(L n){
 if(n<=0)return 0;
 L a=n*U,r=L(sqrt(double(a)));
 assert(r>=0&&r<8*U);
 while(r*r>a)--r;
 while((r+1)*(r+1)<=a)++r;
 assert(r*r<=a && (r+1)*(r+1)>a);
 return r;
}
L sqrtH(L n){return n<=0?0:sqrtL(n)+1;}
L isqrtL(L n){return U*U/sqrtH(n);}
L isqrtH(L n){return ceilQ(U*U,sqrtL(n));}
const L BLO=128*U/1000,BHI=BLO+1,ALO=483*U/1000,AHI=ALO+1,RLO=436*U/1000;
const L ra=sqrtL(ALO),rb=sqrtH(BHI),ri=sqrtL(RLO);
struct Segment{
 L y,Y,z,Z,win,offer,omitL,omitH,upper,lower;
 Segment(int i,int n){
  const L p=i*(U/n),q=(i+1)*(U/n);
  L lp=U+timesL(p,p),hq=U+timesH(q,q);
  y=isqrtL(hq);Y=isqrtH(lp);z=timesL(p,isqrtL(U+timesH(p,p)));Z=timesH(q,isqrtH(U+timesL(q,q)));
  win=sqrtH(U-timesL(RLO,lp));
  offer=sqrtH(U-timesL(ALO,lp));
  omitL=sqrtH(U-timesL(ALO,lp));
  omitH=sqrtL(U-timesH(BHI,hq));
  upper=ceilQ(U*U,lp);lower=U*U/hq;
 }
};
struct Slope{
 L c,C,s,S,h;
 Slope(int i,int n){
  L p=i*(U/n),q=(i+1)*(U/n);
  c=isqrtL(U+timesH(q,q));C=isqrtH(U+timesL(p,p));
  s=timesL(p,isqrtL(U+timesH(p,p)));S=timesH(q,isqrtH(U+timesL(q,q)));
  L w=timesL(s,isqrtL(U+timesH(p,p)));
  h=U-2*timesL(w,w);
 }
};
struct Cut{int32_t low,high,a,b,c,d;};
L x_min(L k,L target){ // sqrt(positive part of 1 - target/k^2), down
 L sq=timesL(k,k);return sq<=target?0:sqrtL(U-ceilQ(target*U,sq));
}
// Upper bound for x with k*x+h*sqrt(1-x*x)<=sqrt(b), x<=top.
// For negative h the expression is increasing. For nonnegative h
// it is concave, so two strict lower bounds exclude the interval between.
L small(L k,L h,L top){
 auto large=[&](L x){
  L sq=(h>=0?sqrtL(U-timesH(x,x)):sqrtH(U-timesL(x,x)));
  return k*x+h*sq>rb*U;
 };
 if(!large(top))return top;
 L l=0,u=top;
 for(int j=0;j<18;++j){
  L m=(u+l)/2;
  if(large(m))u=m;else l=m;
 }
 return u;
}
Cut slice(const Segment& f,const Slope& a,bool flip){
 L low=ri,high=f.win,xOffer=ra,yOffer=f.offer;
 L a1=sqrtH(BHI),a2=ra,b1=max(ceilQ(55*U,100),f.omitL),b2=min(70*U/100,f.omitH);
 auto atLeast=[&](L p,L q){
  if(p>0)b1=max(b1,ceilQ(q*U,p));
  else if(p<0)b2=min(b2,floorQ(-q*U,-p));
  else if(q>0)b1=U;
 };
 auto condition=[&](L k,L K,L h,L H){
  // A: absolute companion in [m,M] * sqrt(1-x^2).
  L l=timesL(k,f.y)+h,u=timesH(K,f.Y)+H;
  L m=max({0LL,(long long)l,(long long)-u}),M=max(abs(l),abs(u));
  low=max(low,timesL(m,isqrtL(U+timesH(m,m))));
  xOffer=min(xOffer,x_min(m,BHI));
  a1=max(a1,sqrtH(U-ALO*U/max<L>(1,timesH(M,M))));
  a2=min(a2,x_min(m,BHI));
  // B: companion between k*x+h*sqrt(1-x^2) and K*x+H*sqrt(1-x^2).
  L v=max<L>(0,f.Y-h);
  L denom=timesL(k,k)+timesL(v,v);
  if(denom>0)high=min(high,timesH(v,isqrtH(denom)));
  yOffer=max(yOffer,small(k,h,f.win));
  // On [0.55,0.70], 1.274-.8x <= sqrt(1-x^2) <= 1.281-.8x.
  atLeast(1000*k-800*h,1000*rb-(h>=0?1274:1281)*h);
  atLeast(-1000*K+800*H,-1000*ra+(H>=0?1281:1274)*H);
 };
 L u=timesL(a.s,f.z),v=timesH(a.S,f.Z),p=timesL(a.c,f.z),q=timesH(a.C,f.Z);
 if(!flip){condition(a.c,a.C,u,v);condition(a.s,a.S,-q,-p);}
 else {condition(a.c,a.C,-v,-u);condition(a.s,a.S,p,q);}
 return {int32_t(max(low,xOffer)),int32_t(min(high,yOffer)),
         int32_t(a1),int32_t(a2),int32_t(min(U,b1)),int32_t(max<L>(0,b2))};
}
using Pair=array<Cut,2>;
int main(){
 vector<pair<int,int>> todo{{0,0}};
 for(int n=2;n<=8192;n*=2){
  int m=max(128,n);
  vector<Segment> strips;for(int k=0;k<m;k++)strips.emplace_back(k,m);
  vector<vector<Pair>> cache(n);
  vector<Slope> slopes;for(int j=0;j<n;j++)slopes.emplace_back(j,n);
  auto fill=[&](int j){
   if(!cache[j].empty())return;
   cache[j].reserve(m);
   for(auto& f:strips)cache[j].push_back({slice(f,slopes[j],false),slice(f,slopes[j],true)});
  };
  auto estimate=[&](int i,int j){
   auto *a=cache[i].data(),*b=cache[j].data();
   D q=0,z=0;
   for(int k=0;k<m;++k){
    L Q=0,Z=0;
    for(auto u:a[k])for(auto v:b[k]){
     Q+=max(0,v.high-u.low);
     Z+=max(0,min(u.b,v.d)-max(u.a,v.c));
    }
    q+=D(Q)*strips[k].upper;z+=D(Z)*strips[k].lower;
   }
   L p=slopes[i].h,r=slopes[j].h;
   L h=p+r+timesH(p,r)-9*U/5;
   // area = (Q - Z/5)/(2*pi), using distinct bounds for the two terms
   L Q=L((q*106+D(666)*m*U-1)/(D(666)*m*U));
   L Z=L(z*113/(D(3550)*m*U));
   return Q-Z+ceilQ(920*h,1000000);
  };
  vector<pair<int,int>> finer;
  int count=0;L worst=0;int x=-1,y=-1;
  for(auto [p,r]:todo)for(int i=2*p;i<2*p+2;i++)for(int j=max(i,2*r);j<2*r+2;j++){
   fill(i);fill(j);count++;
   L b=estimate(i,j);if(1000000*b>4840*U)b=min(b,estimate(j,i));
   if(b>worst){worst=b;x=i;y=j;}
   if(1000000*b>4840*U)finer.emplace_back(i,j);
  }
  printf("%d tested %d open %zu worst %lld / %lld at %d %d\n",n,count,finer.size(),(long long)worst,(long long)U,x,y);
  fflush(stdout);
  if(finer.empty()){puts("Second chart passed.");return 0;}
  todo.swap(finer);
 }
 return 1;
}
