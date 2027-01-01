// Integer interval proof of the contact inequality in TEN.md.
// All displayed decimal constants in this file are represented by integer ratios.
// C++17. The same binary can be used to discover the adaptive cover or to replay it.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <chrono>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using I=int64_t;
using Wide=__int128_t;
const I S=1LL<<25;
const I A=483,B=128; // thousandths
const I LAMBDA=920, LIMIT=4840; // millionths
I fl(I p,I q){assert(q>0);return p>=0?p/q:-((-p+q-1)/q);}
I ce(I p,I q){return -fl(-p,q);}
I lo(I a,I b){return fl(a*b,S);}
I hi(I a,I b){return ce(a*b,S);}
I down(I p,I q){return fl(p*S,q);}
I up(I p,I q){return ce(p*S,q);}
I root(I x){ // floor(sqrt(S*x))
 assert(0<=x&&x<=10*S);
 I l=0,h=4*S;
 while(h-l>1){I a=(l+h)/2;if(a*a<=x*S)l=a;else h=a;}
 return l;
}
I sqlo(I a){return lo(a,a);}
I sqhi(I a){return hi(a,a);}
struct Trig{I cl,ch,sl,sh,H;bool use;};
Trig range_at(int i,int n){
 I l=S*i/n,h=S*(i+1)/n; // tangent of half the angle
 assert((S%n)==0);
 I cl=down(S-sqhi(h),S+sqhi(h)),ch=up(S-sqlo(l),S+sqlo(l));
 I sl=down(2*l,S+sqhi(l)),sh=up(2*h,S+sqlo(h));
 // cos^4+sin^4 decreases on [0,pi/4]. Its value at l bounds this cell.
 I w=up(S-sqlo(l),S+sqlo(l));
 I m=S-2*lo(sqlo(sl),sqlo(down(S-sqhi(l),S+sqhi(l))));
 (void)w;
 return {cl,ch,sl,sh,m,S*S-l*l>=2*S*l};
}
struct Strip{
 I l,u,qa,qb,qw,ez,el,eh,qmass,emass;
 Strip(int i,int n){
  assert(S%n==0);
  l=i*S/n;u=(i+1)*S/n;
  I d=2*S+sqlo(l),D=2*S+sqhi(u);
  // On a joint offer, (1-|w|)^2 >= (1-b)D_true/2.
  qw=max<I>(0,S-root(fl((1000-B)*d,2000)));
  qa=root(fl(A*d,1000));
  qb=root(ce(B*(D+2*sqhi(qw)),1000))+1;
  // Restrict the subregion used to certify a common omission.
  ez=fl(16*S,100);
  for(int k=0;k<3;k++)ez=max<I>(0,min(ez,root(ce(A*(D+2*sqhi(ez)),1000))+1-S));
  D+=2*sqhi(ez);
  el=root(ce(B*D,1000))+1;
  eh=qa;
  // pi in (333/106,355/113). Mass per choice of signs, excluding strip width.
  qmass=ce(106*S*S,333*lo(d,root(d)));
  emass=fl(113*S*S,355*hi(D,root(D)+1));
  assert(qw<S/14 && ez<=S/6 && qmass<=S/8 && emass<=S/8);
 }
};
struct Bounds{int32_t q[2],l[2],h[2];};
Bounds calculate(const Trig& t,const Strip& x){
 Bounds r{};
 I c1=lo(t.cl,x.l),c2=hi(t.ch,x.u),s1=lo(t.sl,x.l),s2=hi(t.sh,x.u);
 for(int j=0;j<2;j++){
  I q=-x.qw,offer=x.qa-S,l=max(-x.ez,x.el-S),h=min(x.ez,x.eh-S);
  auto term=[&](I k,I K,I a,I b){
   // Component k_actual*(1-w) + a_actual. 0 <= k <= k_actual <= K.
   q=max(q,down(k+a-S,S+k));
   if(k>0){
    offer=min(offer,down(k+a-x.qb,k));
    h=min(h,down(k+a-x.el,k));
   } else {
    if(a<=x.qb)offer=-S;
    if(a<x.el)h=-S;
   }
   if(K)l=max(l,up(K+b-x.eh,K));else if(b>x.eh)l=S;
  };
  if(j==0){term(t.cl,t.ch,s1,s2);term(t.sl,t.sh,-c2,-c1);}
  else{term(t.cl,t.ch,-s2,-s1);term(t.sl,t.sh,c1,c2);}
  // Outside the strip where joint offers are possible use an empty interval.
  r.q[j]=int32_t(min<I>(S,max(q,offer)));
  r.l[j]=int32_t(min<I>(S,l));
  r.h[j]=int32_t(max<I>(-S,h));
 }
 return r;
}
using Cell=pair<int,int>;
struct Row{Trig t;vector<Bounds>d;};
int main(int argc,char**argv){
 int maxDepth=argc>1?atoi(argv[1]):13;
 assert(maxDepth>=4&&maxDepth<=14);
 vector<Cell> cells{{0,0}};
 auto start=chrono::steady_clock::now();
 for(int depth=1;depth<=maxDepth;++depth){
  int n=1<<depth,nt=max(128,2*n);
  vector<Strip> ts;ts.reserve(nt);
  for(int i=0;i<nt;i++)ts.emplace_back(i,nt);
  vector<Row> rows(n);
  for(int i=0;i<n/2+(n==1);i++)rows[i].t=range_at(i,n);
  auto fillrow=[&](int k){
   auto& row=rows[k];if(!row.d.empty())return;
   row.d.reserve(nt);
   for(auto& strip:ts)row.d.push_back(calculate(row.t,strip));
  };
  int count=0;
  vector<Cell> open;
  I worst=-S;int wi=-1,wj=-1;
  for(auto cell:cells)for(int a:{0,1})for(int b:{0,1}){
   int i=2*cell.first+a,j=2*cell.second+b;
   if(j<i || j>=n/2 || !rows[j].t.use)continue;
   fillrow(i);fillrow(j);count++;
   const auto *u=rows[i].d.data(), *v=rows[j].d.data();
   I Q=0,E=0;
   // For nt <= 32768 these accumulators fit in signed 64 bits.
   // At each k use at most 4*2/14*S and 4*2/6*S in width, S/8 in mass.
   for(int k=0;k<nt;++k){
    int qw=0,ew=0;
    for(int x=0;x<2;++x)for(int y=0;y<2;++y){
      qw+=max(0,-u[k].q[x]-v[k].q[y]);
      ew+=max(0,min(u[k].h[x],-v[k].l[y])-max(u[k].l[x],-v[k].h[y]));
    }
    Q+=ts[k].qmass*qw;
    E+=ts[k].emass*ew;
   }
   I r=rows[i].t.H,s=rows[j].t.H;
   I H=r+s+hi(r,s)-fl(9*S,5);
   I bound=ce(Q,S*nt)-fl(E,5*S*nt)+ce(LAMBDA*H,1000000);
   if(bound>worst){worst=bound;wi=i;wj=j;}
   if(bound*1000000>LIMIT*S)open.emplace_back(i,j);
  }
  printf("level %2d tested %d remaining %zu max %lld / %lld box %d %d time %.1fs\n",
    depth,count,open.size(),(long long)worst,(long long)S,wi,wj,
    chrono::duration<double>(chrono::steady_clock::now()-start).count());
  fflush(stdout);
  if(open.empty()){puts("All contact angles covered.");return 0;}
  cells.swap(open);
 }
 puts("Unresolved rectangles.");return 1;
}
