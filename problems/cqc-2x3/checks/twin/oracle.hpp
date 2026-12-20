// Real-valued proposals. No floating-point comparison accepts a cell.
#include <array>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <type_traits>
using namespace std;
using Vec=array<double,3>;
double sq(double x){return x*x;}
struct Point{
 double v;Vec p;
 Point():v(-1e10),p{}{}
 Point(double a,Vec b):v(a),p(b){}
 bool operator<(const Point&m)const{return v>m.v;}
};
template<class F> Point opt(F f, Vec v, double step=.15, int ct=135){
 Point y[4]; auto ev=[&](Vec a){double score=f(a);return Point(isfinite(score)?score:-1.e10,a);};
 y[0]=ev(v);
 for(int i=0;i<3;i++){Vec u=v;u[i]+=step*(abs(u[i])+.0005);y[i+1]=ev(u);}
 auto mix=[&](Vec u,Vec v,double t){for(int i=0;i<3;i++)u[i]+=t*(v[i]-u[i]);return ev(u);};
 for(int j=0;j<ct;j++){
  sort(y,y+4);if(y[0].v-y[3].v<1.e-12)break;
  Vec t;for(int i=0;i<3;i++)t[i]=(y[0].p[i]+y[1].p[i]+y[2].p[i])/3;
  Point r=mix(t,y[3].p,-1);
  if(r<y[0])y[3]=min(mix(t,r.p,2),r);
  else if(r<y[2])y[3]=r;
  else{
   Point o=min(r,y[3]);Point g=mix(t,o.p,.5);
   if(g<o)y[3]=g;else for(int i=1;i<=3;i++)y[i]=mix(y[0].p,y[i].p,.5);
  }
 }
 return *min_element(y,y+4);
}

template<class F> struct Model{
 F x,z,w,p,t,r,b,l,Hm,K,L,cap;
};
template<class F> struct Eval{
    F a,b,c0,c1,d,e,f,h,rA,rB,rC,rD,y1,y2,rho,W;
};
template<class F> struct Span{
    F a,b,c,d,e,f,g,h;
};
template<class F> Eval<F> calc(const Model<F>&V,F U,F X,F M){
 const F &p=V.p,&r=V.r,&t=V.t,&w=V.w,&K=V.K,&b=V.b,&l=V.l;
 F S=r*U,N=M*V.z;
 F h=b*X*X+N*N,cap=V.cap;
 F e0=b*X-l*N;
 F a=1-w*w;
 if constexpr(is_same_v<F,double>){
    if(!(S>0&&S<.7&&r>0))return {};
 }
 F j0=1/(1-S/3),j1=1/(a-S/3);
 F v0=F(1)/3+S*j0,v1=F(1)/3+S*j1;
 F D0=U-v0*h,D1=U*a-v1*h;
 if constexpr(is_same_v<F,double>){
    if(!(D0>1.e-12&&D1>1.e-12))return {};
 }
 F P0=v0/D0,P1=v1/D1;
 F dj=j0*j1,dp=U*(v0+S*dj)/(D0*D1);
 F y0=e0-h*j0,y1=e0-h*j1;
 F u0=l+N*j0,u1=l+N*j1;
 F df=V.Hm-N*N*P0-F(1)/65536;
 F ef=u0-P0*N*y0;
 F rf=0-U*j0/3-b*(1-j0*X)*(1-j0*X)-u0*u0-P0*y0*y0-F(1)/65536;
 F dd=0-N*N*dp;
 F de=N*(dj*(1+P1*h)-dp*y0);
 F dr=dj*(b*X*(2-(j0+j1)*X)-U/3-N*(u0+u1)+P1*h*(y0+y1))-dp*y0*y0;
 F v=p*w;
 return {df,ef,rf,dd,de,dr,1/(3*r),v,cap-S,cap*U-h,D0,D1,1-w*w,w*w-v*v,t,K};
}
template<class F> Span<F> table(const Eval<F>&g,F L,F nu){
 F K=g.W,v=g.h,t=g.rho,Z=t*t*K+nu*g.c1;
 F a=g.a+t*t*K+Z*v*v-2*t*v*L,b=Z*v-t*L;
 F d=g.b+L+nu*g.d*v*v-t*K*v;
 F e=nu*g.d*v-t*K,f=K+g.c0+nu*g.e*v*v;
 return {a,b,g.a,d,e,f,g.f,Z};
}
double sLeft=0.,sRight=1.;
struct Num{
 Model<double> m;
 double reg=0.;
 double operator()(Vec v)const{
    auto [S,L,M]=v;if(!(S>=.030&&S<=60&&abs(L)<=60&&abs(M)<=60))return -600.;
    auto g=calc(m,S,L,M);
    double U=min({g.rA,g.rB,g.rC,g.rD,g.a});
    if(!(U>0))return -500.+max(-1000.,U);
    double val=1e5,V=1.e5;
    for(double nu:{g.y1/(1.-g.h*g.h-g.y2*sRight),g.y1/(1.-g.h*g.h-g.y2*sLeft)}){
      auto z=table(g,m.L,nu);
      double a=z.a,b=z.b,d=z.d,e=z.e;
      double h=g.y2*(sRight-sLeft),l=g.y2*sLeft;
      double det1=z.h*a-b*b,det=a*g.a+l*det1,D=det+det1*h;
      if(a<=0||det<=0||D<=0)return -200.+max(-1000.,min(a,D));
      double T=z.f+l*z.g-(d*d*(g.a+z.h*l)+l*e*(a*e-2.*b*d))/det;
      double TT=z.f+(l+h)*z.g-(d*d*(g.a+z.h*(l+h))+(l+h)*e*(a*e-2.*b*d))/D;
      double H=(T*det+TT*D-z.g*det1*h*h)/(det+D);
      if(det1<=0)H=min(T,TT);
      val=min({val,T,TT,H});
      V=min({V,T*det,TT*D,H*(det+D)*.5});
    }
    if(reg>0){
      double u=g.rA*g.rB*g.rC*g.rD/(S*S*S)*g.a/m.Hm;
      if(val>0)return 10+log(max(1.e-24,1.e16*u*sq(V)));
      else val+=reg*log(max(1.e-24,u));
    }
    return val;
 }
 Point choose(int n=1,Vec init={},int steps=110) const{
    Point best;
    auto [x,z,w,p,t,r,b,l,Hm,K,L,cap]=m;

    for(int i=0;i<n;i++){
       Vec u={min(.54*cap,r*.8),.4,-.39*z};
       if(!i&&init[0]>0)u={init[0]*r,init[1],init[2]*z};
       if(i==1)u={min(.52*cap,r*1.35),.73,-.75*z};
       if(i==2)u={.33*cap,.19,-.45*z};
       if(i==3)u={.18*cap,.2,-.23*z};
       if(i==4)u={.7*cap,.35,-1.2*z};
       if(i==5)u={.8*cap,.10,-.3*z};
       for(int j=0;j<36&&(operator()({u[0]/r,u[1],u[2]/z})<-490);j++) {u[1]*=.78;u[2]*=.78;}
       u[0]/=r;u[2]/=z;Point h=opt(*this,u,.20,steps);
       best=min(h,best);
    }
    return best;
 }
};
