// Dyadic affine enclosures and supporting polynomials.
#include "oracle.hpp"
#include <ctime>
#include <cstdint>
#include <map>
#include <tuple>
#include <utility>

using I=std::int64_t;
using J=__int128;
constexpr int prec=39;
constexpr I one=I(1)<<prec;
constexpr I limit=I(1)<<59;
struct Wide {};
inline I guard(J a){
    if(a < -limit || a > limit)throw Wide{};
    return static_cast<I>(a);
}
inline I shortprod(J a){
    // Round toward zero to a dyadic with the specified denominator.
    return guard(a/one);
}
inline I absI(I x){return x<0?-x:x;}
inline I product(I a,I b){return shortprod(J(a)*b);}
inline I quot(I a,I b){if(b<=0)throw Wide{};return guard(J(a)*one/b);}
struct A{
    I c,dx,dy,dt,e;
    A():c(0),dx(0),dy(0),dt(0),e(0){}
    A(int a):A(){c=guard(J(a)*one);}
    A(double)=delete;
    A(I a,I b,I d,I j,I k):c(guard(a)),dx(guard(b)),dy(guard(d)),dt(guard(j)),e(guard(k)){
        if(k<0)throw Wide{};
    }
    I lin()const{return absI(dx)+absI(dy)+absI(dt);}
    I rad()const{return lin()+e;}
    I lo()const{return c-rad();}
    I hi()const{return c+rad();}
    double num()const{return double(c)/one;}
};
A dotI(I a){return A(a,0,0,0,0);}
A rat(I a,I b){
    J t=J(one)*a;return A(guard(t/b),0,0,0,t%b!=0);
}
A operator+(const A&a,const A&b){
    return A(a.c+b.c,a.dx+b.dx,a.dy+b.dy,a.dt+b.dt,a.e+b.e);
}
A operator-(const A&a,const A&b){
    return A(a.c-b.c,a.dx-b.dx,a.dy-b.dy,a.dt-b.dt,a.e+b.e);
}
A operator*(const A&a,const A&b){
    J r=J(absI(a.c))*b.e+J(absI(b.c))*a.e+J(a.rad())*b.rad();
    return A(product(a.c,b.c),shortprod(J(a.c)*b.dx+J(a.dx)*b.c),
        shortprod(J(a.c)*b.dy+J(a.dy)*b.c),shortprod(J(a.c)*b.dt+J(a.dt)*b.c),
        guard(r/one+5));
}
A operator/(const A&a,const A&b){
    if(b.lo()<=0)throw Wide{};
    I t=quot(a.c,b.c);
    auto part=[&](I x,I y){return guard((J(x)*one-J(y)*t)/b.c);};
    I x=part(a.dx,b.dx),y=part(a.dy,b.dy),z=part(a.dt,b.dt);
    J r=J(a.e)*one+J(absI(t))*b.e+J(4)*b.c+J(absI(x)+absI(y)+absI(z))*b.rad();
    return A(t,x,y,z,guard(r/b.lo()+1));
}
A pos2(A a){
    if(a.hi()<=0)return A(0);
    if(a.lo()>=0)return a*a;
    auto d=dotI(max(I(0),a.c));
    auto b=2*d*a-d*d;
    I e=guard(J(a.rad())*a.rad()/(2*one)+2);
    return b+A(e,0,0,0,e);
}

// Scalar intervals used for inexpensive point evaluations.
struct P{
    I a,b;
    P():a(0),b(0){}
    P(I x,I y):a(guard(x)),b(guard(y)){if(x>y)throw Wide{};}
    A toA()const{I m=(a+b)/2;return A(m,0,0,0,max(m-a,b-m));}
};
P operator+(P x,P y){return P(x.a+y.a,x.b+y.b);}
P times(P x,I t){
    I a=product(x.a,t),b=product(x.b,t);
    return P(min(a,b)-1,max(a,b)+1);
}
P mult(P x,int n){return P(guard(J(x.a)*n),guard(J(x.b)*n));}
P divn(P x,int n){return P(x.a/n-1,x.b/n+1);}
P cr(I a,int n){return P(a/n,a/n+1);}
struct Hat{A h,hp,hpp,l,lp;};
map<I,Hat> hats;
Hat Hdata(I z){
    auto i=hats.find(z);if(i!=hats.end())return i->second;
    // The power-series tail after degree 2400 is less than 1/one on [0,.981].
    if(z<=0||1000*z>981*one)throw Wide{};
    P v(0,0);
    for(int i=1200;i>=0;i--)v=times(times(v,z),z)+cr(one,2*i+1);
    v=v+P(0,1);
    A a=dotI(z),h=v.toA(),b=1/(1-a*a),hp=(b-h)/a;
    A hpp=2*b*b-2*hp/a,l=(h-1)/a;
    Hat d{h,hp,hpp,l,(hp-l)/a};hats.emplace(z,d);return d;
}
A smooth(A f,A d,A lo,A hi,A z){
    A v=f+d*(z-dotI(z.c));
    I e=max({I(0),(lo-f+d*dotI(z.rad())).hi(),(hi-f-d*dotI(z.rad())).hi()});
    e=e/2+1;
    return v+A(e,0,0,0,e);
}
struct Tang{A v,p,q;};
map<tuple<I,I,int>,Tang> tangents;
A d2(A z,A y,int n){
    // The even power divided differences are jointly convex.
    I a=(z.c/(one/2048))*(one/2048);
    I lim=z.c<=3*one/4?29*one/32:(z.c<=86*one/100?31*one/32:one);
    I b=(clamp(y.c,-lim,lim)/(one/2048))*(one/2048);
    auto key=make_tuple(a,b,n);
    auto it=tangents.find(key);
    if(it==tangents.end()){
        P v,vz,vy,p(one,one),dp,s,t,u;
        for(int i=1;i<2*n;i++){
            vy=times(vy,b)+v;
            vz=times(vz,b)+mult(dp,i);
            v=times(v,b)+mult(p,i);
            dp=times(dp,a)+p;p=times(p,a);
            if(i&1){
                s=s+divn(v,i+2);t=t+divn(vz,i+2);u=u+divn(vy,i+2);
            }
        }
        it=tangents.emplace(key,Tang{s.toA(),t.toA(),u.toA()}).first;
    }
    const Tang&d=it->second;
    return d.v+d.p*(z-dotI(a))+d.q*(y-dotI(b));
}

struct Axis{
    I lo,hi;
    I mid()const{return (lo+hi)/2;}
    I rad()const{return max(hi-mid(),mid()-lo);}
    A var(int k)const{
        I h=rad();
        return A(mid(),k==0?h:0,k==1?h:0,k==2?h:0,0);
    }
};
struct Cell{
    Axis z,p,u;int mode,first,last,level;
    Cell half(int k,int upper)const{
        Cell b=*this;Axis&a=k==0?b.z:(k==1?b.p:b.u);
        I x=a.mid();if(x<=a.lo||x>=a.hi)throw Wide{};
        if(upper)a.lo=x;else a.hi=x;b.level++;return b;
    }
    Cell restrict(int a,int j)const{
        Cell b=*this;b.first=a;b.last=j;b.level++;return b;
    }
};
const int zlo[]={20,34,50,86,34,34,50,60,70};
const int zhi[]={34,50,86,98,86,50,60,70,86};
constexpr int parts=64;
Cell start(int m,int l,int h){
   return {{zlo[m]*one/100,(zhi[m]*one+99)/100},{-one,one},{0,(42*one+24)/25},m,l,h,0};
}
Model<A> model(const Cell&b){
    A z=b.z.var(0), w=rat(2,5),p=b.p.var(1),t=(1-z)*b.u.var(2);
    A j0=1-p*w,k0=1+p*w,y1=z+j0*t,y2=z-k0*t;
    int j=b.mode;
    A x=(j==0||j==5||j==6)?z:((j==3||j==7||j==8)?rat(6,5)-z:rat(34,100));
    Hat v=Hdata(z.c),a=Hdata(z.lo()),d=Hdata(z.hi());
    A Hm=v.h-1+v.hp*(z-dotI(z.c));
    A hp=smooth(v.hp,v.hpp,a.hp,d.hp,z);
    A c=rat(79,100);
    A nu=j<4?rat(21,79)*smooth(v.l,v.lp,a.l,d.l,z):0;
    A th=(j==6||j==7)?rat(68,100):A(1);
    A r=c*x*x*th*(1-pos2(y2));
    A mu=(j<4?rat(j<2?34:50,79)/(1-z*z):
        (rat(53,1000)*th+rat(214,1000)*(1-th))/(c*th)/(x*x)+rat(182,790))+nu*nu;
    int n=(z.c>9*one/10?96:(z.c>3*one/4?50:(z.c>one/2?18:12)));
    A D=j0*d2(z,y1,n)/2,F=k0*d2(z,y2,n)/2;
    A K=D+F,L=hp+t*(D-F);
    A eps=rat(j==3?150:((j==8||j==2||j==4)?(z.hi()>(7*one+9)/10?60:30):30),1000);
    A w2=w*w*(p*p+(1-p*p)*rat(b.last,parts));
    A cap=rat(3,4)*(1-eps)*(rat(4,5)-rat(5,4)*w2);
    return {x,z,w,p,t,r,mu,nu,Hm,K,L,cap};
}
Model<double> centers(const Model<A>&m){
    return {m.x.num(),m.z.num(),m.w.num(),m.p.num(),m.t.num(),m.r.num(),m.b.num(),
        m.l.num(),m.Hm.num(),m.K.num(),m.L.num(),m.cap.num()};
}
bool skip(const Cell&b){
    // u*(1-w*p) <= 1, (1-z)*u*(1+w*p)<=1+z.
    auto u=b.u.lo,z=b.z.hi;
    if(J(u)*(5*one-2*b.p.hi)>J(5*one)*one)return true;
    A h=(1-dotI(z))*dotI(u)*(1+dotI(b.p.lo)*rat(2,5))-(1+dotI(z));
    return h.lo()>0;
}
int test(const Model<A>&m,const Cell&box,Vec v){
    constexpr int unit=1<<21;
    if(!(v[0]>0))return 1;
    A o[3];
    for(int i=0;i<3;i++){
        if(!(abs(v[i])<64.))return 2;
        o[i]=rat(llround(unit*v[i]),unit);
    }
    if(o[0].lo()<=0||m.r.lo()<=0)return 2;
    try{
      auto g=calc(m,o[0],o[1],o[2]);
      if(g.rA.lo()<=0||g.rB.lo()<=0||g.rC.lo()<=0||g.rD.lo()<=0||g.a.lo()<=0)return 3;
      A lo=g.y2*rat(box.first,parts),hi=g.y2*rat(box.last,parts);
      for(A mu:{g.y1/(1-g.h*g.h-lo),g.y1/(1-g.h*g.h-hi)}){
         auto Z=table(g,m.L,mu);
         auto [a,b,c,d,e,f,u,h]=Z;
         A M=a*c,W=h*a-b*b,J1=M+hi*W,J0=M+lo*W;
         if(a.lo()<=0||J0.lo()<=0||J1.lo()<=0)return 4;
         A U=(a*f-d*d)*c,P=u*W;
         A V=u*M+W*f-h*d*d-e*(a*e-2*b*d);
         if((U+lo*(V+lo*P)).lo()<=0)return 5;
         if((U+hi*(V+hi*P)).lo()<=0)return 6;
         if(P.hi()>0&&(2*U+(lo+hi)*V+2*lo*hi*P).lo()<=0)return 7;
      }
      return 0;
    }catch(Wide){return 8;}
}
