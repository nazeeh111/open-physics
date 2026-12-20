// Integer interval verification of the odd trial. Compile in C++20 mode.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <limits>
#include <utility>
#include <vector>
#include <stdexcept>
using namespace std;
using Z=int64_t;
using W=__int128;
constexpr int bits=46;
constexpr Z unit=Z(1)<<bits;
#include <cmath>
#include <array>
inline void must(bool ok,const char* why){if(!ok)throw runtime_error(why);}
inline Z narrow(W a){
    must(a>=-W(numeric_limits<Z>::max()) && a<=W(numeric_limits<Z>::max()),"interval overflow");
    return Z(a);
}
inline Z addz(Z a,Z b){return narrow(W(a)+b);}
inline Z down(W a){return narrow(a>>bits);}
inline Z up(W a){return -down(-a);}
inline Z floordiv(W a,Z b){
    must(b>0,"bad denominator");
    return a<0?-narrow((-a+b-1)/b):narrow(a/b);
}
struct R {
    Z l=0,r=0;
    R()=default;
    R(Z a,Z b):l(a),r(b){must(l<=r && l>-numeric_limits<Z>::max(),"inverted interval");}
    R(int n):l(narrow(W(n)*unit)),r(l){}
    Z mag()const{return max(r,-l);}
    bool zero()const{return !(l|r);}
};
inline R rat(Z a,Z b){return R(floordiv(W(a)*unit,b),-floordiv(-W(a)*unit,b));}
inline R operator-(R a){return R(-a.r,-a.l);}
inline R operator+(R a,R b){return R(addz(a.l,b.l),addz(a.r,b.r));}
inline R operator-(R a,R b){return a+(-b);}
inline R operator*(R a,R b){
    W u=W(a.l)*b.l,v=W(a.l)*b.r,x=W(a.r)*b.l,y=W(a.r)*b.r;
    return R(down(min(min(u,v),min(x,y))),up(max(max(u,v),max(x,y))));
}
inline R operator/(R a,R b){
    must(b.l>0,"nonpositive divisor");
    return R(floordiv(W(a.l)*unit,a.l>=0?b.r:b.l),-floordiv(-W(a.r)*unit,a.r<=0?b.r:b.l));
}
inline R operator*(int k,R a){return R(k)*a;}
inline R operator*(R a,int k){return a*R(k);}
inline R operator/(R a,int k){return a/R(k);}

inline R sym(Z a){must(a>=0,"negative radius");return R(-a,a);}
inline R centered(R a){return sym(a.mag());}
inline R hull(R a,R b){return R(min(a.l,b.l),max(a.r,b.r));}
inline R pt(Z t){return R(t,t);}
inline Z mid(R a){return Z((W(a.l)+a.r)>>1);}
inline double value(Z r){return double(r)/unit;}
inline ostream& operator<<(ostream& o,R a){return o<<"["<<value(a.l)<<","<<value(a.r)<<"]";}
inline R ipow(R a,int n){R p=1;for(;n;n/=2,a=a*a)if(n%2)p=p*a;return p;}
struct J {
    R a;
    array<R,3> d{};
    array<R,6> h{};
    R rem;
    J()=default;
    J(int t):a(t){}
    J(R v):a(v){}
    static J var(R v,int i){
        Z m=mid(v);J r(pt(m));r.d.at(i)=pt(max(m-v.l,v.r-m));return r;
    }
    R lin()const{return centered(d[0])+centered(d[1])+centered(d[2]);}
    R quad()const{R b;for(auto v:h)b=b+centered(v);return b;}
    R range()const{return a+lin()+quad()+rem;}
};
inline J operator+(J u,const J&v){
    u.a=u.a+v.a;for(int i=0;i<3;i++)u.d[i]=u.d[i]+v.d[i];
    for(int i=0;i<6;i++)u.h[i]=u.h[i]+v.h[i];
    u.rem=u.rem+v.rem;return u;
}
inline J operator-(J u){
    u.a=-u.a;for(auto&v:u.d)v=-v;for(auto&v:u.h)v=-v;u.rem=-u.rem;return u;
}
inline J operator-(const J&u,const J&v){return u+(-v);}
inline J operator*(const J&u,const J&v){
    J z(u.a*v.a);int k=0;
    for(int i=0;i<3;i++){
        z.d[i]=u.a*v.d[i]+v.a*u.d[i];
        for(int j=0;j<=i;j++,k++){
            z.h[k]=u.a*v.h[k]+v.a*u.h[k]+u.d[i]*v.d[j];
            if(i!=j)z.h[k]=z.h[k]+u.d[j]*v.d[i];
        }
    }
    R a=u.lin(),b=u.quad(),c=v.lin(),d=v.quad();
    z.rem=(u.a+a+b)*v.rem+(v.a+c+d+v.rem)*u.rem+a*d+b*(c+d);
    return z;
}
inline J operator*(J u,R v){
    u.a=u.a*v;for(auto&w:u.d)w=w*v;for(auto&w:u.h)w=w*v;u.rem=u.rem*v;return u;
}
inline J operator*(R x,J y){return y*x;}
inline J operator*(J u,int t){return u*R(t);}
inline J operator*(int t,J u){return u*R(t);}
inline J operator/(J u,int t){return u*(R(1)/t);}
inline J operator/(J u,R t){return u*(R(1)/t);}
inline J inverse(J v){
    if(v.a.r<0)return -inverse(-v);
    R a=v.a;
    v.a=R(0);v=v/a;
    R h=v.range();must(h.l>-unit,"inverse");
    J r=J(1)-v+v*v;
    r.rem=r.rem-h*h*h/(R(1)+h);
    return r/a;
}
inline J operator/(const J& u,const J& v){return u*inverse(v);}
inline J sq(const J&x){return x*x;}
constexpr int cut=86;
template<int k> J coeff(J s){
    // k=-1 evaluates 2f(sqrt(s)), otherwise H(sqrt(s)) or a derivative d/ds
    R q=pt(s.range().mag());must(q.r<=unit*3/5,"H series");
    J y;
    for(int j=cut-1;j>=0;j--){
        R c;
        if constexpr(k==-1)c=rat(1,(j+1)*(2*j+1));
        if constexpr(k==0)c=rat(1,2*j+1);
        if constexpr(k==1)c=rat(j+1,2*j+3);
        if constexpr(k==2)c=rat((j+1)*(j+2),2*j+5);
        y=y*s+J(c);
    }
    R b=ipow(q,cut)*(R(cut+3)/(R(1)-q)/(R(1)-q));
    y.rem=y.rem+centered(b);
    if constexpr(k==-1)return s*y;
    return y;
}
const R c=rat(79,100),slack=rat(1,10000);
struct Data {J x,z,phi,fu,fv,p1,p2,P2,P3,P4;};
struct Side {J l,t,p1,p2,D,E,F;};
Side make(J m,J d){
    J x=m-d,z=m+d,h=m-J(rat(48,100)),t=(J(1)+x)/rat(148,100),u=(J(1)+z)/rat(148,100);
    J l=(J(1)-rat(68,10)*h+rat(175,100)*sq(d)-(J(rat(52,100))+40*h)*d)/u;
    J delta=d*(J(rat(-6,1000))+rat(24,10)*h);
    J theta=d*(J(rat(294,1000))+rat(26,10)*h)/2;
    J f=inverse(J(1)+sq(theta)),co=(J(1)-sq(theta))*f,si=2*theta*f;
    const R a=rat(-1973405,10000000),b=rat(9289848,10000000),e=rat(-1584342,10000000);
    const R r=rat(4515,100000),s=rat(-1124821,10000000),j=rat(257723,10000000);
    J M=a*co+b*si,N=b*co+a*si,O=e*co+r*si,U=r*co+e*si,V=s*(co+si);
    J A=(-(J(j)+delta)/V-l*z)*t,B=3*V/(c*t);
    J H=(coeff<0>(z*z)-J(1))/(z*z);
    J p1=(c*x*H*(A-l*z*t)-M)/(l*t),p2=(c*A*t/3-O)/(l*t*t);
    J D=c*(A*A+2*A*l*z*t)/3;
    J E=2*l*u*(N-c*x*H*B)-sq(l*u)-c*sq(B)/3;
    J F=2*l*u*U;
    return {l,t,p1,p2,D,E,F};
}
Data setup(J m,J d){
    J x=m-d,z=m+d;
    auto a=make(m,d),b=make(m,-d);
    J s=x*x,t=z*z,r=s+t,h=coeff<0>(r),v=coeff<0>(t);
    J phi=coeff<-1>(r)-coeff<-1>(s)-coeff<-1>(t)-c*s*(v-J(1));
    J fu=2*x*(h-coeff<0>(s)-c*(v-J(1)));
    J fv=2*z*(h-v-c*s*coeff<1>(t));
    J D=sq(a.l*a.t);
    J P2=(J(rat(11003313,10000000))+a.D-b.E)/D+J(slack);
    J P3=(J(rat(18216,100000))-b.F)/(D*a.t);
    J P4=J(rat(1719,100000))/(D*sq(a.t));
    return {x,z,phi,fu,fv,a.p1,a.p2,P2,P3,P4};
}

const R width=rat(6,100);
bool near(const Data&b,int n){
    const R k=rat(-66,100);
    R mn=R(100),ep(0),km(100);
    for(int j=-n;j<n;j++){
        J a=J::var(hull(j*width/n,(j+1)*width/n),2);
        J u=b.x+a,v=b.z+k*a,s=u*u,t=v*v,r=s+t;
        J H=coeff<0>(r),F=coeff<1>(r),sv=coeff<1>(t);
        J K=H-coeff<0>(t)-c*s*sv;
        J aa=2*(H-coeff<0>(s)-c*(coeff<0>(t)-J(1)))+4*s*(F-coeff<1>(s));
        J ab=4*u*v*(F-c*sv),bb=2*K+4*t*(F-sv-c*s*coeff<2>(t));
        J D=aa+2*k*ab+k*k*bb-2*b.P2-6*b.P3*a-12*b.P4*a*a-4*k*b.p1-12*k*b.p2*a;
        J E=ab+k*bb-2*b.p1-4*b.p2*a;
        mn=pt(min(mn.l,D.range().l)); ep=pt(max(ep.r,E.range().mag()));km=pt(min(km.l,K.range().l));
    }
    if(mn.l<=0||km.l<=0||(2*mn*km-ep*ep).l<=0)return false;
    return true;
}
constexpr int N=50;
R sumH(R x){R y;for(int i=N-1;i>=0;i--)y=y*x+rat(1,2*i+1);return y;}
R derH(R x){R y;for(int i=N-1;i>=1;i--)y=y*x+rat(i,2*i+1);return y;}
R sumF(R x){R y;for(int i=N;i>=1;i--)y=y*x+rat(1,i*(2*i-1));return y*x;}
R K(R u,R v){R s=u*u,t=v*v;return sumH(s+t)-sumH(t)-c*s*derH(t);}
R witness(R u,const J& Q){
    // floating arithmetic only proposes a dyadic trial number
    double x=value(mid(u)),target=value(mid(Q.a)),s=x*x;
    double a=0,b=min(1.,sqrt(max(0.,1.08-s)));
    for(int i=0;i<20;i++){
        double m=(a+b)/2,t=m*m,g=0,j=0,w=0;
        for(int k=N-1;k>=1;k--){
            g=g*(s+t)+1./(2*k+1);j=j*t+1./(2*k+1);w=w*t+k/(2.*k+1);
        }
        if(2*m*((s+t)*g-t*j-.79*s*w)>abs(target))b=m;else a=m;
    }
    double y=(target>0?1:-1)*a;
    must(y>=-1&&y<=1,"witness range");
    Z z=Z(y*unit);must(abs(z)<=unit,"witness");
    return pt(z);
}
int tries=0;
Z worst=unit;
bool far(const Data&b,R u,int depth=0){
    ++tries;
    R h=pt(mid(u));R av=u-b.x.range();
    if(av.mag()<=width.l)return true;
    J a=J(h)-b.x;
    J Q=b.fv+2*a*(b.p1+b.p2*a);
    R t=witness(h,Q);
    R s=h*h,w=t*t;
    must((s+w).r<=rat(11,10).l,"radius");
    R F=sumF(s+w)-sumF(s)-sumF(w)-c*s*(sumH(w)-R(1));
    R du=2*h*(sumH(s+w)-sumH(s)-c*(sumH(w)-R(1)));
    J P=b.phi+b.fu*a+Q*(J(t)-b.z)+a*a*(b.P2+a*(b.P3+a*b.P4));
    J D=b.fu+2*(b.p1+2*b.p2*a)*(J(t)-b.z)+a*(2*b.P2+a*(3*b.P3+4*a*b.P4));
    R rho=pt((u-h).mag());
    R upper=(2*b.P2+4*b.p2*(J(t)-b.z)).range()+av*(6*b.P3.range()+av*(12*b.P4.range()));
    R delta=(J(du)-D).range();
    // convexity of Phi_N in u, Taylor upper bound on P
    R Y=F-P.range()-rho*pt(delta.mag())-rho*rho*pt(max(Z(0),upper.r))/2;
    if(Y.l>=0){
        R U=pt(u.mag()),L=pt(max(Z(0),max(u.l,-u.r)));
        R ka=K(L,t),kb=K(U,t);
        R E=2*t*hull(ka,kb)-Q.range()-2*(u-h)*(b.p1+2*b.p2*a).range()-2*b.p2.range()*(u-h)*(u-h);
        R penalty=E*(R(-unit,unit)-t);
        if((Y+penalty).l>=0||(ka.l>0&&(4*Y*ka-pt(E.mag())*pt(E.mag())).l>=0))return true;
    }
    if(depth>=18)return false;
    return far(b,R(u.l,h.l),depth+1)&&far(b,R(h.l,u.r),depth+1);
}
int good=0,attempts=0,nearmiss=0;
void cell(R m,R d,int depth=0){
    attempts++;
    J a=J::var(m,0),q=J::var(d,1);
    auto b=setup(a,q);
    must(b.x.range().l>rat(44,100).r&&b.x.range().r<rat(52,100).l,"means");
    bool ok=near(b,6);
    if(!ok)nearmiss++;
    if(ok&&far(b,R(-unit,unit))){
        good++;
        return;
    }
    if(depth>=20){cerr<<"bad "<<m<<d<<" near "<<ok<<endl;must(false,"depth");}
    if((m.r-m.l)*8>d.r-d.l){
        cell(R(m.l,mid(m)),d,depth+1);cell(R(mid(m),m.r),d,depth+1);
    }else{
        cell(m,R(d.l,mid(d)),depth+1);cell(m,R(mid(d),d.r),depth+1);
    }
}
int main(int argc,char**argv){
    int M=argc>1?stoi(argv[1]):478,E=argc>2?stoi(argv[2]):481;
    int L=argc>3?stoi(argv[3]):-25,Rh=argc>4?stoi(argv[4]):25;
    for(int m=M;m<E;m++)for(int d=L;d<Rh;d+=5){
        cell(hull(rat(m,1000),rat(m+1,1000)),hull(rat(d,1000),rat(min(Rh,d+5),1000)));
        cout<<"through "<<m<<" "<<d<<" leaves "<<good<<" attempts "<<attempts<<" near "<<nearmiss<<" intervals "<<tries<<endl;
    }
}
