// Integer interval verification of the angular comparison. Compile in C++20 mode.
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
constexpr int bits=51;
constexpr Z unit=Z(1)<<bits;
constexpr int ord=9;
constexpr int cap=2*(ord>14?ord:14);
static_assert(ord>=8 && cap<=40);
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
    explicit R(int n):l(narrow(W(n)*unit)),r(l){}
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
inline int ti(int d,int j){return d*(d+1)/2+j;}
struct P {
    int d;
    vector<R> c;
    explicit P(int n=0):d(n),c(ti(d+1,0)){must(n>=0 && n<=cap,"degree");}
    P(R a):P(0){c[0]=a;}
    R& at(int i,int j){return c[ti(i+j,j)];}
    R at(int i,int j)const{return c[ti(i+j,j)];}
    Z tail()const{
        Z s=0;
        for(size_t k=1;k<c.size();k++)s=addz(s,c[k].mag());
        return s;
    }
};
inline P operator+(const P&a,const P&b){
    if(a.d<b.d)return b+a;
    P t=a;
    for(size_t k=0;k<b.c.size();k++)t.c[k]=t.c[k]+b.c[k];
    return t;
}
inline P operator-(P a){for(auto& x:a.c)x=-x;return a;}
inline P operator-(const P&a,const P&b){return a+(-b);}
inline P operator*(P a,R w){for(auto& x:a.c)x=x*w;return a;}
inline P operator*(R w,P a){for(auto& x:a.c)x=x*w;return a;}
inline P operator*(int w,P a){return R(w)*a;}
inline P operator*(const P&a,const P&b){
    P t(a.d+b.d);
    for(int p=0;p<=a.d;p++)for(int i=0;i<=p;i++){
        R u=a.c[ti(p,i)];if(u.zero())continue;
        for(int q=0;q<=b.d;q++)for(int j=0;j<=q;j++){
            R v=b.c[ti(q,j)];if(v.zero())continue;
            auto& z=t.c[ti(p+q,i+j)];z=z+u*v;
        }
    }
    return t;
}
// Truncated quotient. Terms from the formal product above degree ord bound the exact remainder.
struct Approx {P a;R error;};
Approx quotient(const P& N,const P& D){
    R w=D.c[0];
    must(N.d<=ord,"order");
    Z minD=addz(w.l,-D.tail());
    must(minD>0,"denominator range");
    P Q(ord);
    for(size_t k=0;k<N.c.size();k++)Q.c[k]=N.c[k];
    Z d=0,tot[cap+2]={};
    for(int j=D.d;j>=1;j--){
        Z v=tot[j+1];
        for(int r=0;r<=j;r++)v=addz(v,D.c[ti(j,r)].mag());
        tot[j]=v;
    }
    R inv=R(1)/w;
    for(int p=0;p<=ord;p++)for(int i=0;i<=p;i++){
        R b=Q.c[ti(p,i)]*inv;
        Q.c[ti(p,i)]=b;
        if(b.zero())continue;
        d=addz(d,up(W(tot[ord-p+1])*b.mag()));
        for(int q=1;q<=min(D.d,ord-p);q++)for(int j=0;j<=q;j++){
            R e=D.c[ti(q,j)];
            if(e.zero())continue;
            auto& z=Q.c[ti(p+q,i+j)];z=z-e*b;
        }
    }
    return {std::move(Q),R(d,d)/R(minD,minD)};
}
struct Step {R wt,g,f,k,v,j,i,q,lam,b0,b1,h0,h1;};
struct Reg {bool small;R t,ell,f,sh,z[5],scale;vector<Step> steps; vector<R> virtuals[15];};
Reg input(const char* file){
    ifstream a(file),p("profiles.dat");
    auto get=[&](){Z lo,hi;must(bool(a>>lo>>hi),"input");return R(lo,hi);};
    Reg d;
    R kind=get();d.small=kind.l==unit;
    must(kind.l==kind.r && (d.small||kind.l==0),"case");
    d.t=get();d.ell=get();d.f=get();d.sh=get();
    for(auto& z:d.z)z=get();
    d.scale=get();
    for(int j=0;j<=168;j++){
        Step s{get(),get(),get(),get(),get(),get(),get(),get(),get(),get(),get(),get(),get()};
        must(s.wt.l>=0 && s.b0.l>0 && s.b1.l>0,"weight");
        d.steps.push_back(s);
    }
    for(int i=0;i<15;i++)for(int j=0;j<7;j++){
        Z v;must(bool(p>>v),"profiles");
        d.virtuals[i].push_back(rat(v,10000000));
    }
    return d;
}
struct Coord {P arg,c,s,d,Y;};
Coord coordinate(const Reg&data,int i,int j){
    P x(1);x.c[0]=rat(i,16);x.c[1+j]=rat(1,32);
    P y(6);
    for(int l=0;l<=6;l++)y.c[ti(l,j*l)]=data.virtuals[i+9][l];
    P x2=x*x;
    P h=rat(100,61)*x;
    y=data.scale*(y+4*x*(R(1)-h*h)*(data.z[0]+data.z[1]*h+data.z[2]*h*h+data.z[3]*h*h*h+data.z[4]*h*h*h*h));
    return {x,R(1)-x2,2*x,R(1)+x2,y};
}
static uint64_t checks=0;
int deepest=0;
static Z bin[cap+1][cap+1];
P halfbox(const P&f,int j,int dir){
    P q(f.d);
    for(int p=0;p<=f.d;p++)for(int k=0;k<=p;k++){
        int n=j?k:p-k;
        R v=f.c[ti(p,k)];if(v.zero())continue;
        for(int r=0;r<=n;r++){
            Z b=bin[n][r];
            if(dir<0 && ((n-r)&1))b=-b;
            W x=W(v.l)*b,y=W(v.r)*b;
            R u(narrow(min(x,y)>>n),-narrow((-max(x,y))>>n));
            auto& z=q.c[ti(p-n+r,j?r:k)];z=z+u;
        }
    }
    return q;
}
bool nonnegative(const P& f,int level=0){
    checks++;deepest=max(deepest,level);
    if(f.c[0].l>=f.tail())return true;
    if(level>=42||f.c[0].l<0){
        cerr<<"uncertified center at depth "<<level<<" lower "<<double(f.c[0].l)/unit<<" upper "<<double(f.c[0].r)/unit<<" radius "<<double(f.tail())/unit<<"\n";
        return false;
    }
    W bias=0;
    for(int p=1;p<=f.d;p++)for(int k=0;k<=p;k++)bias+=W(p-2*k)*f.c[ti(p,k)].mag();
    int j=bias<0;
    return nonnegative(halfbox(f,j,-1),level+1)&&nonnegative(halfbox(f,j,1),level+1);
}
// In the center box factor U^2 at V=U*T, then exchange U,V for the second cone.
bool origin(const P&f){
    must(f.c[0].zero() && f.c[1].zero() && f.c[2].zero(),"origin cancellation");
    for(int j=0;j<2;j++){
        // P/U^2 can have total degree 2*cap-2. Use the tensor form on a square.
        P g(cap);
        for(int p=2;p<=f.d;p++)for(int k=0;k<=p;k++){
            int e=j?k:p-k,s=p-2;
            auto v=f.c[ti(p,k)];
            if(e+s<=cap)g.at(s,e)=g.at(s,e)+v;
            else g.c[0].l=addz(g.c[0].l,-v.mag());
        }
        if(!nonnegative(g))return false;
    }
    return true;
}
static Z worstError=0;
void cell(const Reg&data,int i,int j){
    auto X=coordinate(data,i,0),Y=coordinate(data,j,1);
    R left=data.small?R(3):rat(5,2),right=data.small?rat(162,100):rat(27,20);
    must(nonnegative(X.Y+left)&&nonnegative(Y.Y+left)&&nonnegative(right-X.Y)&&nonnegative(right-Y.Y),"virtual range");
    P cd=X.c*Y.c,ss=X.s*Y.s,cs=X.c*Y.s+X.s*Y.c,cs0=X.c*Y.s-X.s*Y.c;
    P d=X.d*Y.d,dd=d*d;
    P a(ord),b(ord),c(ord),im(ord);
    R e0,e1,e2,e3;
    for(const auto&z:data.steps){
        P fee=z.h0*(d-cd);
        P A=d-cd-z.g*ss-fee;
        P B=(R(1)+z.lam-z.h1)*d-z.f*cd-z.i*cs-z.q*ss-(data.t*data.t)*fee;
        P U=-z.k*cs-z.j*ss+data.t*fee,V=-z.v*cs0;
        P delta=A*B-U*U-V*V;
        P ad=A*d,bd=B*d;
        P den=dd+z.b0*ad+z.b1*bd+(z.b0*z.b1)*delta;
        auto add=[&](P& dest,R& err,const P& m){
            auto t=quotient(m,den);
            dest=dest+z.wt*t.a;
            err=err+t.error*z.wt;
        };
        add(a,e0,ad+z.b1*delta);
        add(b,e1,U*d);
        add(c,e2,bd+z.b0*delta);
        add(im,e3,V*d);
    }
    c=c-data.sh+2*data.t*b+data.t*data.t*a;
    b=b+data.t*a;
    bool at0=i==0 && j==0;
    // Bound the matrix-valued sum of Taylor tails after congruence by a scalar.
    R err=4*(e0+2*e1+e2+2*e3);
    worstError=max(worstError,err.r);
    auto norm=X.arg*X.arg+Y.arg*Y.arg;
    P loss=at0?R(1024)*norm:P(R(1));
    R trap=rat(1,1000000)+rat(1,10000);
    a=a-err*loss-trap*norm;
    c=c-err*loss-trap;
    R ell=data.ell,f=data.f;
    P p=rat(1,2)*(X.Y+Y.Y),v=rat(1,2)*(X.Y-Y.Y);
    P p2=p*p,v2=v*v;
    if(data.small){
        a=a-((ell/f)*(ell/f))*(p2+rat(2415,100)*v2);
        b=b-(ell*(ell/f))*(rat(2375,1000)*p+rat(976,1000)*p2+rat(144,100)*v2);
        c=c-(ell*ell)*(R(1)+2*p+rat(1004,1000)*p2+rat(54,1000)*v2);
    }else{
        a=a-((ell/f)*(ell/f))*(p2+rat(1912,100)*v2);
        b=b-(ell*(ell/f))*(rat(2309,1000)*p+rat(96,100)*p2+rat(153,100)*v2);
        c=c-(ell*ell)*(R(1)+2*p+rat(1006,1000)*p2+rat(88,1000)*v2);
    }
    P det=a*c-b*b-im*im;
    if(!(nonnegative(c) && (at0?origin(a):nonnegative(a)) && (at0?origin(det):nonnegative(det)))){
        cerr<<"box "<<i<<" "<<j<<" Taylor "<<double(err.r)/unit<<"\n";
        throw runtime_error("principal minors");
    }
}
int main(int argc,char** argv){
    must(argc==2,"missing input");
    for(int i=0;i<=cap;i++)for(int j=0;j<=i;j++)bin[i][j]=j==0||j==i?1:bin[i-1][j-1]+bin[i-1][j];
    auto d=input(argv[1]);
    for(int i=-9;i<=5;i++){
        for(int j=i;j<=5;j++)cell(d,i,j);
        if(i==5)cout<<argv[1]<<" 120 cells, "<<checks<<" tests, depth "<<deepest<<", error units "<<worstError<<endl;
    }
}
