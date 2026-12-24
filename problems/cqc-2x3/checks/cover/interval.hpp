// Finite enclosures. All endpoints and remainders are exact integer multiples of 2^(-43).
#pragma once
#include <string>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <algorithm>
#include <limits>
#include <utility>
#include <vector>
#include <stdexcept>
using namespace std;
using Z=int64_t;
using W=__int128;
static_assert(sizeof(Z)==8 && sizeof(W)==16);
constexpr int bits=43;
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
// The ten polynomial coefficients are point dyadics. Every rounding
// error goes into a single remainder. All polynomial coefficients have
// magnitude at most 2^59 in stored units. Before a product, test the
// same cap on the two remainders. Then a sum bounded by a product of
// two coefficient 1-norms is < (11*2^59)^2 < 2^125.
constexpr Z maxc=Z(1)<<59;
inline Z ckcoef(Z a){must(a>=-maxc&&a<=maxc,"coefficient overflow");return a;}
struct J {
    Z a=0;
    array<Z,3> d{};
    array<Z,6> h{};
    R rem;
    J()=default;
    J(int t):a(ckcoef(narrow(W(t)*unit))){}
    J(R v):a(ckcoef(mid(v))),rem(v-pt(a)){}
    static J var(R v,int i){
        Z m=mid(v);J r(pt(m));
        r.d.at(i)=ckcoef(narrow(max(W(m)-v.l,W(v.r)-m)));return r;
    }
    Z lin()const{return abs(d[0])+abs(d[1])+abs(d[2]);}
    Z quad()const{return abs(h[0])+abs(h[1])+abs(h[2])+abs(h[3])+abs(h[4])+abs(h[5]);}
    R range()const{
        Z w=lin()+abs(h[1])+abs(h[3])+abs(h[4]);
        return R(a-w+min(Z(0),h[0])+min(Z(0),h[2])+min(Z(0),h[5]),
                 a+w+max(Z(0),h[0])+max(Z(0),h[2])+max(Z(0),h[5]))+rem;
    }
    void check()const{
        Z b=abs(a);for(Z i:d)b|=abs(i);for(Z i:h)b|=abs(i);
        must(b<maxc,"oversize jet");
    }
};
inline J operator+(J u,const J& v){
    u.a+=v.a;for(int i=0;i<3;i++)u.d[i]+=v.d[i];
    for(int i=0;i<6;i++)u.h[i]+=v.h[i];
    u.rem=u.rem+v.rem;u.check();return u;
}
inline J operator-(J u){
    u.a=-u.a;for(Z&v:u.d)v=-v;for(Z&v:u.h)v=-v;u.rem=-u.rem;return u;
}
inline J operator-(const J&u,const J&v){return u+(-v);}
inline Z roundcoef(W n){
    W q=(n+unit/2)>>bits;
    must(-maxc<=q&&q<=maxc,"jet product outside range");
    return Z(q);
}
inline J operator*(const J&u,const J&v){
    Z eu=ckcoef(u.rem.mag()),ev=ckcoef(v.rem.mag());
    J z;
    W ua=u.a,va=v.a;
    z.a=roundcoef(ua*va);
    int k=0;
    for(int i=0;i<3;i++){
        z.d[i]=roundcoef(ua*v.d[i]+va*u.d[i]);
        for(int j=0;j<=i;j++,k++){
            W t=ua*v.h[k]+va*u.h[k]+W(u.d[i])*v.d[j];
            if(i!=j)t+=W(u.d[j])*v.d[i];
            z.h[k]=roundcoef(t);
        }
    }
    Z a=u.lin(),b=u.quad(),c=v.lin(),d=v.quad();
    W r=W(a)*d+W(b)*(c+d)+W(abs(u.a)+a+b)*ev+W(abs(v.a)+c+d+ev)*eu;
    z.rem=sym(ckcoef(up(r+5*unit)));
    return z;
}
inline J operator*(J u,R v){
    Z m=ckcoef(mid(v));
    Z ev=ckcoef((v-pt(m)).mag()),eu=ckcoef(u.rem.mag());
    W r=W(abs(u.a)+u.lin()+u.quad())*ev+W(abs(m)+ev)*eu;
    u.a=roundcoef(W(u.a)*m);
    for(Z& i:u.d)i=roundcoef(W(i)*m);
    for(Z& i:u.h)i=roundcoef(W(i)*m);
    u.rem=sym(ckcoef(up(r+5*unit)));
    return u;
}
inline J operator*(R x,J y){return y*x;}
inline J operator*(J u,int t){
    must(t>=-32768&&t<=32768,"large multiplier");
    auto scale=[&](Z v){return ckcoef(narrow(W(v)*t));};
    u.a=scale(u.a);for(Z& w:u.d)w=scale(w);for(Z& w:u.h)w=scale(w);
    u.rem=u.rem*t;return u;
}
inline J operator*(int t,J u){return u*t;}
inline J operator/(J u,R t){
    if(t.l>unit/1000)return u*(R(1)/t);
    R err=u.rem/t;
    auto div=[&](Z z){R w=pt(z)/t;Z c=ckcoef(mid(w));err=err+centered(w-pt(c));return c;};
    u.a=div(u.a);for(Z& w:u.d)w=div(w);for(Z& w:u.h)w=div(w);
    u.rem=err;return u;
}
inline J operator/(J u,int t){return u/R(t);}
inline J inverse(J v){
    if(v.a<0)return -inverse(-v);
    R a=pt(v.a);v.a=0;v=v/a;
    R h=v.range();must(h.l>-unit,"inverse");
    J r=J(1)-v+v*v;
    r.rem=r.rem-h*h*h/(R(1)+h);
    return r/a;
}
inline J operator/(const J& u,const J& v){return u*inverse(v);}
inline J sq(const J&x){return x*x;}
inline R ratd(double a,int n=24){
    must(abs(a)<100000&&n>=0&&n<=bits,"proposed number outside range");
    Z k=llround(ldexp(a,n));
    return pt(narrow(W(k)*(Z(1)<<(bits-n))));
}
inline double cv(const J& p){return value(p.a);}
inline R split(R i,int r){Z h=mid(i);return r?R(h,i.r):R(i.l,h);}
inline R positive_part(R a){return R(max(Z(0),a.l),max(Z(0),a.r));}
const R c=rat(79,100);
const R one=1;
