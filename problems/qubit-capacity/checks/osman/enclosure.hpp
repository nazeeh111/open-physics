// Directed binary64 endpoints for the independent MPFR replay.
#pragma once
#include <mpfr.h>
#include <algorithm>
#include <array>
#include <cfenv>
#include <cmath>
#include <complex>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__FAST_MATH__)
#error Compile without fast-math
#endif
namespace enclosure {
using std::min;
using std::max;
using std::array;
using std::vector;
using D = std::complex<double>;
static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53);
inline void need(bool ok, const char *msg) {
    if (!ok) throw std::runtime_error(msg);
}
inline double down(double x) {return std::nextafter(x,-INFINITY);}
inline double up(double x) {return std::nextafter(x,INFINITY);}
struct I {
    double l,h;
    I():l(0),h(0){}
    I(double x):l(x),h(x) {need(std::isfinite(x),"nonfinite point");}
    I(double a,double b):l(a),h(b) {need(a<=b && std::isfinite(a) && std::isfinite(b),"invalid interval");}
    double mid() const {return l+(h-l)/2;}
};
inline std::ostream& operator<<(std::ostream& s,I x) {return s<<"["<<x.l<<", "<<x.h<<"]";}
inline I lower(I x) {return I(x.l);}
inline I upper(I x) {return I(x.h);}
inline I operator+(I x,I y) {return {down(x.l+y.l),up(x.h+y.h)};}
inline I operator-(I x,I y) {return {down(x.l-y.h),up(x.h-y.l)};}
inline I operator-(I x) {return {-x.h,-x.l};}
inline I operator*(I x,I y) {
    double a=x.l*y.l, b=x.l*y.h, c=x.h*y.l, d=x.h*y.h;
    return {down(min(min(a,b),min(c,d))),up(max(max(a,b),max(c,d)))};
}
inline I operator/(I x,I y) {
    need(y.l>0 || y.h<0,"division through zero");
    return x*I(down(1/y.h),up(1/y.l));
}
inline I positive(I x) {return {max(0.,x.l),max(0.,x.h)};}
inline I abs(I x) {return x.l>=0?x:(x.h<=0?-x:I(0,max(-x.l,x.h)));}
inline I sq(I x) {x=abs(x); return {max(0.,down(x.l*x.l)),up(x.h*x.h)};}
inline I cube(I x) {return x*sq(x);}
inline I max(I x,I y) {return {max(x.l,y.l),max(x.h,y.h)};}
inline I min(I x,I y) {return {min(x.l,y.l),min(x.h,y.h)};}
inline I root(I x) {
    need(x.l>=0,"negative radicand");
    return {max(0.,down(std::sqrt(x.l))),up(std::sqrt(x.h))};
}
inline long ceiling(I x) {
    need(abs(x).h<0x1p52,"integer conversion");
    return long(std::ceil(x.h));
}
struct Fixed {
    alignas(std::max_align_t) unsigned char limbs[32];
    mpfr_t val;
    Fixed() {mpfr_custom_init_set(val,MPFR_ZERO_KIND,0,96,limbs);}
    Fixed(const Fixed&)=delete;
    Fixed& operator=(const Fixed&)=delete;
};
using Unary = int (*)(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);
inline double call(Unary f,double x,mpfr_rnd_t r) {
    Fixed a,b;
    need(mpfr_set_d(a.val,x,MPFR_RNDN)==0,"inexact MPFR input");
    f(b.val,a.val,r);
    need(mpfr_number_p(b.val),"MPFR range");
    return mpfr_get_d(b.val,r);
}
inline I mono(Unary f,I x) {return {call(f,x.l,MPFR_RNDD),call(f,x.h,MPFR_RNDU)};}
inline I log(I x) {need(x.l>0,"log domain");return mono(mpfr_log,x);}
inline I exp(I x) {return mono(mpfr_exp,x);}
inline I atanh(I x) {return mono(mpfr_atanh,x);}
inline I sinh(I x) {return mono(mpfr_sinh,x);}
inline I cosh(I x) {return mono(mpfr_cosh,abs(x));}
inline I trig(Unary f,I x) {
    // Both trigonometric functions have Lipschitz constant one.
    double e=up(x.h-x.l);
    return {max(-1.,down(call(f,x.l,MPFR_RNDD)-e)),min(1.,up(call(f,x.l,MPFR_RNDU)+e))};
}
inline I sin(I x) {return trig(mpfr_sin,x);}
inline I cos(I x) {return trig(mpfr_cos,x);}
inline I pi() {
    need(mpfr_custom_get_size(96)<=32,"MPFR storage");
    Fixed a;
    need(mpfr_zero_p(a.val),"MPFR initialization");
    mpfr_const_pi(a.val,MPFR_RNDD);
    double l=mpfr_get_d(a.val,MPFR_RNDD);
    mpfr_const_pi(a.val,MPFR_RNDU);
    return {l,mpfr_get_d(a.val,MPFR_RNDU)};
}
inline void environment() {
    need(std::fegetround()==FE_TONEAREST && up(0)>0 && down(0)<0,"IEEE rounding");
    auto p=pi();
    need(p.l==0x1.921fb54442d18p1 && up(p.l)==p.h,"pi endpoints");
    need(exp(I(0)).l==1 && log(I(1)).h==0 && sin(p).l<0 && sin(p).h>0,"MPFR functions");
    need(exp(I(-1000)).l==0 && exp(I(-1000)).h>0,"subnormal arithmetic");
    std::cout<<"MPFR "<<mpfr_get_version()<<", binary64 outward endpoints\n";
}
struct C {
    I a,b;
    C()=default;
    C(I x,I y):a(x),b(y){}
    explicit C(I x):a(x){}
    explicit C(double x):a(x){}
    explicit C(D z):a(z.real()),b(z.imag()){}
    D mid() const {return {a.mid(),b.mid()};}
};
inline C operator+(C x,C y) {return {x.a+y.a,x.b+y.b};}
inline C operator-(C x,C y) {return {x.a-y.a,x.b-y.b};}
inline C operator-(C z) {return {-z.a,-z.b};}
inline C operator*(C x,C y) {return {x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a};}
inline C operator*(C z,I r) {return {z.a*r,z.b*r};}
inline C operator*(I r,C z) {return z*r;}
inline C operator*(C z,double r) {return z*I(r);}
inline C operator*(double r,C z) {return z*I(r);}
inline I sqnorm(C z) {return positive(sq(z.a)+sq(z.b));}
inline I abs(C z) {return root(sqnorm(z));}
inline C sq(C z) {return {sq(z.a)-sq(z.b),2*z.a*z.b};}
inline C operator/(C z,I r) {return {z.a/r,z.b/r};}
inline C operator/(C z,double r) {return z/I(r);}
inline C operator/(C x,C y) {return x*C(y.a,-y.b)/sqnorm(y);}
inline C root(C z) {
    // Choose a branch locally with no subtraction of close moduli.
    if (z.a.mid()<0) {
        C r=root(C(-z.a,-z.b));
        return {-r.b,r.a};
    }
    I x=root((abs(z)+z.a)/2);
    return {x,z.b/(2*x)};
}
} // namespace enclosure
