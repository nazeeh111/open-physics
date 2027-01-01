// Weighted double-bubble checks. C++17 with signed 128-bit integers.
// Fixed-point intervals are closed. All arithmetic rounds outwards.
#ifdef NDEBUG
#error Compile with assertions
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
using i64=std::int64_t;
using i128=__int128_t;
constexpr i64 S=10000000000LL;
i64 bounded(i128 t) {
    constexpr i64 limit=4000000000000000000LL;
    assert(-i128(limit)<=t && t<=i128(limit));
    return i64(t);
}
i64 down(i128 x,i64 y) {
    assert(y>0);
    return bounded(x/y-(x%y<0));
}
struct I {
    i64 l,h;
    I(i64 a,i64 b):l(a),h(b){assert(l<=h);}
    I(int a):I(i64(a)*S,i64(a)*S){}
};
I fraction(int n,int d) {return I(down(i128(n)*S,d),-down(-i128(n)*S,d));}
I operator+(I a,I b){return I(bounded(i128(a.l)+b.l),bounded(i128(a.h)+b.h));}
I operator-(I a,I b){return I(bounded(i128(a.l)-b.h),bounded(i128(a.h)-b.l));}
I operator*(I a,I b){
    i128 p=i128(a.l)*b.l,q=i128(a.l)*b.h,r=i128(a.h)*b.l,s=i128(a.h)*b.h;
    return I(down(std::min({p,q,r,s}),S),-down(-std::max({p,q,r,s}),S));
}
I operator/(I a,I b) {
    assert(b.l>0);
    return I(down(i128(a.l)*S,a.l<0?b.l:b.h),-down(-i128(a.h)*S,a.h>0?b.l:b.h));
}
i64 root(i64 a){
    assert(a>=0);
    i128 target=i128(a)*S;
    // Floating point suggests a starting integer only.
    i64 v=i64(std::sqrt(double(target)));
    assert(v>=0 && v<1000000000000000LL);
    while(i128(v)*v>target)--v;
    while(i128(v+1)*(v+1)<=target)++v;
    assert(i128(v)*v<=target && i128(v+1)*(v+1)>target);
    return v;
}
I sqrtI(I a) {return I(root(a.l),root(a.h)+1);}
I sq(I a) {I r=a*a;return I(std::max(i64(0),r.l),r.h);}
I cube(I a) {return a*sq(a);}
I F(I a) {return a*(3+sq(a));}
I f(I z) {I w=sq(z);return (1-w)*(fraction(218,1000)+fraction(85,1000)*w+sq(w)/20);}
I decreasing_f(I z) {
    return I(f(I(z.h,z.h)).l,f(I(z.l,z.l)).h);
}
I K2(I z) {I w=sq(z);return sq(fraction(2236,1000))-2*w-sq(w)/2;}
i64 leaves[2]={},visits[2]={};
int depth[2]={};
// kind 0 checks the area of a cut. Kind 1 checks the weighted trace.
bool check(int kind,I t,I z) {
    if(t.h-t.l>S/8 || (kind&&z.h-z.l>S/16))return false;
    I C=kind ? fraction(14,10)+20*decreasing_f(z):I(2);
    I L=kind ? 2*C-1:I(4);
    I K=kind ? sqrtI(K2(z)):I(1);
    I Z=kind ? z:I(0);
    if((L-K).l<=0 || (K-Z).l<=0)return false;
    I r=sqrtI((sq(K)-sq(Z))/(sq(L)-sq(K)));
    if(r.l<S/8)return false;
    I d=sqrtI(1+sq(r));
    I p=sqrtI((L+K)*(K+Z)/((L-K)*(K-Z)));
    I q=t/(t*r+d), B=r+d*t, G=(1-p*q)/(q+p), b=q*B;
    I P=1+sq(b)+2*sq(q);
    I V=1+cube(b)+3*sq(q)*(1+b);
    I U=(F(B)+F(G))/V;
    I zc=1-2*cube(q)*U;
    if(zc.l>z.h||z.l>zc.h)return true;
    z=I(std::max(z.l,zc.l),std::min(z.h,zc.h));
    // Difference of cubes. The deficit divided by q^2 is >= DD.
    I Bminusq=r*(d*(1+sq(t))+2*r*t)/(r*t+d);
    I Dnum=sq(Bminusq)*(3-2*b+3*sq(b)+8*sq(q));
    I DD=Dnum/(3*sq(P));
    for(int j=0;j<2;j++) {
        DD=I(DD.l,DD.l);
        I v=P-sq(q)*DD;
        // Only the upper end is needed for the area denominator.
        if(v.h<=0)return false;
        v=I(0,v.h);
        DD=Dnum/(sq(P)+P*v+sq(v));
    }
    // Retain a lower bound only. Discard the unused upper endpoint.
    DD=I(DD.l,DD.l);
    if(!kind){
        I w=sq(z);
        I fscaled=2*q*U*(1+z)*(fraction(218,1000)+fraction(85,1000)*w+sq(w)/20);
        I P0=P-sq(q)*DD;
        assert(P0.h>0);
        return (1+sq(G)+2*DD-fscaled*I(0,P0.h)).l>=0;
    }
    I mismatch=1+sq(B)+q*U*(1-sq(b));
    return (K*(1+sq(G))+C*DD-mismatch).l>=0;
}
void verify(int kind,I t,I z,int level) {
    ++visits[kind];
    if(check(kind,t,z)){
        ++leaves[kind];
        depth[kind]=std::max(depth[kind],level);
        return;
    }
    if(level>70){
        std::cerr<<"Failed interval "<<kind<<" t "<<t.l<<" "<<t.h<<" z "<<z.l<<" "<<z.h<<"\n";
        std::abort();
    }
    if(!kind||t.h-t.l>z.h-z.l){
        i64 m=(t.l+t.h)/2;
        assert(m>t.l&&m<t.h);
        verify(kind,I(t.l,m),z,level+1);
        verify(kind,I(m,t.h),z,level+1);
    } else {
        i64 m=(z.l+z.h)/2;
        assert(m>z.l&&m<z.h);
        verify(kind,t,I(z.l,m),level+1);
        verify(kind,t,I(m,z.h),level+1);
    }
}
int main() {
    for(int kind:{0,1}){
        verify(kind,I(0,8*S),I(0,S),0);
        assert(visits[kind]==2*leaves[kind]-1);
        std::cout<<(kind?"weighted trace":"cut area")<<" leaves "<<leaves[kind]
                 <<" max depth "<<depth[kind]<<std::endl;
    }
}
