// Dyadic intervals at fixed scale 2^-80. No proof inequality uses double.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
#ifdef NDEBUG
#error Assertions required
#endif

using Z = __int128;
using U = unsigned __int128;
using std::array;
using std::vector;
constexpr Z S = Z(1)<<80, lim = Z(1)<<103;
inline Z mag(Z x){ return x>=0?x:-x; }
inline Z mul_down(Z a,Z b){
    if(!a || !b) return 0;
    // Compute high 126 bits after discarding the 80 low bits.
    const U x=mag(a), y=mag(b);
    assert(x<lim && y<lim);
    const U xl=uint64_t(x), yl=uint64_t(y), xh=x>>64, yh=y>>64;
    Z v=(xh*yh<<48)+((xl*yh+xh*yl+((xl*yl)>>64))>>16);
    return (a<0)==(b<0)?v:-v-1;
}
inline Z div_down(Z a,Z b){
    assert(b>0 && b<lim && mag(a)<lim);
    U x=mag(a), y=b;
    U q=x/y;
    assert(q<(U(1)<<46));
    U r=x%y;
    for(int i=0;i<4;i++){
        r<<=20;
        q=(q<<20)+(r/y);
        r%=y;
    }
    return a<0?-Z(q)-(r!=0):Z(q);
}

struct I {
    Z a,b;
    I(int n=0):a(n*S),b(a){}
    I(Z x,Z y):a(x),b(y){if(!(-lim<x && x<=y && y<lim)){std::cerr<<"range error "<<double(x)/double(S)<<" "<<double(y)/double(S)<<std::endl;std::abort();}}
    I operator-()const{return I(-b,-a);}
    I operator+(I y)const{return {a+y.a,b+y.b};}
    I operator-(I y)const{return {a-y.b,b-y.a};}
    I operator*(I y)const{
        auto [c,d]=y;
        if(a>=0){
            if(c>=0) return {mul_down(a,c),-mul_down(-b,d)};
            if(d<=0) return {mul_down(b,c),-mul_down(-a,d)};
            return {mul_down(b,c),-mul_down(-b,d)};
        }
        if(b<=0) return (-*this)*(-y);
        if(c>=0) return {mul_down(a,d),-mul_down(-b,d)};
        if(d<=0) return {mul_down(b,c),-mul_down(-a,c)};
        return {std::min(mul_down(a,d),mul_down(b,c)),
                -std::min(mul_down(-a,c),mul_down(-b,d))};
    }
    I operator/(I y)const{
        if(y.b<0) return (-*this)/(-y);
        assert(y.a>0);
        return {div_down(a,a<0?y.a:y.b),-div_down(-b,b<0?y.b:y.a)};
    }
    I operator/(int n)const{
        assert(n>0);
        return {a/n-(a%n<0), b/n+(b%n>0)};
    }
    I operator*(int n)const{
        return n<0?I(b*n,a*n):I(a*n,b*n);
    }
    I inflate(Z rad)const{assert(rad>=0);return {a-rad,b+rad};}
    I hull(I y)const{return {std::min(a,y.a),std::max(b,y.b)};}
    I lo()const{return {a,a};}
    I hi()const{return {b,b};}
    I mid()const{Z m=(a+b)/2;return {m,m};}
    Z abs()const{return std::max(b,-a);}
    Z rad()const{return (b-a+1)/2;}
    double approx()const{return double(a+b)/(2*double(S));}
};
inline I operator*(int n,I a){return a*n;}
inline I operator+(int n,I a){return I(n)+a;}
inline I operator-(int n,I a){return I(n)-a;}
inline I operator/(int n,I a){return I(n)/a;}
inline I absI(I t){return {std::max({Z(0),t.a,-t.b}), t.abs()};}
inline I square(I t){I a=absI(t); return a*a;}
inline I sym(I t){return {-t.abs(),t.abs()};}
inline I frac(int a,int b){return I(a)/b;}
inline I dec(int n){I t=1;while(n-->0)t=t/10;return t;}
inline std::ostream& operator<<(std::ostream& out,I y){
    return out<<'['<<double(y.a)/double(S)<<','<<double(y.b)/double(S)<<']';
}
inline Z parse(){
    std::string s; std::cin>>s;
    assert(std::cin && !s.empty());
    bool neg=s[0]=='-';Z r=0;
    for(size_t j=neg;j<s.size();j++){
        assert('0'<=s[j] && s[j]<='9');
        r=r*10+s[j]-'0';assert(r<lim);
    }
    return neg?-r:r;
}
inline I readI(){Z a=parse();return {a,parse()};}
inline I root(I t){
    assert(t.a>0);
    // The integer Newton map gives an upper bracket in one step.
    auto bracket=[](Z x){
        Z m=Z(std::sqrt(double(x)/double(S))*double(S));
        assert(m>0);
        Z u=(m+div_down(x,m)+2)/2;
        return I(div_down(x,u),u);
    };
    return {bracket(t.a).a,bracket(t.b).b};
}

inline I pi,alpha,nu,log2bound;
inline I series(I z,bool alternating){
    // 2^-80 scale. The last retained power is z^61, |z|<=1/3+1e-6.
    assert(z.abs()<S*334/1000);
    I x=square(z);
    if(alternating)x=-x;
    I p=frac(1,61);
    for(int i=59;i>=1;i-=2)p=frac(1,i)+x*p;
    return (z*p).inflate(1);
}
inline void init_constants(){
    pi=readI(); alpha=readI(); nu=readI();
    log2bound=2*series(frac(1,3),false);
}
inline I logI(I x){
    assert(x.a>0);
    int k=0;
    while(x.b<S){x=2*x;--k;}
    while(x.a>=2*S){x=x/2;++k;}
    // Evaluate separately if the argument straddles an unfavorable power of two.
    if(x.b>2*S || x.a<S/2 || x.b-x.a>S/2000) return logI(x.lo()).hull(logI(x.hi()))+k*log2bound;
    return 2*series((x-1)/(x+1),false)+k*log2bound;
}
inline I atanI(I x){
    if(x.abs()>=S*7/5) return (atanI(x.lo()/(root(1+square(x.lo()))+1))*2)
                                   .hull(atanI(x.hi()/(root(1+square(x.hi()))+1))*2);
    for(int k=1;;k*=2){
        if(x.abs()<=S/3)return k*series(x,true);
        x=x/(root(1+square(x))+1);
        assert(k<64);
    }
}
inline I expI(I t){
    if(t.b<-57*S)return I(0,1);
    if(t.b-t.a>S/4)return expI(t.lo()).hull(expI(t.hi()));
    int k=int(std::round(t.approx()/.6931471805599453));
    assert(k>=-84 && k<=22);
    I z=t-k*log2bound;
    assert(z.abs()<=S/2);
    I p=1;
    for(int j=22;j>=1;--j)p=1+(z*p)/j;
    p=p.inflate(1);
    while(k<0){p=p/2;++k;}
    while(k>0){p=2*p;--k;}
    return p;
}
inline array<I,2> sc(I x){
    // Reduce at the midpoint. Extend by the unit Lipschitz bound.
    const int k=int(std::round(x.approx()*.63661977236758134));
    I z=x.mid()-k*pi/2;
    assert(z.abs()<S);
    I f=1,g=1,zz=-square(z);
    for(int i=26;i>=2;i-=2){
        f=1+(zz*f)/(i*(i+1));
        g=1+(zz*g)/(i*(i-1));
    }
    I s=(z*f).inflate(x.rad()+1), c=g.inflate(x.rad()+1);
    switch((k%4+4)%4){
        case 0:return {s,c};
        case 1:return {c,-s};
        case 2:return {-s,-c};
        default:return {-c,s};
    }
}
template <int D> using Vec=array<I,D>;
using V2=Vec<2>;using V3=Vec<3>;
template <size_t N> inline array<I,N> operator+(array<I,N>a,array<I,N>b){
    for(size_t i=0;i<N;i++)a[i]=a[i]+b[i];return a;
}
template <size_t N> inline array<I,N> operator-(array<I,N>a,array<I,N>b){
    for(size_t i=0;i<N;i++)a[i]=a[i]-b[i];return a;
}
template <size_t N> inline array<I,N> operator*(I x,array<I,N>a){
    for(I& v:a)v=v*x;return a;
}
template <size_t N> inline I dot(array<I,N>a,array<I,N>b){
    I z;for(size_t i=0;i<N;i++)z=z+a[i]*b[i];return z;
}
template <size_t N> inline I norm2(array<I,N>a){
    I z;for(I x:a)z=z+square(x);return z;
}
template <size_t N> inline I norm(array<I,N>a){return root(norm2(a));}
inline V3 cross(V3 a,V3 b){
    return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
inline V3 unit(V3 a){return (1/norm(a))*a;}
inline V3 cyc(V3 a){return {a[2],a[0],a[1]};}
inline V3 midpoint(V3 x){for(I& v:x)v=v.mid();return x;}
inline I radius(V3 box){Z w=0;for(I x:box)w=std::max(w,x.rad());return 2*I(w,w);}
inline V3 solve(array<V3,3> M,V3 y){
    auto [a,b,c]=M;
    return (1/dot(a,cross(b,c)))*(y[0]*cross(b,c)+y[1]*cross(c,a)+y[2]*cross(a,b));
}
