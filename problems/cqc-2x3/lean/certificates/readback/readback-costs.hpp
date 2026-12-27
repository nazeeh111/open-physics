// Arithmetic in a second evaluator of directional subdivisions.
// The proof of soundness applies to the Lean implementation only.
#pragma once
#include "readback.hpp"
#include <istream>
#include <vector>

namespace readback {
template<typename T> struct Cost {
    T k,d,w,slope;
};
template<typename T> Cost<T> terms(T x,T y,int count) {
    T c=T::frac(79,100),p=T::point(unit),q=p,u=p,v=p,sum=x+y,f;
    Cost<T> a;
    for(int i=0;i<count;i++) {
        T den=T::frac(1,2*i+3);
        a.k=a.k+((p+q)*T::frac(1,i+2)-c*v)*den;
        a.d=a.d+(q-c*v)*den;
        a.w=a.w+(p-c*T::frac(i+1,1)*v)*den;
        a.slope=a.slope+f*den;
        f=sum*f+p;
        u=x*u; v=y*v;
        p=sum*p+v; q=sum*q+u;
    }
    return a;
}
struct Changes {
    J f,g,m,n;
};
inline Changes slopes(J x,J y,J b,int count) {
    Changes a;
    J u=one,v=one,p=one,q=one,x1,x2,r,da,db;
    const J z=b+y;
    for(int i=0;i<count;i++) {
        J d=J::frac(1,2*i+3),h=r*J::frac(1,i+2);
        a.f=a.f+h*d;
        a.g=a.g+(h-discount*x2)*d;
        a.m=a.m+da*d;
        a.n=a.n+(db-discount*integer(i+1)*x1)*d;
        x1=b*x1+u;
        x2=b*x2+integer(i+1)*u;
        r=z*r+integer(i+2)*q+x2;
        da=z*da+p;
        db=z*db+q+x1;
        u=x*u; v=y*v;
        p=(x+y)*p+v; q=(x+y)*q+u;
    }
    return a;
}
inline Cost<J> enclosure(J s,J t,Z radius,int count,bool tighter=false) {
    require(0<=radius && radius<unit,"radius");
    I e=power(radius,count).over(unit-radius);
    auto a=terms(s,t,count);
    I fine=tighter ? e*I::frac(2,2*count+3) : e;
    a.k=a.k.widen(fine);
    a.w=a.w.widen(s.range().a>=unit/2?fine:e);
    a.d=a.d.widen(tighter?e*I::frac(1,2):e);
    return a;
}
using Patch=std::array<I,4>;
inline J bilinear(J x,J y,const Patch& p) {
    return J(p[0])+x*J(p[2]-p[0])+y*J(p[1]-p[0])+(x*y)*J(p[3]-p[1]-(p[2]-p[0]));
}
inline J affine(Z a,Z b,J x) {
    return J::frac(a,100000000)+x*J::frac(exact(Wide(b)-a),100000000);
}

struct Data {
    Z x0,x1,z0,z1;
    std::vector<Patch> coeff;
    std::array<Patch,2> pieces;
    void load(std::istream& in) {
        int width;
        require(bool(in>>x0>>x1>>z0>>z1>>width),"header");
        require(0<=x0 && x0<x1 && 0<z0 && z0<z1 && x1<100000000 && z1<100000000 &&
            x1*x1+z1*z1<10000000000000000LL,"rectangle");
        require(width==24 || width==47 || width==54,"input width");
        coeff.resize(width);
        for(auto& row:coeff)for(I& i:row){
            Z a;require(bool(in>>a),"coefficient");
            i=I::frac(a,100000000000LL);
        }
        if(width==47)for(auto& row:pieces)for(I& i:row){
            Z a,b;require(bool(in>>a>>b),"moment");
            i=I(a,b);
        }
    }
};
struct Frame {
    J x,z,h,q,offset,A,B,C,s,t;
    Cost<J> costs;
    bool forced;
    Z radius;
    Z scale=0;
    Frame(const Data& input,bool back,I l,I r,int count,bool tighter) {
        J a=J::var(l,1),b=J::var(r,2);
        auto at=[&](int k){return bilinear(a,b,input.coeff.at(k));};
        x=affine(input.x0,input.x1,a);
        z=affine(input.z0,input.z1,b);
        if(back)std::swap(x,z);
        s=sq(x); t=sq(z);radius=(s+t).range().b;
        costs=enclosure(s,t,radius,count,tighter);
        forced=input.coeff.size()!=54;
        if(!forced){
            int k=back?30:6;
            h=t*(back?two-at(0):at(0));
            q=z*at(k+18);
            offset=x*(h*costs.w+q)-z*at(k+17);
            A=at(k+21);B=at(k+22);C=at(k+23);
        }else if(back){
            bool tail=input.coeff.size()==24;
            int k=tail?20:43;
            h=tail?one:two-at(0);q=at(k);
            A=at(k+1);B=at(k+2);C=at(k+3);
        }else{
            require(input.coeff.size()==47,"tail forward");
            J left=bilinear(a,b,input.pieces[0]),right=bilinear(a,b,input.pieces[1]);
            J m=one-t;
            J c=(at(20)+two*at(8)*J::frac(1,3))*discount*J::frac(1,2);
            q=z*(m*c-((one-z)*left+(one+z)*right));
            h=m*(t*at(0));A=m*at(41);B=m*(discount*at(38));
        }
    }
    void amplify(Z k) {
        require(scale==0 && k>0,"scale");
        scale=k;
        J a=integer(k);
        h=a*h;q=a*q;offset=a*offset;
    }
    J pi(J a) const {
        J v=A+B*a+C*sq(a);
        return scale?integer(scale)*v:v;
    }
    J head(J u) const {return h*x*costs.w+q*(u-x);}
    J target(J u) const {return u*head(u)-offset*(u-x);}
    J rhs(J u) const {
        J a=u-x;
        return two*target(u)-h*s*costs.k-two*h*x*costs.d*a-sq(a)*pi(a);
    }
    bool elementary(J u) const {
        J b=z*rhs(u),a=two*target(u);
        return (b-a).positive() && (b+a).positive();
    }
    bool rim(I i,J u) const {
        Z edge=I::frac(49,50).b;
        if(!forced || h.range().a<unit || h.range().b>unit ||
           s.range().a<edge || (i*i).a<edge)return false;
        J k=costs.k,b=x*k,g=b+q*(u-x);
        J r=s*(sq(k)*(two*q-pi(u-x))-k*sq(q))+(costs.d-k)*(sq(g)+two*x*q*(g+b));
        J j=q*(g+b)-x*sq(k);
        return r.positive() && (r*sq(g)-s*(costs.w-k)*sq(j)).positive();
    }
    bool around(char flag,J u,Z a,int count,int next,Z m) const {
        J w=sq(u);
        if(a>=unit || radius>a || (w+t).range().b>a)return false;
        auto d=slopes(s,t,w,count);
        auto c=enclosure(w,t,a,count);
        J L=h*(costs.d+sq(u+x)*d.f)-pi(u-x);
        J f=h*(c.w+x*(u+x)*d.m.widen(slope_tail(a,count)))-q;
        J g=u*f+offset;
        auto enough=[&](J v){
            if(!L.positive())return false;
            return forced?(L*(h*v)-sq(f)).positive():(L*(h*w*v)-sq(g)).positive();
        };
        if(flag=='N')return enough(c.w);
        J k=J::point(m);
        if(flag=='G'){
            if(m<0 || m>unit)return false;
            auto v=enclosure(w,t*sq(k),a,count);
            return (target(u)-h*w*k*v.w).positive() &&
                enough(c.w+sq(one+k)*(c.w-c.k));
        }
        require(flag=='M',"contact method");
        J y=k*(u-x),b=t*sq(one+y);
        if((w+b).range().b>a)return false;
        auto slope=slopes(t,w,b,next);
        auto v=enclosure(w,b,a,next);
        J y2=two+y,H=h*w;
        J value=L+two*k*g+H*sq(k)*(c.w+t*sq(y2)*slope.g);
        J load=g+H*k*(v.w+t*y2*slope.n.widen(slope_tail(a,next)));
        return value.positive() && (value*(H*v.w)-sq(load)).positive();
    }
};
} // namespace readback
