// First-derivative enclosures on planar boxes in the *raw* chart formulas.
// We need a Jacobian bound on an entire neighborhood only to select a root.
#pragma once
#include "../robin/raw.hpp"

struct Divide {};
inline void enough(bool ok){if(!ok)throw Divide{};}
inline I clip(I x,I y){
    return {std::max(x.a,y.a),std::min(x.b,y.b)};
}
inline I magnitude(I x){return {x.abs(),x.abs()};}
struct C1{
    I h,p,q;
    C1(I w=0,I u=0,I v=0):h(w),p(u),q(v){}
    C1 operator+(C1 b)const{return {h+b.h,p+b.p,q+b.q};}
    C1 operator-(C1 b)const{return {h-b.h,p-b.p,q-b.q};}
    C1 operator*(C1 b)const{return {h*b.h,h*b.p+p*b.h,h*b.q+q*b.h};}
    C1 operator*(I b)const{return {h*b,p*b,q*b};}
    C1 compose(I a,I b)const{return {a,b*p,b*q};}
    C1 divide(C1 b)const{I z=h/b.h;return {z,(p-z*b.p)/b.h,(q-z*b.q)/b.h};}
    C1 exponential()const{I w=expI(h);return compose(w,w);}
    C1 angle()const{return compose(atanI(h),1/(1+square(h)));}
    C1 hull(C1 y)const{return {h.hull(y.h),p.hull(y.p),q.hull(y.q)};}
};
inline C1 operator*(I a,C1 b){return b*a;}


// T_n' is bounded by n^2 in the unit interval. Limit dependency growth
// before the rectangular polynomial is summed.
inline vector<V2> modes(I x,int n){
    enough(x.abs()<frac(11,10).a || n<=16);
    vector<V2> t(n+1);
    t[0]={1,0};t[1]={x,1};
    for(int j=2;j<=n;j++){
        int i=j/2,l=j-i;
        auto [a,u]=t[i];auto[b,v]=t[l];
        I val=2*a*b-t[j%2][0],d=2*(a*v+u*b)-t[j%2][1];
        if(x.abs()<=S){
            val=clip(val,sym(1));d=clip(d,sym(j*j));
        }
        t[j]={val,d};
    }
    return t;
}

inline C1 poly_box(const Polynomial& p,C1 x,C1 y){
    auto a=modes(x.h,p.ni),b=modes(y.h,p.nj);
    vector<V2> rows(a.size());
    for(auto [i,j,v]:p.terms)rows[i]=rows[i]+v*b[j];
    I h,u,v;
    for(size_t j=0;j<a.size();j++){
        h=h+rows[j][0]*a[j][0]; u=u+rows[j][0]*a[j][1]; v=v+rows[j][1]*a[j][0];
    }
    return {h,u*x.p+v*y.p,u*x.q+v*y.q};
}

// At the very small angular check points only first partials are
// needed. Evaluate the polar gradient with the radius factors last.
inline C1 polar_first(const Polar& W,I x,I y){
    assert(x.a>0);
    I rr=square(x)+square(y),l=logI(rr)/2,t=atanI(y/x);
    vector<V2> r(W.rad.size()),a(W.ang.size()),rows(r.size());
    auto power=[](I z){return array<I,5>{0,1,z,square(z),z*square(z)};};
    auto L=power(l),T=power(t);
    int i=0;
    for(auto [v,p,k]:W.rad){
        I ex=expI(v*l);
        r[i++]=ex*V2{L[p+1],v*L[p+1]+p*L[p]};
    }
    i=0;
    for(auto [v,p,k]:W.ang){
        auto [sn,cs]=sc(v*t);
        I f=k?sn:cs,g=k?cs:-sn;
        a[i++]=V2{f*T[p+1],v*g*T[p+1]+p*f*T[p]};
    }
    for(auto [i,j,v]:W.terms)rows[i]=rows[i]+v*a[j];
    I h,u,v;
    for(size_t i=0;i<r.size();i++){
        h=h+r[i][0]*rows[i][0];
        u=u+r[i][1]*rows[i][0];
        v=v+r[i][0]*rows[i][1];
    }
    return {h,(x*u-y*v)/rr,(y*u+x*v)/rr};
}

inline C1 corner_box(const Corner& c,I x,I y,int sign){
    I u=x-c.origin[0],v=sign*y-c.origin[1];
    I X=c.xu*u+c.xv*v,Y=c.yu*u+c.yv*v;
    double w=0;
    for(int j=0;j<14;j++)
        w=c.W.guess(X.approx()-c.ax.approx()*w,Y.approx()-c.ay.approx()*w);
    assert(std::abs(w)<1);
    Z m=Z(w*double(S)),r=4*(X.rad()+Y.rad())+dec(9).b;
    I z(m,m),tube=z.inflate(r).hull(I());
    enough((X-c.ax*tube).a>0);
    C1 j=polar_first(c.W,X-c.ax*tube,Y-c.ay*tube);
    I der=1+c.ax*j.p+c.ay*j.q;
    enough((der-1).abs()<S*9/10);
    I residual=polar_first(c.W,X.mid()-c.ax*z,Y.mid()-c.ay*z).h-z;
    I shift=(residual+j.p*I().inflate(X.rad())+j.q*I().inflate(Y.rad()))/der;
    enough(shift.abs()<r);
    I h=z+shift;
    auto k=polar_first(c.W,X-c.ax*h,Y-c.ay*h);
    I ratio=c.invn/(1+c.ax*k.p+c.ay*k.q);
    return {c.origin[2]+c.gu*u+c.gv*v+c.invn*h,
            c.gu+ratio*(c.xu*k.p+c.yu*k.q),
            sign*(c.gv+ratio*(c.xv*k.p+c.yv*k.q))};
}

inline C1 outer_box(const Face& f,C1 x,C1 y,int skip){
    C1 h=poly_box(f.poly[0],(x-f.um)*(1/f.ur),y*(1/f.vr));
    for(int j=0;j<3;j++){
        if(j!=skip)h=h+corner_box(f.m[j],x.h,y.h,1);
        if(j!=0)h=h+I(f.id?-1:1)*corner_box(f.m[j],x.h,y.h,-1);
    }
    return h;
}

inline C1 cutoff(C1 l,I left,I right){
    I t=clip((l.h-left)/(right-left),I(0,S));
    auto step=[](I t){
        return square(square(t))*t*(126+t*(-420+t*(540+t*(-315+70*t))));
    };
    I c=step(t.lo()).hull(step(t.hi()));
    I y=clip(t*(1-t),I(0,S/4));
    I d=630*square(square(y))/(right-left);
    return l.compose(c,d);
}

inline C1 ring_box(const Face& f,C1 u,C1 v,int i,int k,C1 l){
    const auto& m=f.m[i];
    C1 base=corner_box(m,u.h,v.h,1),one(I(1)),ramp,pref=one,w;
    if(!k)return base;
    C1 x=u-m.origin[0],y=v-m.origin[1];
    if(!i){
        C1 r=l.exponential();
        if(f.id){
            pref=y.divide(r)*(1/f.c0); w=I(2)*pref*pref-one;
        }else w=(x.divide(r)-f.c0)*(2/(1-f.c0))-one;
    }else{
        C1 p=f.ca[i]*x-f.sa[i]*y,q=f.sa[i]*x+f.ca[i]*y;
        enough(p.h.a>0);
        w=q.divide(p).angle()*(1/f.th[i]);
    }
    if(k%2)ramp=cutoff(l,f.knots[k-1],f.knots[k]);
    if(k==7)base=base+ramp*outer_box(f,u,v,i);
    for(int j=0;j<3;j++)if(2*j+1<=k && k<=2*j+3){
        I a=f.knots[2*j],b=f.knots[2*j+3],c=(a+b)/2;
        C1 s=(l-c)*(2/(b-a));
        s.h=clip(s.h,sym(1));
        C1 weight=(I(8)*(l-c)+C1(frac(11,4)*c)).exponential()*pref;
        if(k%2)weight=weight*(k==2*j+1?ramp:one-ramp);
        base=base+weight*poly_box(f.poly[1+3*i+j],s,w);
    }
    return base;
}

inline C1 gradient(const Face& f,I x,I y){
    C1 u(x,1,0),v(y,0,1),result;
    int seen=0;
    for(int i=0;i<3;i++){
        I a=x-f.m[i].origin[0],b=y-f.m[i].origin[1];
        I r2=square(a)+square(b);
        enough(r2.a>0);
        C1 l(logI(r2)/2,a/r2,b/r2);
        if(l.h.a>f.knots[7].b)continue;
        assert(!seen);
        for(int k=0;k<=8;k++){
            if(k && l.h.b<f.knots[k-1].a)continue;
            if(k<8 && l.h.a>f.knots[k].b)continue;
            C1 z=k==8?outer_box(f,u,v,-1):ring_box(f,u,v,i,k,l);
            result=seen?result.hull(z):z;seen++;
        }
    }
    return seen?result:outer_box(f,u,v,-1);
}
