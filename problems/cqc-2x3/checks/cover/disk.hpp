// Supporting a mixed entropy function throughout the disk.
#pragma once
#include "interval.hpp"
namespace support {
Z seen=0;
struct KDW{J k,d,w;};
inline int terms(R a) {
    must(a.l>=0&&a.r<unit,"evaluation outside disk");
    if(a.r==0)return 6;
    double r=value(a.r);
    // This suggests a number of terms. Every actual tail is enclosed.
    double n=ceil((-17.+2.*log1p(-r))/log(r));
    must(isfinite(n)&&n>=0,"truncation proposal");
    return int(clamp(n,8.,6000.));
}
// Fast evaluation near the upper end of the first coordinate.
// Only rational expressions participate in any acceptance test.
namespace hi {
R logodd(R y){
    must(y.mag()<=unit/2,"log reduced argument");
    R t=y*y,b;
    for(int i=22;i>=0;i--)b=b*t+rat(1,2*i+1);
    R err=ipow(pt(t.mag()),23)/(one-pt(t.mag()));
    return 2*y*(b+sym(err.r));
}
R H(R s){
    // Called at fixed dyadic arguments. Enclose sqrt by integer squares.
    must(s.l>=unit/4&&s.r<unit,"radial H domain");
    Z a=0,b=unit;
    for(Z step=unit/2;step;step>>=1){
        if(W(a+step)*(a+step)<=W(unit)*s.l)a+=step;
        if(W(b-step)*(b-step)>=W(unit)*s.r)b-=step;
    }
    must(W(a)*a<=W(unit)*s.l&&W(b)*b>=W(unit)*s.r,"root bounds");
    R p(a,b);
    R u=one+p,v=one-p;
    must(v.l>0,"unit argument");
    int l=0;
    while(2*v.r<u.l){v=v*2;l++;}
    static const R ln2=logodd(rat(1,3));
    return (logodd((u-v)/(u+v))+ln2*l)/(2*p);
}
R H1(R a){return (one/(one-a)-H(a))/(2*a);}
R H2(R a){return ((one/(one-a))/(one-a)-3*H1(a))/(4*a);}
J radial(const J& s){
    R y=pt(s.a),delta=one-y;
    must(y.l>unit/2&&delta.l>0,"expansion base");
    J v=(s-y)/delta;
    R r=pt(v.range().mag());
    must(r.r<unit*3/4,"expansion ratio");
    int n=terms(r);
    R h=H(y),m=h;J sum(h),v0=1;
    for(int j=1;j<n;j++){
        m=(one-(2*j-1)*delta*m)/(y*(2*j));
        v0=v0*v;
        sum=sum+m*v0;
    }
    R err=h*ipow(r,n)/(one-r);
    sum.rem=sum.rem+sym(err.r);
    return sum;
}
KDW tablehi(J s,J t){
    // m_j=(1-s)^j int_0^1 q^(2j)/(1-s q^2)^(j+1) dq.
    // Assemble positive parts before subtracting the low argument.
    J d=J(1)-s,y=t/d;
    J m=radial(s),e=m-J(1),g=e,ds,ht,hp;
    R r=pt(y.range().mag()),H0=pt(m.range().mag()),rt=pt(t.range().mag());
    must(r.r<unit*9/10&&rt.r<unit&&s.range().l>0&&s.range().r<unit,"radial ratio");
    int n=terms(r);
    J f=1,b=1;
    for(int j=1;j<=n;j++){
        m=(J(1)-(2*j-1)*d*m)/(s*(2*j));
        ds=ds+f*m;
        f=f*y;
        R h=rat(1,2*j+1);
        ht=ht+b*h;hp=hp+b*(h*j);b=b*t;
        J a=m*f-b*h;
        e=e+a;g=g+a/(j+1);
    }
    auto exc=[&](J& a,R h){a.rem=a.rem+R(0,h.r);};
    // The difference tail before the c terms is positive since
    // R_j(s) >= R_j(0) = 1/(2j+1).
    R err=ipow(r,n)*H0/(one-r),small=ipow(rt,n)/(one-rt);
    exc(e,err*r);exc(g,err*r);exc(ds,err);exc(ht,small);exc(hp,small);
    return {g/s-c*ht,ds/d-c*ht,e/s-c*hp};
}
}
inline KDW table(J s,J t){
    if(s.range().l>unit*65/100 && (s+t).range().r>unit*82/100)return hi::tablehi(s,t);
    R a=pt((s+t).range().mag());
    int n=terms(a); J k,d,w,S=1,T=1,p=1,q=1,b=2;
    for(int j=1;j<=n;j++){
        R m=rat(1,2*j+1);
        w=w+(p-T*(c*j))*m;
        d=d+(q-T*c)*m;
        k=k+(b/(j+1)-T*c)*m;
        if(j<n){
           S=S*s;T=T*t;
           p=(s+t)*p+T;q=(s+t)*q+S;
           b=(s+t)*b+S+T;
        }
    }
    R err=ipow(a,n)/(one-a);
    R added(0,err.r);
    k.rem=k.rem+added;d.rem=d.rem+added;w.rem=w.rem+added;
    return {k,d,w};
}
struct Model{
    J x,z,h,q,p2,p3,p4,mismatch,s,t;
    KDW c0;
    bool forced;
    Model(J x0,J z0,J w,J r,J b,J d,J e):x(x0),z(z0),h(w),q(r),p2(b),p3(d),p4(e),s(sq(x0)),t(sq(z0)),
        c0(table(s,t)),forced(true){must(h.range().l>0,"weight");}
    void free_linear(J d){mismatch=x*(h*c0.w+q)-d;forced=false;}
    J poly(J a)const{return p2+a*(p3+a*p4);}
};
// A tangent with center y0=1+lambda*(u-X).  The differences
// in this test are series evaluations that never divide by u-X.
bool moving(const Model& v,J u,J w,J a,J L,J M,J W0,J target){
    R wi=w.range();
    if(wi.l<=unit/50000)return false;
    J grad=u*M+v.mismatch;
    double m=cv(v.h)*cv(w),G=cv(grad),q=cv(a),t0=cv(v.t);
    if(m<1.e-8 || cv(W0)<=0)return false;
    double init=0.;
    if(abs(q)>.000001){
        double left=0,right=min(sqrt(.99999*max(0.,1.-cv(w))/max(t0,1.e-12)),20.);
        auto W=[&](double y){
            double t=t0*y*y,p=0,r=0,d=1;
            for(int j=1;j<=250;j++){
                p=(cv(w)+t)*p+d;
                r+=(p-.79*j*d)/(2*j+1);
                d*=t;
            }
            return r;
        };
        for(int j=0;j<26;j++){
            double mid=(left+right)*.5;
            if(m*mid*W(mid)<=abs(cv(target)))left=mid;else right=mid;
        }
        init=((cv(target)<0?-left:left)-1)/q;
    }else{
        double p=1,T=1,D=0,pd=0,wt=0.;
        for(int j=1;j<=250;j++){
            wt+=(D-.79*j*pd)/(2*j+1);
            pd=t0*pd+T;
            D=(cv(w)+t0)*D+p+pd;
            T*=t0;p=(cv(w)+t0)*p+T;
        }
        init=-G/(m*max(cv(W0)+2*t0*wt,1.e-10));
    }
    if(!isfinite(init)||abs(init)>55.)return false;
    R ell=ratd(init,30);
    J y0=J(1)+a*ell,t=v.t,t2=t*sq(y0);
    R mx=pt(max((w+t).range().mag(),(w+t2).range().mag()));
    if(mx.r>=unit*97/100)return false;
    int n=terms(mx);
    // W1 encloses W(w,t*y0^2). H2 is the lower second difference
    // of psi and diff is the first difference of its derivative.
    J p=1,T=1,q2=1,S=1,W1,b=0,g=0,H=0,d=0,H2=0,diff=0;
    for(int j=1;j<=n;j++){
        R f=rat(1,2*j+1);
        W1=W1+(q2-S*(c*j))*f;
        H2=H2+(H/(j+1)-c*g)*f;
        diff=diff+(d-b*(c*j))*f;
        if(j<n){
            b=t2*b+T;
            g=t2*g+j*T;
            H=(w+t2)*H+(j+1)*p+g;
            d=(w+t2)*d+p+b;
            T=T*t;S=S*t2;
            p=(w+t)*p+T;q2=(w+t2)*q2+S;
        }
    }
    R r=ipow(mx,n)/(one-mx),err=ipow(mx,n-1)*(R(n)+one/(one-mx))/(one-mx);
    W1.rem=W1.rem+R(0,r.r);diff.rem=diff.rem+R(0,err.r);
    J m0=v.h*w,rate=t*(J(1)+y0);
    J B=L+grad*(2*ell)+m0*(ell*ell)*(W0+rate*(J(1)+y0)*H2);
    J d1=grad+m0*ell*(W1+rate*diff);
    return B.range().l>=0&&(W1.range().l>0)&&
          (B*m0*W1-sq(d1)).range().l>=0;
}
// Contact test, including the second differences of s k and t k.
bool near(const Model& v,R I){
    J y=J::var(I,2),a=y-v.x,w=sq(y),s=v.s,t=v.t;
    R mx=pt(max((s+t).range().mag(),(w+t).range().mag()));
    if(mx.r>=unit*97/100)return false;
    int n=terms(mx);
    J S=1,T=1,p=1,q=1,r=1,dd,ff,g=1,W_,D_,F_;
    J polynomial=2,k,Tw=1;
    for(int j=1;j<=n;j++){
        R inv=rat(1,2*j+1);
        W_=W_+(r-T*(c*j))*inv;
        D_=D_+dd*inv;
        F_=F_+ff*(inv/(j+1));
        k=k+(polynomial/(j+1)-T*c)*inv;
        if(j<n){
            ff=(w+t)*ff+(j+1)*q+g;
            dd=(w+t)*dd+p;
            S=S*s;T=T*t;
            g=w*g+(j+1)*S;
            q=(s+t)*q+S;p=(s+t)*p+T;r=(w+t)*r+T;
            Tw=Tw*w;polynomial=(w+t)*polynomial+T+Tw;
        }
    }
    // The divided difference of W is bounded by the derivative of
    // sum_{j>n} u^(j-1), at u=max(w,s)+t.
    R tail=ipow(mx,n)/(one-mx),err=ipow(mx,n-1)*(R(n)+one/(one-mx))/(one-mx);
    W_.rem=W_.rem+R(0,tail.r);
    D_.rem=D_.rem+R(0,err.r);
    // F_ has positive coefficients. Its downward truncation suffices.
    J L=v.h*(v.c0.d+sq(y+v.x)*F_)-v.poly(a);
    if(L.range().l<0)return false;
    J M=v.h*(W_+v.x*(y+v.x)*D_)-v.q;
    J K=v.h*W_;
    auto sufficient=[&](J b){
        J rhs=v.forced?M:y*M+v.mismatch;
        J lhs=v.forced?b:w*b;
        return lhs.range().l>=0&&(lhs*L-sq(rhs)).range().l>=0;
    };
    if(sufficient(K))return true;
    J target=y*(v.h*v.x*v.c0.w+v.q*a)-v.mismatch*a;
    if((a.range().mag()<unit/20 || I.r-I.l<unit/100)&&moving(v,y,w,a,L,M,W_,target))return true;
    if(target.range().l<0)return false;
    k.rem=k.rem+R(0,tail.r);
    J add=v.h*(W_-k);
    if(sufficient(K+add))return true;
    for(R ratio:{rat(19,20),rat(4,5),rat(9,20)}) {
        // Phi_v(y,ratio*z) <= the required linear coefficient.
        if((target-w*v.h*W_*ratio).range().l<0)continue;
        if(sufficient(K+add*ipow(one+ratio,2)))return true;
    }
    // At a minimizer with |v|/z>=r, the second divided difference
    // of t*k(w,t) is bounded by its value at (r^2*t,t,t).
    // Guess a lower bound r. Every use of it is separately checked.
    double av=cv(w),at=cv(t),a0=0,hi=1.;
    if(av<=0.||av+at>1.01)return false;
    for(int i=0;i<21;i++){
        double m=(a0+hi)/2.,T2=m*m*at,p0=0.,t0=1.,r0=0.;
        for(int j=1;j<=n;j++){
            p0=(av+T2)*p0+t0;
            r0+=(p0-.79*j*t0)/(2*j+1);
            t0*=T2;
        }
        if(m*av*cv(v.h)*r0<=cv(target))a0=m;else hi=m;
    }
    if(a0<.02)return false;
    for(double cut:{.002,.022,.12,.32}){
        R ratio=ratd(max(.0,a0-cut));
        if(ratio.l<=0||ratio.r>unit)continue;
        J t2=t*ratio*ratio,P=1,T=1,Q=1,S=1,W2,g=0,H=0,acc=0;
        for(int j=1;j<=n;j++){
            R d=rat(1,2*j+1);
            W2=W2+(Q-S*(c*j))*d;
            acc=acc+(H/(j+1)-c*g)*d;
            if(j<n){
                g=t2*g+j*T;
                H=(w+t2)*H+(j+1)*P+g;
                T=T*t;S=S*t2;
                P=(w+t)*P+T;Q=(w+t2)*Q+S;
            }
        }
        W2.rem=W2.rem+R(0,tail.r);
        if((target-w*v.h*W2*ratio).range().l<0)continue;
        if(sufficient(K+v.h*t*acc*ipow(one+ratio,2)))return true;
        return false;
    }
    return false;
}
struct Jet {J W,dW,B;};
Jet tang(J X,J T,int n){
    J p=1,S=1,t=1,b=2,f,d,g,ds;
    for(int j=1;j<=n;j++){
        R inv=rat(1,2*j+1);
        J r=p-t*(c*j);
        f=f+r*inv;d=d+ds*inv;
        g=g+(r-(b/(j+1)-t*c))*inv;
        if(j<n){
           ds=(X+T)*ds+p;
           S=S*X;t=t*T;
           p=(X+T)*p+t;b=(X+T)*b+S+t;
        }
    }
    return {f,d,g};
}
double wguess(double u,double t,int n){
    double p=0.,r=0.,t0=1.;
    for(int j=1;j<=n;j++){
        p=p*(u+t)+t0;
        r+=(p-.79*j*t0)/(2*j+1);
        t0*=t;
    }
    return r;
}
struct RJet {R W,dW,B;};
// Compute at one fixed absolute second argument. The choice can be dyadic.
RJet absv(R X,R T,int n){
    R p=1,S=1,t=1,b=2,f,d,g,ds;
    for(int j=1;j<=n;j++){
        R inv=rat(1,2*j+1);
        R r=p-t*(c*j);
        f=f+r*inv;d=d+ds*inv;
        g=g+(r-(b/(j+1)-t*c))*inv;
        if(j<n){
           ds=(X+T)*ds+p;
           S=S*X;t=t*T;
           p=(X+T)*p+t;b=(X+T)*b+S+t;
        }
    }
    return {f,d,g};
}
bool support_absolute(const Model& v,int n,J w,J head,J target,J rhs,R low,R high,R w0,double b,double m,double tg){
    if(v.z.range().l<rat(1,60).l)return false;
    double lo=0.,hi=sqrt(max(0.,1.-b*b));
    double zz=cv(v.z);
    for(int k=0;k<21;k++){
        double r=(lo+hi)*.5;
        if(m*b*b*r*wguess(b*b,r*r,n)<=tg*zz)lo=r;
        else hi=r;
    }
    for(R t0:{ratd(lo*lo,32),R(0)}){
        if(t0.l<0)continue;
        if((high+t0).r>(n>75?rat(104,100).l:rat(11,10).l))continue;
        auto A=absv(w0,t0,n);
        J W0=A.W+(w-w0)*A.dW;
        if(W0.range().l<=0)continue;
        J pnl;
        if(!t0.zero()){
            R B0=absv(low,t0,n).B,B1=absv(high,t0,n).B;
            pnl=w*t0*v.h*(B0+((w-low)/(high-low))*(B1-B0));
        }
        J V=rhs*v.t-pnl;
        if(V.range().l<0)continue;
        J G=v.h*W0;
        J T=target*v.z;
        J risk=v.forced?G*V-sq(head*v.z):G*w*V-sq(T);
        if(risk.range().l>=0)return true;
        J L=w*G;
        if((V-2*T).range().l>=0&&(V+2*T).range().l>=0)return true;
        if(((T-L).range().l>=0&&(V+L-2*T).range().l>=0)||
           ((-T-L).range().l>=0&&(V+L+2*T).range().l>=0))return true;
        if((sq(V)-4*sq(T)*(J(1)-w)).range().l>=0)return true;
        double rate=abs(cv(T))/sqrt(max(1.e-9,1-b*b))-cv(L);
        if(rate>0.&&rate<1000.){
            R mu=ratd(rate,36);
            if(mu.l<0)continue;
            J Z=V-mu*(J(1)-w);
            if(Z.range().l>=0&&((L+mu)*Z-sq(T)).range().l>=0)return true;
        }
    }
    return false;
}
// Global vertical minorant, using n positive-series terms.
bool far(const Model& v,R I,int n){
    J y=J::var(I,2),a=y-v.x,w=sq(y);
    J head=v.h*v.x*v.c0.w+v.q*a;
    J target=y*head-v.mismatch*a;
    J rhs=2*target-v.h*v.s*v.c0.k-2*v.h*v.x*v.c0.d*a-sq(a)*v.poly(a);
    if(rhs.range().l<0)return false;
    R center=pt(mid(I)),w0=center*center;
    R l=pt(min(abs(I.l),abs(I.r))),r=pt(I.mag());
    must(I.l>=0||I.r<=0,"crossing interval");
    R low=l*l,high=r*r;
    if((high-low).l<=0)return false;
    double b=value(mid(center));
    double m=cv(v.h),t=cv(v.t),tg=abs(cv(target));
    if(m<=0||b==0)return false;
    if(v.z.range().l>=rat(1,60).l){
        return support_absolute(v,n,w,head,target,rhs,low,high,w0,b,m,tg);
    }
    for(int j=0;j<2;j++){
        double a0=0.,hi=0.;
        if(!j){
            hi=min(6.,sqrt(max(0.,1.10-b*b)/max(t,1.e-12)));
            for(int i=0;i<23;i++){
                double h=.5*(a0+hi);
                if(m*b*b*h*wguess(b*b,t*h*h,n)<=tg)a0=h;else hi=h;
            }
        }
        R y0=ratd(a0*a0);
        if(y0.l<0)continue;
        J t0=v.t*y0;
        if((high+t0.range()).r>rat(117,100).l)continue;
        auto A=tang(w0,t0,n);
        J W0=A.W+(w-w0)*A.dW;
        if(W0.range().l<=0)continue;
        J pnl;
        if(!y0.zero()){
            J B0=tang(low,t0,n).B,B1=tang(high,t0,n).B;
            pnl=w*y0*v.h*(B0+(w-low)/(high-low)*(B1-B0));
        }
        J V=rhs-pnl;
        if(V.range().l<0)continue;
        J D=v.forced?v.h*W0*V-sq(head):v.h*W0*w*V-sq(target);
        if(D.range().l>=0)return true;
        R upper=pt(target.range().mag());
        if((V.range()*v.z.range()-2*upper).l>=0)return true;
        if((V.range()*v.z.range()).l>=0&&
           (sq(V*v.z)-4*sq(target)*(J(1)-w)).range().l>=0)return true;
    }
    return false;
}
// Reciprocal concavity on s >= .98.
// b = X k + q*(u-X), so the (u-X)^2 penalty contains no
// divided differences at a moving contact.
bool cap(const Model& v,R I){
    if(!v.forced||v.s.range().l<rat(98,100).r||(I*I).l<rat(98,100).r)return false;
    if(!(v.h-J(1)).range().zero())return false;
    J u=J::var(I,2),a=u-v.x,m=v.c0.k,D=v.c0.d,W=v.c0.w;
    J b0=v.x*m,b=b0+v.q*a,div=sq(m);
    J L=2*v.q-sq(v.q)/m+(D-m)/(v.s*div)*(sq(b)+2*v.x*v.q*(b+b0))-v.poly(a);
    J V=-v.x+v.q*(b+b0)/div;
    return L.range().l>=0&&(L*sq(b)/div-(W-m)*sq(V)).range().l>=0;
}
bool highzero(const Model& v,R I) {
    if(!v.forced||(I*I).l<unit/2)return false;
    J u=J::var(I,2),a=u-v.x;
    J head=v.h*v.x*v.c0.w+v.q*a;
    J rhs=2*u*head-v.h*v.s*v.c0.k-2*v.h*v.x*v.c0.d*a-sq(a)*v.poly(a);
    if(rhs.range().l<=0)return false;
    R w=pt((I*I).l);
    R k=(hi::H(w)-one)/w-c/3;
    return (v.h*k*rhs-sq(head)).range().l>=0;
}
R Wbound(R w,R t){
    R Ht,Hd,A=1;
    for(int i=1;i<=26;i++){
        R m=rat(1,2*i+1);
        Hd=Hd+A*(m*i);A=A*t;Ht=Ht+A*m;
    }
    R err=ipow(pt(t.mag()),26)/(one-t);
    R upper(0,err.r);
    return (hi::H(w+t)-one-Ht-upper)/w-c*(Hd+upper);
}
bool highnear(const Model& v,R I){
    if(!v.forced||I.l<=0)return false;
    R w=I*I,s=v.s.range(),t=v.t.range();
    t=positive_part(t);
    if(w.l<unit/2 || s.l<unit/2 || max(w.r,s.r)+t.r>=unit-(unit>>14))return false;
    R sm=pt(s.l),wm=pt(w.l),tm=pt(t.l);
    R sh=pt(s.r),wh=pt(w.r),th=pt(t.r);
    R l=pt(min(s.l,w.l))+tm/2;
    R low=hi::H2(pt(min(l.l,unit*9988/10000)));
    if(abs(wm.l-sm.l)>unit/50000){
        R h=wm-sm,a=sm+tm/2,b=wm+tm/2;
        R f=(hi::H(b)-hi::H(a)-h*hi::H1(a))/(h*h);
        low=pt(max(low.l,f.l));
    }
    // W(w,t) increases with w,t. W[w,s] is also increasing.
    R b=pt(max(s.r,w.r)),a=pt(min(s.r,w.r));
    R up=hi::H1(b+th);
    if((b-a).l>unit/50000)up=pt(min(up.r,((hi::H(b+th)-hi::H(a+th))/(b-a)).r));
    up=(up-Wbound(a,th)-c/3)/b;
    R lo=Wbound(wm,tm),hi=Wbound(wh,th);
    R ww(lo.l,hi.r);
    R X=v.x.range(),y=X+I;
    R f=v.h.range(),d=one-sh;
    R L=f*(d*d*v.c0.d.range()+y*y*(d*(d*low)))-d*d*v.poly(J::var(I,2)-v.x).range();
    R m=f*(d*ww+(d*X)*y*R(0,up.r))-d*v.q.range();
    if(L.l<=0)return false;
    if((f*lo*L-m*m).l>=0)return true;
    J u=J::var(I,2);
    R tg=(u*(v.h*v.x*v.c0.w+v.q*(u-v.x))).range();
    if(tg.l<0||f.l<=0)return false;
    R rm=pt(min(unit,(tg/(w*f*ww)).l));
    R dl=one-tm;
    R add=tm*((hi::H1(wm+tm*2/3)-one/(3*dl*dl))/(2*wm)-c/(5*dl*dl));
    return (f*(lo+positive_part(add)*ipow(one+rm,2))*L-m*m).l>=0;
}
bool hightangent(const Model& v,R I){
    if(!v.forced||(I*I).l<unit*63/100||(I*I).r>=unit)return false;
    J u=J::var(I,2),w=sq(u),a=u-v.x;
    J head=v.h*v.x*v.c0.w+v.q*a;
    J rhs=2*u*head-v.h*v.s*v.c0.k-2*v.h*v.x*v.c0.d*a-sq(a)*v.poly(a);
    if(rhs.range().l<=0)return false;
    if(w.range().r>=unit)return false;
    double b=cv(w),m=cv(v.h),t=cv(v.t),tg=abs(cv(u*head));
    if(t<0||b<=0||b>=1||m<=0)return false;
    auto rad=[](double s){return s<1e-8?1.+s/3.:atanh(sqrt(s))/sqrt(s);};
    double hh=t>1.e-6?(1./(1.-t)-rad(t))/(2*t):1./3.+.4*t;
    double l=0.,h=min(5.,sqrt(.999*(1-b)/max(1.e-15,t)));
    for(int j=0;j<24;j++){
        double r=(l+h)*.5,y=t*r*r;
        hh=y>1.e-6?(1./(1.-y)-rad(y))/(2*y):1./3.+.4*y;
        if(m*r*((rad(b+y)-rad(y))-b*.79*hh)<tg)l=r;else h=r;
    }
    for(R lam:{ratd(l*l),ratd(min(l*l,.76*(1.-value(w.range().r))/max(1.e-15,value(v.t.range().r))))}){
        if(lam.l<=0||lam.r>unit*30)continue;
        J t2=v.t*lam;
        if(pt(t2.range().mag()).r>((one-w.range())*rat(82,100)).l)continue;
        auto c=hi::tablehi(w,t2);
        J V=rhs-v.h*w*lam*(c.w-c.k);
        if(c.w.range().l>0&&V.range().l>=0&&(V*v.h*c.w-sq(head)).range().l>=0)return true;
    }
    return false;
}
bool check(const Model& m,R I,int depth=0,int limit=16,bool verbose=false){
    ++seen;
    auto diff=I-m.x.range();
    if(m.forced&&m.s.range().l>unit*65/100&&(m.s+m.t).range().r>unit*3/4){
        if(cap(m,I)||highzero(m,I)||highnear(m,I))return true;
        if(depth>=6&&hightangent(m,I))return true;
    }
    bool close=diff.mag()<rat(1,16).r;
    if(close&&near(m,I))return true;
    int n=depth>7?46:21;
    if(far(m,I,n))return true;
    if(depth>=8&&m.z.range().l>=rat(1,60).l&&far(m,I,125))return true;
    if(!close&&depth>=5&&(I*I).r<unit*9/10&&near(m,I))return true;
    if(depth>=limit){
        if(verbose)cerr<<"not covered "<<I<<" x "<<m.x.range()<<" z "<<m.z.range()<<endl;
        return false;
    }
    return check(m,split(I,0),depth+1,limit,verbose)&&check(m,split(I,1),depth+1,limit,verbose);
}
bool check(const Model& v,int limit=16,bool verbose=false){
    return check(v,R(-unit,0),0,limit,verbose)&&check(v,R(0,unit),0,limit,verbose);
}
}
