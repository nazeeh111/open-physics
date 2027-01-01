// Independent pointwise differentiation of the two raw graph formulae.
#pragma once
#include "fixed.hpp"
#include <map>
using Mat=array<V3,3>;

struct Jet {
    I h,p,q,c,d,e;
    Jet(I v=0,I x=0,I y=0,I xx=0,I xy=0,I yy=0):h(v),p(x),q(y),c(xx),d(xy),e(yy){}
    Jet operator+(Jet z)const{return {h+z.h,p+z.p,q+z.q,c+z.c,d+z.d,e+z.e};}
    Jet operator-(Jet z)const{return {h-z.h,p-z.p,q-z.q,c-z.c,d-z.d,e-z.e};}
    Jet operator*(Jet z)const{
        return {h*z.h,p*z.h+h*z.p,q*z.h+h*z.q,
                c*z.h+2*p*z.p+h*z.c,d*z.h+p*z.q+q*z.p+h*z.d,e*z.h+2*q*z.q+h*z.e};
    }
    Jet operator*(I a)const{return {h*a,p*a,q*a,c*a,d*a,e*a};}
    Jet map(I v,I u,I w)const{
        return {v,p*u,q*u,c*u+w*p*p,d*u+w*p*q,e*u+w*q*q};
    }
    Jet divide(Jet g)const{
        I z=h/g.h,x=(p-z*g.p)/g.h,y=(q-z*g.q)/g.h;
        return {z,x,y,(c-z*g.c-2*x*g.p)/g.h,
            (d-z*g.d-x*g.q-y*g.p)/g.h,(e-z*g.e-2*y*g.q)/g.h};
    }
    Jet atan()const{I z=1/(1+square(h)); return map(atanI(h),z,-2*h*z*z);}
    Jet log()const{
        I x=p/h,y=q/h;
        return {logI(h),x,y,c/h-square(x),d/h-x*y,e/h-square(y)};
    }
    Jet exp()const{I z=expI(h);return map(z,z,z);}
    Jet power(int n)const{
        Jet x(I(1));for(int i=0;i<n;i++)x=x*(*this);return x;
    }
    Jet lift(Jet x,Jet y)const{
        x.h=0;y.h=0;
        return Jet(h)+x*p+y*q+((x*x)*c+(x*y)*(2*d)+(y*y)*e)*frac(1,2);
    }
    Jet hull(Jet z)const{
        return {h.hull(z.h),p.hull(z.p),q.hull(z.q),c.hull(z.c),d.hull(z.d),e.hull(z.e)};
    }
};
inline Jet operator*(I a,Jet v){return v*a;}
inline vector<Jet> cheb(Jet x,int n){
    vector<Jet> t(n+1);
    t[0]=I(1);t[1]=x;
    for(int k=2;k<=n;k++){
        int a=k/2;
        t[k]=(t[a]*t[k-a])*I(2)-t[k%2];
    }
    return t;
}

struct Polynomial {
    struct Term{int i,j;I z;};
    vector<Term> terms;
    int ni=1,nj=1;
    void read(){
        int n;std::cin>>n;assert(n>0);
        for(int k=0;k<n;k++){
            int i,j;std::cin>>i>>j;I z=readI();
            ni=std::max(i,ni);nj=std::max(j,nj);
            terms.push_back({i,j,z});
        }
    }
    Jet operator()(Jet x,Jet y)const{
        auto a=cheb(Jet(x.h,1,0),ni), b=cheb(Jet(y.h,0,1),nj); Jet z;
        vector<Jet> rows(ni+1);
        for(auto [i,j,v]:terms)rows[i]=rows[i]+b[j]*v;
        for(int i=0;i<=ni;i++)z=z+a[i]*rows[i];
        return z.lift(x,y);
    }
};

struct Polar {
    struct Mode{I v; int p,k;};
    struct Term{int r,a;I v;};
    vector<Mode> rad,ang;
    vector<Term> terms;
    void read(){
        std::map<array<int,4>,int> ri,ai;
        int n;std::cin>>n;assert(n>0);
        for(int j=0;j<n;j++){
            int a,b,p,q,c,d,k;std::cin>>a>>b>>p>>q>>c>>d>>k;
            array<int,4> r{a,b,p,0},s{c,d,q,k};
            if(ri.emplace(r,int(ri.size())).second)rad.push_back({a+b*nu,p,0});
            if(ai.emplace(s,int(ai.size())).second)ang.push_back({c+d*nu,q,k});
            terms.push_back({ri[r],ai[s],readI()});
        }
    }
    // This floating estimate only proposes the center of a checked tube.
    double guess(double x,double y)const{
        double l=std::log(x*x+y*y)/2,t=std::atan2(y,x);
        double R[4]={1,l,l*l,l*l*l},A[4]={1,t,t*t,t*t*t};
        vector<double> r,a;
        for(auto [v,p,k]:rad)r.push_back(R[p]*std::exp(l*v.approx()));
        for(auto [v,p,k]:ang)a.push_back(A[p]*(k?std::sin(t*v.approx()):std::cos(t*v.approx())));
        double w=0;
        for(auto [i,j,b]:terms)w+=b.approx()*r[i]*a[j];
        return w;
    }
    Jet operator()(I x,I y)const{
        assert(x.a>0);
        I rr=square(x)+square(y), ir=1/rr, X=x*ir,Y=y*ir;
        Jet l(logI(rr)/2,X,Y,square(Y)-square(X),-2*X*Y,square(X)-square(Y));
        Jet t(atanI(y/x),-Y,X,2*X*Y,square(Y)-square(X),-2*X*Y);
        vector<V3> r(rad.size()),a(ang.size()),rows(rad.size());
        auto power=[](I z){return array<I,6>{0,0,1,z,square(z),z*square(z)};};
        auto L=power(l.h), T=power(t.h);
        int i=0;
        for(auto [v,p,k]:rad){
            I ex=expI(v*l.h);
            r[i++]=ex*V3{L[p+2],v*L[p+2]+p*L[p+1],
                square(v)*L[p+2]+(2*p)*v*L[p+1]+(p*(p-1))*L[p]};
        }
        i=0;
        for(auto [v,p,k]:ang){
            auto [s,c]=sc(v*t.h);
            I f=k?s:c,g=k?c:-s;
            a[i++]=V3{f*T[p+2],v*g*T[p+2]+p*f*T[p+1],
                -square(v)*f*T[p+2]+(2*p)*v*g*T[p+1]+(p*(p-1))*f*T[p]};
        }
        for(auto [i,j,u]:terms)rows[i]=rows[i]+u*a[j];
        Jet z;
        for(size_t i=0;i<r.size();i++){
            auto [f,g,h]=r[i];auto [u,v,w]=rows[i];
            z=z+Jet(f*u,g*u,f*v,h*u,g*v,f*w);
        }
        return z.lift(l,t);
    }
};

struct Frame {
    V3 u,v,n;
    V3 project(V3 x)const{return {dot(u,x),dot(v,x),dot(n,x)};}
    V3 back(V3 a)const{return a[0]*u+a[1]*v+a[2]*n;}
};
struct Corner {
    Polar W;
    V3 origin;
    I xu,xv,yu,yv,ax,ay,invn,gu,gv;
    void init(Frame F,V3 p,V3 v,V3 w){
        V3 b=unit(v+w),d=unit(w-v),n=unit(cross(b,d));
        V3 x=F.project(b),y=F.project(d),z=F.project(n);
        I det=x[0]*y[1]-y[0]*x[1];
        origin=F.project(p);
        xu=y[1]/det;xv=-y[0]/det;yu=-x[1]/det;yv=x[0]/det;
        ax=xu*z[0]+xv*z[1];ay=yu*z[0]+yv*z[1];
        invn=1/z[2];gu=-z[0]*invn;gv=-z[1]*invn;
        W.read();
    }
    Jet graph(Jet u,Jet v)const{
        Jet du=u-origin[0],dv=v-origin[1],X=xu*du+xv*dv,Y=yu*du+yv*dv;
        double w=0;
        for(int j=0;j<14;j++)w=W.guess(X.h.approx()-ax.approx()*w,Y.h.approx()-ay.approx()*w);
        assert(std::abs(w)<1);
        Z m=Z(w*double(S));
        I z(m,m),tube=z+sym(dec(9)),total=tube.hull(I());
        Jet g=W(X.h-ax*total,Y.h-ay*total);
        I der=1+ax*g.p+ay*g.q;
        assert((der-1).abs()<S*9/10);
        Jet a=W(X.h-ax*z,Y.h-ay*z);
        I shift=(a.h-z)/der;
        assert(shift.abs()<dec(9).a);
        I h=z+shift;
        Jet f=W(X.h-ax*h,Y.h-ay*h);
        I den=1+ax*f.p+ay*f.q;
        // Solve the implicit jet by lifting twice. The first fixes gradient,
        // the second uses the corrected gradient to resolve quadratic terms.
        Jet H(h);
        for(int k=0;k<2;k++){
            auto residual=f.lift(X-ax*H,Y-ay*H)-H;
            residual.h=I();
            H=H+residual*(1/den);
        }
        return Jet(origin[2])+gu*du+gv*dv+invn*H;
    }
};

struct Face {
    int id;
    Corner m[3];
    Polynomial poly[10];
    I um,ur,vr,c0,ca[3],sa[3],th[3],knots[8];
    V2 disk;
    void read(int f){
        id=f;um=readI();ur=readI();vr=readI();c0=readI();
        for(int j=0;j<3;j++){ca[j]=readI();sa[j]=readI();th[j]=readI();}
        for(I& x:knots)x=readI();
        for(auto& p:poly)p.read();
        disk={f?frac(212,1000)*root(2):frac(-18,1000)*root(5),0};
    }
    Jet outer(Jet u,Jet v,int skip)const{
        Jet a=poly[0]((u-um)*(1/ur),v*(1/vr));
        for(int j=0;j<3;j++){
            if(j!=skip)a=a+m[j].graph(u,v);
            if(j)a=a+m[j].graph(u,v*I(-1))*I(id?-1:1);
        }
        return a;
    }
    Jet ring(Jet u,Jet v,Jet l,int i,int k)const{
        Jet H=m[i].graph(u,v), one(I(1)), ramp, pref(I(1)),angle;
        if(k==0)return H;
        Jet x=u-m[i].origin[0],y=v-m[i].origin[1];
        if(i==0){
            Jet r=l.exp();
            if(id){
                pref=y.divide(r)*(1/c0);angle=pref*pref*I(2)-one;
            }else angle=(x.divide(r)-c0)*(2/(1-c0))-one;
        }else{
            Jet a=ca[i]*x-sa[i]*y,b=sa[i]*x+ca[i]*y;
            assert(a.h.a>0);
            angle=b.divide(a).atan()*(1/th[i]);
        }
        if(k%2){
            I z=knots[k-1],w=knots[k];
            Jet t=(l-z)*(1/(w-z));
            I x=t.h, y=1-x, xy=x*y;
            I val=square(square(x))*x*(126+x*(-420+x*(540+x*(-315+70*x))));
            ramp=t.map(val,630*square(square(xy)),2520*xy*xy*xy*(y-x));
        }
        if(k==7)H=H+ramp*outer(u,v,i);
        for(int j=0;j<3;j++)if(2*j+1<=k && k<=2*j+3){
            I a=knots[2*j],b=knots[2*j+3],c=(a+b)/2;
            Jet weight=(I(8)*(l-c)+Jet(frac(11,4)*c)).exp()*pref;
            if(k%2)weight=weight*(k==2*j+1?ramp:one-ramp);
            H=H+weight*poly[1+i*3+j]((l-c)*(2/(b-a)),angle);
        }
        return H;
    }
    Jet evaluate(I x,I y)const{
        Jet u(x,1,0),v(y,0,1),result;
        int seen=0;
        for(int i=0;i<3;i++){
            Jet a=u-m[i].origin[0],b=v-m[i].origin[1];
            Jet l=(a*a+b*b).log()*frac(1,2);
            if(l.h.a>knots[7].b)continue;
            assert(!seen);
            for(int j=0;j<=8;j++){
                if(j && l.h.b<knots[j-1].a)continue;
                if(j<8 && l.h.a>knots[j].b)continue;
                Jet q=j==8?outer(u,v,-1):ring(u,v,l,i,j);
                result=seen?result.hull(q):q;seen++;
            }
        }
        return seen?result:outer(u,v,-1);
    }
};

inline Frame f1,f2,fa;
inline Face faces[2];
inline V3 A,U0,D,zRay,xRay,dRay;
inline I ak,bk;
inline void read_geometry(){
    init_constants();
    ak=readI();bk=readI();I us=readI(),om=readI(),phi=readI();
    I a=1/root(2),b=1/root(3),c=1/root(5),e=1/root(6);
    A={0,bk,ak};U0={us,us,us};D={0,frac(1,2),1};
    f1={{-2*c,0,c},{0,1,0},{c,0,2*c}};
    fa={{0,c,-2*c},{1,0,0},{0,2*c,c}};
    f2={{-a,0,a},{-b,-b,-b},{-e,2*e,-e}};
    V3 i={b,b,b},o={frac(1,2),frac(1,2),frac(1,2)};
    auto [sp,cp]=sc(phi);auto [so,co]=sc(om);auto [sy,cy]=sc(om-alpha);
    auto [sz,cz]=sc(om-alpha/2);
    V3 j=(-frac(1,3))*i+(root(8)/3)*(cp*f2.u+sp*f2.n);
    xRay={0,co,so}; V3 y={0,cy,sy};
    zRay={2*e,-b*cz,-b*sz};dRay={0,-b,-2*e};
    auto [x0,y0,z0]=zRay;
    faces[0].m[0].init(f1,cyc(A),cyc(zRay),cyc({-x0,y0,z0}));
    faces[0].m[1].init(f1,U0,j,cyc(j));
    faces[0].m[2].init(f1,A,xRay,zRay);
    faces[1].m[0].init(f2,D-o,dRay,{2*e,b,0});
    faces[1].m[1].init(f2,A-o,y,zRay);
    faces[1].m[2].init(f2,U0-o,i,j);
    faces[0].read(0);faces[1].read(1);
}
