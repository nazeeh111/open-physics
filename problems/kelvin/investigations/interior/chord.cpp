// Recover the free junction directly from the raw intersection and gap.
#include "gradient.hpp"
#include <iomanip>
using std::cout;
using std::cerr;
using std::endl;

static bool trace=false;
static I grid[21],goal[7][20];
static int total=0;
static void init(){
    read_geometry();
    for(I& x:grid)x=readI();
    for(int j=0;j<7;j++)
        for(int k=(j==0 || j==5)?0:1;k<19;k++){
            I a=readI(),b=readI();
            goal[j][k]={a.a,b.b};
        }
    assert(std::cin);
}
static I lower(I x,I y){Z a=std::min(x.a,y.a);return {a,a};}
static I one_norm(V3 x){return magnitude(x[0])+magnitude(x[1])+magnitude(x[2]);}
static I hessian(I d){return (frac(23,100)*expI(-frac(9,25)*logI(d.lo()))).hi();}
// Bound displacements from the five projected chord lines, before using
// any small-angle estimate for the actual boundary.
static void separation(){
    for(int f:{0,1}){
        const auto& c=faces[f].m;
        auto vertex=[](const Corner& p,int sign){return V2{p.origin[0],sign*p.origin[1]};};
        V2 v[5];
        for(int j=0;j<5;j++){
            const int ord[2][5]={{2,1,0,1,2},{0,1,2,2,1}};
            v[j]=vertex(c[ord[f][j]],j<3?1:-1);
        }
        for(int i=0;i<5;i++){
            V2 t=v[(i+1)%5]-v[i];
            for(int k=2;k<5;k++){
                V2 d=v[(i+k)%5]-v[i];
                I det=t[0]*d[1]-t[1]*d[0];
                assert(square(det).a>(square(frac(28,100))*norm2(t)).b);
            }
        }
    }
    // Elementary constants for the initial strip and terminal estimates.
    assert(ak.a>frac(639,1000).b && ak.b<frac(64,100).a);
    assert(bk.a>frac(292,1000).b && bk.b<frac(293,1000).a);
    assert(faces[1].m[2].origin[1].a>frac(159,1000).b);
    I y=(frac(3,2)-ak-bk)/root(3);
    I l=y*(root(2)-frac(175,1000))/(root(3)+frac(175,1000));
    I h=y*(root(2)+frac(175,1000))/(root(3)-frac(175,1000));
    I w=(1-ak)/root(2);
    assert((w-l).b<frac(13,100).a && (h-w).b<frac(13,100).a);
    I u=norm(U0-A);
    assert(u.a>frac(48,100).b && u.b<frac(484,1000).a);
    for(auto f:{f1,fa,f2}){
        auto [x,y,z]=f.project(U0-A);
        assert(norm(V2{x,y}).a>frac(48,100).b);
    }
    const auto& e=faces[1].m[2];
    assert(e.origin[1].b<frac(16,100).a);
    assert(norm(V2{e.gu,e.gv}).b<frac(15,1000).a);
    I R=frac(14,100);
    I axis=frac(15,1000)+frac(225,1000)*expI(-frac(9,25)*logI(R))*(R/frac(64,100)+frac(2,100));
    assert(axis.b<frac(13,100).a);
    V3 Z0=(1/root(21))*V3{4,1,-2};
    assert(norm((1/u)*(U0-A)-Z0).b<frac(56,1000).a);
}
static I qsecond(I d){
    I r=expI(-frac(9,25)*logI(d.lo()));
    I h=frac(23,100)*r,b=frac(11,100)*r/d,c=frac(243,1000)*r/square(d);
    return (frac(116,100)*(c+30*h*b+168*h*square(h))).hi();
}

struct Chart{
    int id;
    Frame F;
    const Face* face;
    Chart(int i):id(i),F(i==1?fa:(i==2?f2:f1)),face(faces+int(i==2)){}
    V3 coordinates(V3 X)const{
        auto y=F.project(X);
        if(id==2)y[1]=y[1]+root(3)/2;
        return y;
    }
    C1 first(V3 X)const{
        auto [x,y,z]=coordinates(X);
        return gradient(*face,x,y);
    }
    I angle(V3 T,int f)const{
        auto [x,y,h]=F.project(T);
        V3 chord=f==12?V3{0,-1,0}:(f==24?A-D:U0-A);
        auto [a,b,w]=F.project(chord);
        I t=a*x+b*y;
        assert(t.a>0);
        return magnitude(atanI((a*y-b*x)/t));
    }
    Jet point(V3 X)const{
        auto [x,y,z]=coordinates(X);
        return face->evaluate(x,y);
    }
    V3 linear(I p,I q)const{return F.n-p*F.u-q*F.v;}
    V3 jacobian(V3 X,I r)const{
        auto [x,y,z]=coordinates(X);
        C1 h=gradient(*face,x+sym(r),y+sym(r));
        return linear(h.p,h.q);
    }
    I quadratic(Jet j,V3 dx)const{
        auto [u,v,z]=F.project(dx);
        return j.c*square(u)+2*j.d*u*v+j.e*square(v);
    }
    Jet correct(Jet j,V3 d,V3 dd)const{
        auto [u,v,z]=F.project(d);
        auto [a,b,c]=F.project(dd);
        // On the free seam the profile is a function of u alone. Recover
        // both missing u partials from the differentiated incidence.
        assert(absI(u).a>frac(1,10).b);
        j.p=(z-j.q*v)/u;
        j.c=(c-j.p*a-j.q*b-2*j.d*u*v-j.e*square(v))/square(u);
        return j;
    }
    V3 normal(Jet j)const{return unit(linear(j.p,j.q));}
    V3 outward(Jet j,V3 t)const{
        V3 w=dot(F.v,t)*F.u-dot(F.u,t)*F.v;
        auto n=normal(j);
        return I(id==1?-1:1)*unit(w-dot(w,n)*n);
    }
    I curvature(Jet j,V3 T)const{
        V3 n=unit(linear(j.p,j.q));
        return quadratic(j,cross(n,T))*dot(F.n,n);
    }
};

struct Curve{
    int family;
    bool free;
    Chart B,A1,Y;
    V3 start,m,first;
    I speed,accel;
    Curve(int f):family(f),free(f==48),B(f==24?2:0),A1(1),Y(2){
        if(f==12){start=A;m={0,-1/bk,0};first=xRay;}
        if(f==24){start=D;m={0,-1/(frac(3,2)-ak-bk),-1/(frac(3,2)-ak-bk)};first=dRay;}
        if(f==48){start=A;m=(1/norm2(U0-A))*(U0-A);first=zRay;}
        speed=f==12?frac(30,100):frac(51,100);
        accel=((free?frac(224,100):frac(125,100))*speed*square(speed)*norm(m)).hi();
        assert(accel.b<frac(65,100).a);
    }
    I angle(V3 T)const{
        I w=B.angle(T,family);
        if(free)w=w.hull(A1.angle(T,family)).hull(Y.angle(T,family));
        return w.hi();
    }
    V3 last()const{
        if(family==12)return {0,-1,0};
        if(family==24){
            // Reconstruct the inward tangent at A from the locked first ray.
            I sn=xRay[2],cs=xRay[1];
            auto [sa,ca]=sc(alpha);
            return {0,-(cs*ca+sn*sa),-(sn*ca-cs*sa)};
        }
        // The U direction in the F2 frame is specified by the corner rays.
        auto &u=faces[1].m[2];
        V3 n=unit(f2.n-u.gu*f2.u-u.gv*f2.v);
        V3 r={1/root(3),1/root(3),1/root(3)};
        V3 j=(-frac(1,3))*r;
        V3 w=I(u.invn.b<0?-1:1)*unit(cross(n,r));
        V3 t=j+(root(8)/3)*w;
        assert(dot(m,t).b<0);
        return I(-1)*t;
    }
    I distance(I a,I b)const{
        if(a.a>b.a)std::swap(a,b);
        I x=family==12?a:lower(a,1-b);
        return lower(frac(14,100),(free?frac(38,100):frac(28,100))*x);
    }
};
struct Section{
    V3 X,G,values;
    Mat J;
    Jet b,a,y;
    I gap;
    Section(const Curve& c,V3 x,bool jets=true):X(x),G(x){
        auto eval=[&](const Chart& f){
            if(jets)return f.point(X);
            auto t=f.first(X);return Jet(t.h,t.p,t.q);
        };
        b=eval(c.B);
        J[0]=c.B.linear(b.p,b.q);
        values[0]=dot(c.B.F.n,X)-b.h;
        J[2]=c.m;
        if(c.free){
            a=eval(c.A1);
            y=eval(c.Y);
            J[1]=c.A1.linear(a.p,a.q);
            values[1]=dot(c.A1.F.n,X)-a.h;
            gap=y.h-dot(c.Y.F.n,X);
            G=G+(gap/3)*c.Y.F.n;
            J[2]=J[2]-(dot(c.m,c.Y.F.n)/3)*c.Y.linear(y.p,y.q);
        }else{
            J[1]={1,0,0};
            values[1]=X[0];
        }
        values[2]=dot(c.m,G-c.start);
    }
    V3 errors(I s)const{return {-values[0],-values[1],s-values[2]};}
    Mat regular(const Curve& c,I r)const{
        Mat D=J;
        if(c.free){
            V3 v=c.Y.jacobian(X,r);
            enough(norm2(v).a>0);
            D[2]=c.m-(dot(c.m,c.Y.F.n)/3)*v;
            r=(r+(magnitude(gap)+r*norm(v))/2).hi();
            D[1]=c.A1.jacobian(X,r);
        }
        D[0]=c.B.jacobian(X,r);
        enough(absI(dot(D[0],cross(D[1],D[2]))).a>frac(1,10).b);
        return D;
    }
};
struct State{
    I s,slope[2];
    V3 X,G,d;
    I angle;
    I q[7];
};

struct Check{
    Curve c;
    int panels=0,solves=0,skips=0;
    Z margin=S,move=0,spread=0,angle=0;
    int angular=0;
    Z highest[2]={};
    static I grade(I a,I b){
        return root(square(a)+square(b)+dec(18)).hi();
    }
    static I slope(int f,int j){
        const auto& k=faces[f].m[j];return grade(k.gu,k.gv);
    }
    State vertex(bool end)const{
        State p{};p.s=I(end);
        p.G=end?(c.free?U0:A):c.start;
        auto T=end?c.last():c.first;
        p.d=(1/dot(T,c.m))*T;
        p.angle=c.angle(T);
        if(c.family==12)p.slope[0]=slope(0,2);
        if(c.family==24)p.slope[1]=slope(1,end?1:0);
        if(c.free){
            p.slope[0]=end?slope(0,1):slope(0,0).hull(slope(0,2)).hi();
            p.slope[1]=slope(1,end?2:1);
        }
        return p;
    }
    static bool tip(I x){return x.b==0 || x.a==S;}
    I integral(I a,I b)const{
        I d=tip(a)?c.distance(b,b):(tip(b)?c.distance(a,a):c.distance(a,b));
        I w=c.speed*expI(-frac(9,25)*logI(d))*absI(b-a);
        return (tip(a)||tip(b))?w/frac(64,100):w;
    }
    bool safe(const State& p,I s){
        I v=integral(p.s,s);
        Z hi[2]={};
        for(int i:{0,1}){
            if(!c.free && ((i==1)!=(c.family==24)))continue;
            I bound=p.slope[i]+frac(i==0?149:225,1000)*v;
            if(bound.b>=frac(i==0?10995:17495,100000).a)return false;
            hi[i]=bound.b;
        }
        for(int i:{0,1})highest[i]=std::max(hi[i],highest[i]);
        return true;
    }
    Check(int f):c(f){}
    void recover(State& p,const Section& z,bool anglesOnly){
        V3 d=solve(z.J,{0,0,1});
        I y=c.free?c.Y.quadratic(z.y,d):I(0);
        V3 second={c.B.quadratic(z.b,d),c.free?c.A1.quadratic(z.a,d):I(0),
                   -dot(c.m,c.Y.F.n)*y/3};
        V3 dd=solve(z.J,second);
        if(c.free){
            V3 L=c.Y.linear(z.y.p,z.y.q);
            dd=dd+((y-dot(L,dd))/3)*c.Y.F.n;
            d=d-(dot(L,d)/3)*c.Y.F.n;
        }
        p.X=z.X;p.G=z.G;p.d=d;
        p.angle=c.angle(d);
        assert(dot(c.m,d).a<=S && dot(c.m,d).b>=S);
        assert(norm(d).b<c.speed.a);
        auto T=unit(d);
        if(!c.free){
            int j=c.family==12?0:1;
            // Both mirror feet are beyond the free-profile support.
            I u=c.B.coordinates(p.G)[0];
            assert(u.a>c.B.coordinates(A)[0].b);
            if(j==1)assert(u.a>frac(8,100).b);
            p.slope[j]=grade(z.b.p,z.b.q);
            if(anglesOnly)return;
            auto [x,y,z0]=c.B.normal(z.b);
            V3 reflected={x,-y,-z0},flat={j?1:-1,0,0};
            // On the first mirror the continuation reverses orientation.
            assert(dot(c.B.outward(z.b,T),reflected-flat).a>frac(17,10).b);
            p.q[j]=(j?-1:1)*c.B.curvature(z.b,T)/root(3);
            p.q[j+5]=-2*p.q[j];
        }else{
            I eps=frac(2,100000);
            for(const Chart* f:{&c.B,&c.A1,&c.Y}){
                auto [x,v,z0]=f->coordinates(p.G);
                auto l=f->coordinates(A),r=f->coordinates(U0);
                if(l[0].a>r[0].b)std::swap(l,r);
                assert(x.a>l[0].b && x.b<r[0].a && v.a>0);
                for(auto end:{l,r}){
                    I offset=absI(x-end[0]);
                    assert(offset.a>eps.b || (v-end[1]).abs()<4*offset.a);
                }
            }
            assert(c.Y.coordinates(p.G)[1].a>c.Y.coordinates(U0)[1].b);
            auto shifted=[&](const Chart& f){
                if(!anglesOnly)return f.point(p.G);
                auto t=f.first(p.G);return Jet(t.h,t.p,t.q);
            };
            Jet b0=shifted(c.B),a0=shifted(c.A1);
            // The second projected foot is unchanged by the shift.
            Jet b=c.B.correct(b0,d,dd),a=c.A1.correct(a0,d,dd),e=c.Y.correct(z.y,d,dd);
            p.slope[0]=grade(a.p,a.q).hull(grade(b.p,b.q)).hi();
            p.slope[1]=grade(e.p,e.q);
            if(anglesOnly)return;
            V3 nb=c.B.normal(b),na=c.A1.normal(a),ny=c.Y.normal(e);
            assert(dot(c.B.outward(b,T),ny+na).a>frac(17,10).b);
            assert(dot(c.Y.outward(e,T),I(-1)*(na+nb)).a>frac(17,10).b);
            assert(dot(c.A1.outward(a,T),nb-ny).a>frac(17,10).b);
            I kb=c.B.curvature(b,T),ka=c.A1.curvature(a,T),ky=c.Y.curvature(e,T);
            p.q[2]=(ky+ka)/root(3);
            p.q[3]=-(kb+ka)/root(3);
            p.q[4]=(kb-ky)/root(3);
            move=std::max(move,z.gap.abs());
        }
    }
    State step(const State& prev,I s,bool anglesOnly=false){
        I h=s-prev.s;
        assert(absI(h).a>0);
        I d=c.distance(s,s),d0=tip(prev.s)?d:c.distance(prev.s,s);
        I err=c.accel*hessian(d0)*square(h);
        if(tip(prev.s))err=err/(frac(64,100)*frac(164,100));else err=err/2;
        V3 predict=prev.G+h*prev.d;
        V3 trial=midpoint(predict);
        I r=(radius(predict)+err).hi();
        enough(r.b*30<d.a);
        if(trace)cerr<<"trial "<<s<<" radius "<<r<<endl;
        // An untrusted point Newton iteration proposes the center X of
        // a box. No claim depends on convergence of this iteration.
        V3 X=trial;
        for(int i=0;i<7;i++){
            Section z(c,X,false);
            auto residual=z.errors(s);
            if(one_norm(residual).b<dec(16).a){
                I R=(r+one_norm(trial-X)).hi();
                enough(R.b*16<d.a);
                Mat M=z.regular(c,R);
                V3 correction=solve(M,residual);
                assert(one_norm(correction).b<dec(13).a);
                Section verified(c,X+correction,!anglesOnly);
                assert(norm2(verified.G-trial).a<=square(r).b);
                for(I row:verified.errors(s))assert(row.a<=0 && row.b>=0);
                State p{};p.s=s;
                recover(p,verified,anglesOnly);
                solves++;
                return p;
            }
            X=midpoint(X+solve(z.J,residual));
        }
        throw std::runtime_error("proposal did not attain the desired residual");
    }
    bool cone(const State& left,const State& right){
        I K=c.free?frac(224,100):frac(125,100);
        I beta=c.family==24?frac(225,1000):frac(149,1000);
        I price=frac(102,100)*K*beta*integral(left.s,right.s)/2;
        I bound=left.angle.hull(right.angle)+price;
        if(bound.b>=frac(5,100).a)return false;
        angle=std::max(angle,bound.b);angular++;
        return true;
    }
    State startCone(const State& p,I s,int depth=0,const State* saved=nullptr){
        assert(depth<14);
        auto cut=[&](const State* z){
            State mid=startCone(p,(p.s+s)/2,depth+1);
            return startCone(mid,s,depth+1,z);
        };
        if(!safe(p,s))return cut(saved);
        State right;
        bool full=(s.a==grid[1].a && s.b==grid[1].b)||(s.a==grid[19].a && s.b==grid[19].b);
        try{right=saved?*saved:step(p,s,!full);}
        catch(Divide&){return cut(saved);}
        if(!cone(p,right))return cut(&right);
        return right;
    }
    State interval(const State& left,I s,int id,int depth=0,const State* saved=nullptr){
        assert(depth<30);
        auto split=[&](const State* known){
            State mid=interval(left,(left.s+s)/2,id,depth+1);
            return interval(mid,s,id,depth+1,known);
        };
        I width=s-left.s;
        if(width.abs()>frac(3,100).a || !safe(left,s))return split(saved);
        State right;
        try{right=saved?*saved:step(left,s);}
        catch(Divide&){skips++;return split(saved);}
        I error=qsecond(c.distance(left.s,s))*square(c.speed*width)/8;
        Z slack=S;
        for(int i=0;i<7;i++){
            if(c.family==12 && i!=0 && i!=5)continue;
            if(c.family==24 && i!=1 && i!=6)continue;
            if(c.free && (i<2 || i>4))continue;
            I y=left.q[i].hull(right.q[i]),u=goal[i][id];
            Z m=std::min(y.a-u.a,u.b-y.b);
            if(m<=0){
                cerr<<"sign or enclosure mismatch "<<i<<" "<<id<<" "<<left.s<<" "<<s<<" : "
                    <<left.q[i]<<" "<<right.q[i]<<" target "<<u<<endl;
                throw std::runtime_error("target failure");
            }
            slack=std::min(slack,m-error.b*(i>=5?2:1));
            spread=std::max({spread,left.q[i].rad(),right.q[i].rad()});
        }
        if(slack<=0 || !cone(left,right))return split(&right);
        panels++;
        margin=std::min(margin,slack);
        return right;
    }
    void run(){
        State p=startCone(vertex(false),grid[1]);
        int n=c.family==12?19:18;
        for(int k=1;k<=(c.free?9:n);k++){
            int id=c.family==12?19-k:k;
            p=interval(p,grid[k+1],id);
            if(trace)cerr<<"covered "<<c.family<<" "<<id<<" "<<panels<<" panels"<<endl;
        }
        if(c.family==24){
            State last=vertex(true);
            assert(safe(p,last.s) && cone(p,last));
        }
        if(c.free){
            State r=startCone(vertex(true),grid[19]);
            for(int k=18;k>=10;k--){
                r=interval(r,grid[k],k);
                if(trace)cerr<<"covered "<<c.family<<" "<<k<<" "<<panels<<" panels"<<endl;
            }
            // A common nonsingular interval Jacobian on the hull proves
            // the two mathematical intersection points coincide.
            assert(p.s.a==S/2 && p.s.b==p.s.a && r.s.a==p.s.a && r.s.b==p.s.a);
            assert(one_norm(p.X-r.X).b<dec(12).a);
            Section z(c,p.X);
            z.regular(c,dec(11));
        }
        int targets=n*(c.free?3:2);total+=targets;
        cout<<"Family "<<c.family<<" verified "<<targets<<" ranges on "<<panels<<" panels with "
            <<solves<<" samples, "<<skips<<" extra splits. Margin at least "
            <<long(margin*1000000000000LL/S)<<"e-12. Sample radii below "
            <<long(spread*1000000000000LL/S+1)<<"e-12."<<endl;
        cout<<"  "<<angular<<" angular panels, deviation below "<<long(angle*1000000000LL/S+1)<<"e-9 radians."<<endl;
        for(int f:{0,1})if(highest[f])cout<<"  F"<<(f+1)<<" slope below "<<long(highest[f]*1000000000LL/S+1)<<"e-9."<<endl;
        if(c.free){
            assert(move<S/1000);
            cout<<"  Largest sampled |gap| below "<<long(move/(S/1000000000000000000LL)+1)<<"e-18."<<endl;
        }
    }
};
int main(int argc,char**argv){
    assert(argc==3);
    int family=std::stoi(argv[1]);trace=std::stoi(argv[2]);
    cerr<<std::setprecision(12);
    init();
    separation();
    for(int f:{48,12,24})if(family==0||family==f)Check(f).run();
    if(!family)assert(total==128);
    cout<<"Checked "<<total<<" signed targets in the exact chord gauge."<<endl;
}
