// Replace the full third and fourth derivatives by a second derivative
// of the trace of the planar Hessian, in the prescribed parameter.
// This translation unit follows the shared definitions in chord.cpp.
namespace gauge {
I upper(I x,I y){return x.hull(y).hi();}
I min_hi(I x,I y){Z a=std::min(x.b,y.b);return {a,a};}
I size(Jet j){return root(square(j.c)+2*square(j.d)+square(j.e)+dec(18)).hi();}
I beta(int f){return frac(f?225:149,1000);}
I threshold(int f){return frac(f?175:110,1000);}
I dist_hi(const Chart& chart,V3 p,V3 a){
    auto [x,y,h]=chart.F.project(p-a);
    return root(square(x)+square(y)+dec(18)).hi();
}

struct Point {
    State p{};
    Jet J[3];
    I H[3],d[3],slope[3];
    int count=1;
    Point()=default;
    Point(const Curve& c,State state):p(state),count(c.free?3:1){
        Section z(c,p.X);
        V3 dX=solve(z.J,{0,0,1});
        V3 ddX=solve(z.J,{c.B.quadratic(z.b,dX),c.free?c.A1.quadratic(z.a,dX):I(0),
                    c.free?-dot(c.m,c.Y.F.n)*c.Y.quadratic(z.y,dX)/3:I(0)});
        V3 ddG=c.free?ddX+((c.Y.quadratic(z.y,dX)-dot(c.Y.linear(z.y.p,z.y.q),ddX))/3)*c.Y.F.n:ddX;
        auto face=[&](int i,const Chart& f,Jet j){
            if(c.free)j=f.correct(j,p.d,ddG);
            J[i]=j;
            H[i]=size(j);
            d[i]=dist_hi(f,p.G,A);
            if(c.family!=12)d[i]=min_hi(d[i],dist_hi(f,p.G,c.free?U0:D));
            d[i]=min_hi(d[i],frac(14,100));
        };
        face(0,c.B,c.free?c.B.point(p.G):z.b);
        if(c.free){
            face(1,c.A1,c.A1.point(p.G));
            face(2,c.Y,z.y);
        }
    }
    Point(I s,I w){
        p.s=s;
        Jet j=faces[1].evaluate(I(0),s*w);
        j.e=0;J[0]=j;H[0]=size(j);
        d[0]=min_hi(frac(14,100),w*(1-s));
    }
};

struct Continue {
    int id;
    Check base;
    const Curve& c;
    I V,M,K;
    int accepted=0,split_before=0,split_after=0;
    Z worst[2]={},third[2]={};
    Continue(int family):id(family),base(id==8?24:id),c(base.c){
        if(id==8){
            V=faces[1].m[2].origin[1];M=1/V;K=0;
        }else{
            V=c.speed;M=norm(c.m);K=c.free?frac(224,100):frac(125,100);
            I a=V*M;
            assert(a.a>S);
            // Check the conversion back to arclength derivatives.
            I t=root(square(a)-1);
            assert((K*beta(index(0))*(a+t)).b<(3*frac(23,100)).a);
        }
    }
    int index(int i)const{return id==8||id==24||i==2?1:0;}

    I dlow(I x,I y)const{
        if(x.a>y.a)std::swap(x,y);
        if(id==8)return lower(frac(14,100),V*(1-y));
        if(id==12)return lower(frac(14,100),frac(292,1000)*x);
        I scale=c.free?frac(47,100):frac(327,1000);
        return lower(frac(14,100),scale*lower(x,1-y));
    }
    I limit(I x,I y)const{
        I d=dlow(x,y),z=expI(-frac(9,25)*logI(d));
        I B=frac(11,100)*z/d,C=frac(243,1000)*z/square(d);
        return (square(V)*(C+B*K*V*M*beta(index(0))*z)).hi();
    }
    bool secant(const Point& a,Point& b,I C){
        I width=absI(b.p.s-a.p.s),length=V*width;
        assert(width.a>0);
        Z test[2]={},der[2]={};
        for(int i=0;i<a.count;i++){
            int f=index(i);
            auto at=[&](I t){return (1-t)*a.H[i]+t*b.H[i];};
            I dh=size(b.J[i]-a.J[i])/width;
            b.slope[i]=(dh+width*C/2).hi();
            for(int j=0;j<32;j++){
                I x=frac(j,32),y=frac(j+1,32);
                I h=upper(at(x),at(y));
                I r=j<16?y:x;
                I t=j<16?x:y;
                I d=min_hi(frac(14,100),min_hi(a.d[i]+y*length,b.d[i]+(1-x)*length));
                I weight=expI(frac(9,25)*logI(d));
                I bound=(h+C*square(width)*r*(1-r)/2)*weight;
                if(bound.b>=beta(f).a)return false;
                I slope=(dh+C*width*(square(t)+square(1-t))/2)*M*d*weight;
                if(slope.b>=frac(11,100).a)return false;
                test[f]=std::max(test[f],bound.b);
                der[f]=std::max(der[f],slope.b);
            }
        }
        for(int f:{0,1}){
            worst[f]=std::max(worst[f],test[f]);
            third[f]=std::max(third[f],der[f]);
        }
        return true;
    }

    Point advance(const Point& left,I s,int depth=0,const Point* saved=nullptr){
        assert(depth<24);
        I x=left.p.s;
        auto halve=[&](const Point* known){
            auto mid=advance(left,(x+s)/2,depth+1);
            return advance(mid,s,depth+1,known);
        };
        I width=absI(s-x),L=V*width;
        assert(width.a>0);
        if(width.b>frac(5,100).a)return halve(saved);
        I C=limit(x,s);
        if(id!=8){
            I a0=left.H[0],c0=left.slope[0];
            if(c.free){
                a0=upper(a0,left.H[1]);c0=upper(c0,left.slope[1]);
            }
            bool pass=(a0+c0*width/3+C*square(width)/12).b<=hessian(c.distance(x,s)).a;
            for(int i=0;i<left.count;i++){
                int f=index(i);
                I a=left.H[i],b=left.slope[i]*width,e=C*square(width);
                I m=left.p.slope[f]+L*(a+b/2+e/6);
                pass=pass && m.b<threshold(f).a;
            }
            if(!pass){
                split_before++;
                return halve(saved);
            }
        }
        Point right;
        try{right=saved?*saved:(id==8?Point(s,V):Point(c,base.step(left.p,s)));}
        catch(Divide&){return halve(saved);}
        if(!secant(left,right,C)){
            split_after++;
            return halve(&right);
        }
        accepted++;
        return right;
    }

    Point first(bool end){
        auto p=base.startCone(base.vertex(end),grid[end?19:1]);
        I u=frac(1,1<<23),s=p.s+(end?-u:u),R=8*u;
        Section z(c,p.X,false);
        Mat J=z.regular(c,R);
        V3 dx=solve(J,{0,0,1});
        assert(one_norm(dx).b<4*S);
        V3 g=p.G+I(0,u.b)*(end?-1:1)*dx,t=dx;
        if(c.free){
            V3 l=c.Y.jacobian(p.X,R);
            t=dx-(dot(l,dx)/3)*c.Y.F.n;
            g=p.G+I(0,u.b)*(end?-1:1)*t;
        }
        assert(norm(t).b<V.a);
        auto check=[&](const Chart& f,int i){
            auto [x,y,z0]=f.coordinates(g);
            auto a=f.coordinates(A),b=f.coordinates(U0);
            if(c.free){
                if(a[0].a>b[0].b)std::swap(a,b);
                assert(x.a>a[0].b && x.b<b[0].a && y.a>0);
                for(auto e:{a,b}){
                    I d=absI(x-e[0]);
                    assert(d.a>frac(2,100000).b || (y-e[1]).abs()<4*d.a);
                }
                if(i==1)assert(y.a>f.coordinates(U0)[1].b);
            }else{
                assert(x.a>a[0].b);
                if(i==1)assert(x.a>frac(8,100).b);
            }
            C1 j=f.first(g);
            Jet h(j.h,j.p,j.q);
            if(c.free)h=f.correct(h,t,V3{});
            assert(Check::grade(h.p,h.q).b<threshold(i).a);
        };
        check(c.B,index(0));
        if(c.free){check(c.A1,0);check(c.Y,1);}
        V3 X=p.X+(s-p.s)*dx;
        for(int i=0;i<2;i++){
            Section t(c,midpoint(X),false);
            Mat A=t.regular(c,radius(X));
            X=t.X+solve(A,t.errors(s));
        }
        Section y(c,X);
        for(I row:y.errors(s))assert(row.a<=0 && row.b>=0);
        State right{};right.s=s;
        base.recover(right,y,false);
        Point a(c,p),b(c,right);
        assert(secant(a,b,limit(p.s,s)));
        accepted++;
        return b;
    }

    void axis_end(Point p){
        p=advance(p,frac(9925,10000));
        p=advance(p,frac(99325,100000));
        I u=grid[19]-p.p.s;
        assert(u.a>0);
        I C=limit(p.p.s,grid[19]),d=p.d[0];
        I w=expI(frac(9,25)*logI(d));
        I h=(p.H[0]+u*(p.slope[0]+u*C/2))*w;
        I s=(p.slope[0]+u*C)*M*d*w;
        assert(h.b<beta(1).a && s.b<frac(11,100).a);
        worst[1]=std::max(worst[1],h.b);
        third[1]=std::max(third[1],s.b);
        ++accepted;
    }

    void run(){
        Point p=id==8?Point(grid[0],V):first(false);
        int n=id==8?18:(c.free?10:(id==12?20:19));
        for(int i=id==8?1:2;i<=n;i++){
            p=advance(p,grid[i]);
            cerr<<"forward "<<id<<" "<<i<<" total "<<accepted<<endl;
        }
        if(id==8)axis_end(p);
        if(id==48){
            Point r=first(true);
            for(int i=18;i>=10;i--){
                r=advance(r,grid[i]);
                cerr<<"backward "<<id<<" "<<i<<" total "<<accepted<<endl;
            }
            assert(p.p.s.a==S/2 && p.p.s.b==S/2 && r.p.s.a==S/2 && r.p.s.b==S/2);
            assert(one_norm(p.p.X-r.p.X).b<dec(12).a);
            Section z(c,p.p.X);
            z.regular(c,dec(11));
        }
        cout<<"Family "<<id<<", "<<accepted<<" regular panels, "
            <<split_before<<" predictor splits and "<<split_after<<" secant splits."<<endl;
        for(int f:{0,1})if(worst[f])cout<<"  F"<<(f+1)<<" weighted Hessian below "
            <<long(worst[f]*1000000000LL/S+1)<<"e-9, weighted arclength derivative below "
            <<long(third[f]*1000000000LL/S+1)<<"e-9."<<endl;
    }
};
}
int main(){
    init();separation();
    assert(norm(U0-A).a>frac(483,1000).b);
    assert((frac(3,2)-ak-bk).a>(frac(327,1000)*root(3)).b);
    assert(square(frac(483,1000)).a-square(frac(175,1000)*frac(51,100)).b>square(frac(47,100)).b);
    for(int f:{8,24,48,12})gauge::Continue(f).run();
}
