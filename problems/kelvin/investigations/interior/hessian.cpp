// Independent continuation with only third and fourth derivative
// hypotheses on regular portions. Follows the definitions in chord.cpp.
namespace bootstrap {
I dist_hi(const Chart& chart,V3 p,V3 a){
    auto [x,y,h]=chart.F.project(p-a);
    return root(square(x)+square(y)+dec(18)).hi();
}
I upper(I x,I y){return x.hull(y).hi();}
I min_hi(I x,I y){Z a=std::min(x.b,y.b);return {a,a};}
I size(Jet j){return root(square(j.c)+2*square(j.d)+square(j.e)+dec(18)).hi();}
I beta(int f){return frac(f==0?149:225,1000);}

struct PointData {
    State p;
    I H[3],d[3];
    int count;
    PointData()=default;
    PointData(const Curve& c,State state):p(state),count(c.free?3:1){
        Section z(c,p.X);
        V3 dX=solve(z.J,{0,0,1});
        V3 ddX=solve(z.J,{c.B.quadratic(z.b,dX),c.free?c.A1.quadratic(z.a,dX):I(0),
                    c.free?-dot(c.m,c.Y.F.n)*c.Y.quadratic(z.y,dX)/3:I(0)});
        V3 ddG=c.free?ddX+((c.Y.quadratic(z.y,dX)-dot(c.Y.linear(z.y.p,z.y.q),ddX))/3)*c.Y.F.n:ddX;
        auto face=[&](int i,const Chart& f,Jet j){
            if(c.free)j=f.correct(j,p.d,ddG);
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
    I determining()const{return count==1?H[0]:upper(H[0],H[1]);}
};

I dlow(const Curve& c,I x,I y){
    if(x.a>y.a)std::swap(x,y);
    if(c.family==12)return lower(frac(14,100),frac(292,1000)*x);
    I scale=c.free?frac(47,100):frac(327,1000);
    return lower(frac(14,100),scale*lower(x,1-y));
}

struct Continue {
    Check base;
    const Curve& c;
    int accepted=0;
    int split_before=0,split_after=0;
    Z worst[2]={};
    Continue(int family):base(family),c(base.c){}
    int index(int i)const{return c.family==24||i==2?1:0;}

    bool secant(const PointData& a,const PointData& b,I length,I C){
        Z test[2]={};
        for(int i=0;i<a.count;i++){
            int f=index(i);
            auto at=[&](I t){return (1-t)*a.H[i]+t*b.H[i];};
            for(int j=0;j<32;j++){
                I x=frac(j,32),y=frac(j+1,32);
                I h=upper(at(x),at(y));
                I price=j<16?y*(1-y):x*(1-x);
                I d=min_hi(frac(14,100),min_hi(a.d[i]+y*length,b.d[i]+(1-x)*length));
                I weight=expI(frac(9,25)*logI(d));
                I bound=(h+C*square(length)*price/2)*weight;
                if(bound.b>=beta(f).a)return false;
                test[f]=std::max(test[f],bound.b);
            }
        }
        for(int f:{0,1})worst[f]=std::max(worst[f],test[f]);
        return true;
    }

    PointData advance(const PointData& left,I s,int depth=0,const PointData* saved=nullptr){
        assert(depth<24);
        I x=left.p.s;
        auto halve=[&](const PointData* known){
            auto mid=advance(left,(x+s)/2,depth+1);
            return advance(mid,s,depth+1,known);
        };
        I width=absI(s-x),L=c.speed*width;
        assert(width.a>0);
        if(width.b>frac(5,100).a)return halve(saved);
        I d=dlow(c,x,s);
        I z=expI(-frac(9,25)*logI(d));
        I H3=frac(11,100)*z/d,H4=frac(243,1000)*z/square(d);
        I H=left.determining();
        bool pass= (H+H3*L/3).b<=hessian(c.distance(x,s)).a;
        for(int i=0;i<left.count;i++){
            int f=index(i);
            I m=left.p.slope[f]+L*(left.H[i]+H3*L/2);
            pass=pass && m.b<frac(f?175:110,1000).a;
        }
        if(!pass){
            split_before++;
            return halve(saved);
        }
        PointData right;
        try{right=saved?*saved:PointData(c,base.step(left.p,s));}
        catch(Divide&){return halve(saved);}
        I curvature=frac(c.free?224:125,100)*(H+H3*L);
        if(!secant(left,right,L,H4+H3*curvature)){
            split_after++;
            return halve(&right);
        }
        accepted++;
        return right;
    }

    PointData first(bool end){
        auto p=base.startCone(base.vertex(end),grid[end?19:1]);
        return PointData(c,p);
    }

    void run(){
        PointData p=first(false);
        int n=c.free?10:(c.family==12?20:19);
        for(int i=2;i<=n;i++){
            p=advance(p,grid[i]);
            cerr<<"forward "<<c.family<<" "<<i<<" total "<<accepted<<endl;
        }
        if(c.free){
            PointData r=first(true);
            for(int i=18;i>=10;i--){
                r=advance(r,grid[i]);
                cerr<<"backward "<<c.family<<" "<<i<<" total "<<accepted<<endl;
            }
            assert(p.p.s.a==S/2 && p.p.s.b==S/2 && r.p.s.a==S/2 && r.p.s.b==S/2);
            assert(one_norm(p.p.X-r.p.X).b<dec(12).a);
            Section z(c,p.p.X);
            z.regular(c,dec(11));
        }
        cout<<"Family "<<c.family<<", "<<accepted<<" regular panels, "
            <<split_before<<" predictor splits and "<<split_after<<" secant splits."<<endl;
        for(int f:{0,1})if(worst[f])cout<<"  F"<<(f+1)<<" weighted Hessian below "
            <<long(worst[f]*1000000000LL/S+1)<<"e-9."<<endl;
    }
};
void axis(){
    I w=faces[1].m[2].origin[1];
    I x=0;
    Z worst=0;
    for(I y:{frac(1,4),frac(1,2),frac(3,4),frac(7,8),frac(15,16),
             frac(31,32),frac(63,64),frac(127,128),grid[19]}){
        Jet j=faces[1].evaluate(I(0),x*w);
        j.e=0;
        I m=size(j);
        I dmax=min_hi(frac(14,100),w*(1-x));
        I dmin=lower(frac(14,100),w*(1-y));
        I bound=(m+frac(11,100)*expI(-frac(9,25)*logI(dmin))*(y-x)*w/dmin)
                  *expI(frac(9,25)*logI(dmax));
        assert(x.b<y.a && bound.b<beta(1).a);
        worst=std::max(worst,bound.b);
        x=y;
    }
    cout<<"Axis, nine panels, F2 weighted Hessian below "<<long(worst*1000000000LL/S+1)<<"e-9."<<endl;
}
}
int main(){
    init();separation();
    assert(norm(U0-A).a>frac(483,1000).b);
    assert((frac(3,2)-ak-bk).a>(frac(327,1000)*root(3)).b);
    assert(square(frac(483,1000)).a-square(frac(175,1000)*frac(51,100)).b>square(frac(47,100)).b);
    bootstrap::axis();
    for(int f:{24,48,12})bootstrap::Continue(f).run();
}
