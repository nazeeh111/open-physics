// Point enclosures on a second grid for the curvature-metric estimate.
// This file follows the shared definitions of chord.cpp. See samples.py.

struct Sheet{
    I h,n,dw;
};
static Sheet values(const Chart& f,Jet j,V3 T,int family){
    auto y=f.outward(j,T);
    if(family==12)y=I(-1)*y;
    auto [a,b,t]=f.F.project(y);
    I w=1/root(1+square(j.p)+square(j.q));
    I slope=j.p*(j.c*a+j.d*b)+j.q*(j.d*a+j.e*b);
    return {root(dec(18)+square(j.c)+2*square(j.d)+square(j.e)),w,-w*square(w)*slope};
}
static void report(I v){
    assert(v.abs()<100*S);
    auto floor=[](Z z){
        z*=10000000000LL;
        return long(z/S-(z%S<0));
    };
    cout<<" "<<floor(v.a)<<" "<<-floor(-v.b);
}
static void sample(const Curve& c,const State& p){
    const Section z(c,p.X);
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
    auto T=unit(d);
    auto emit=[&](int i,const Chart& f,Jet j){
        auto v=values(f,j,T,c.family);
        cout<<i;report(p.s);report(v.h);report(v.n);report(v.dw);
        report(p.q[i]);report(norm(d));cout<<endl;
    };
    if(c.free){
        emit(2,c.B,c.B.correct(c.B.point(z.G),d,dd));
        emit(3,c.Y,c.Y.correct(z.y,d,dd));
        emit(4,c.A1,c.A1.correct(c.A1.point(z.G),d,dd));
    }else emit(c.family==12?0:1,c.B,z.b);
}
static void axis(I s){
    if(s.a==grid[19].a)return;
    I v=faces[1].m[2].origin[1];
    Jet j=faces[1].evaluate(I(0),v*s);
    j.q=I(0);j.e=I(0);
    I w=1/root(1+square(j.p));
    I h=root(dec(18)+square(j.c)+2*square(j.d));
    // The outward conormal on the projected vertical side points left.
    I dw=square(square(w))*j.p*j.c;
    cout<<7;report(s);report(h);report(w);report(dw);report(0);report(v);cout<<endl;
}
static I error(int f,I x,I y){
    I u=f==12?x:lower(x,1-y);
    I d=f==8?frac(159,1000)*(1-y):
          (f==48?frac(47,100):frac(f==12?292:327,1000))*u;
    d=lower(frac(14,100),d);
    I v=f==8?frac(16,100):frac(f==12?30:51,100);
    I z=expI(-frac(9,25)*logI(d));
    I r=frac(243,1000)*z/square(d)+3*frac(23,100)*frac(11,100)*square(z)/d;
    return r*square(v*(y-x))/8;
}
static State advance(Check& job,State a,I x,int depth=0){
    assert(depth<20);
    auto split=[&](){
        auto b=advance(job,a,(a.s+x)/2,depth+1);
        return advance(job,b,x,depth+1);
    };
    if((x-a.s).b>frac(5,100).a || error(job.c.family,a.s,x).b>frac(15,1000).a)return split();
    try{
        auto b=job.step(a,x);
        sample(job.c,b);return b;
    }catch(Divide&){return split();}
}
static void advanceAxis(I x,I y,int depth=0){
    assert(depth<20);
    if(error(8,x,y).b>frac(15,1000).a){
        advanceAxis(x,(x+y)/2,depth+1);
        advanceAxis((x+y)/2,y,depth+1);
    }else axis(y);
}
int main(){
    init();
    separation();
    for(int f:{48,12,24}){
        Check job(f);
        auto curr=job.step(job.vertex(false),grid[1]);
        sample(job.c,curr);
        for(int i=2;i<=(f==12?20:19);i++){
            curr=advance(job,curr,grid[i]);
            cerr<<"samples "<<f<<" "<<i<<" total "<<job.solves<<endl;
        }
    }
    axis(grid[0]);
    for(int i=1;i<=19;i++)advanceAxis(grid[i-1],grid[i]);
}
