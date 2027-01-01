// Integrate x dot eta ds directly in the edge gauge.
// Shared raw root and gradient operations are attached by area.py.
struct Site {
    State point;
    V3 D[3];  // reference position crossed with the appropriate normal
};
static V3 offset(int f,V3 x){
    if(f==1)return x-V3{frac(1,2),frac(1,2),frac(1,2)};
    if(f==2)return x-V3{0,0,1};
    return x;
}
static I clipdist(int family,I x,I y){
    if(x.a>y.a)std::swap(x,y);
    if(family==12)return lower(frac(14,100),frac(292,1000)*x);
    I scale=family==24?frac(327,1000):frac(47,100);
    return lower(frac(14,100),scale*lower(x,1-y));
}
static const I R0=frac(11,10),cut=frac(6,1000);
static void print_interval(int family,int j,int f,I u){
    auto floor=[](Z z){
        assert(mag(z)<3*S);
        z*=1000000000000LL;
        return long(z/S-(z%S<0));
    };
    cout<<family<<" "<<j<<" "<<f<<" "<<floor(u.a)<<" "<<-floor(-u.b)<<endl;
}

struct Integral {
    Check job;
    const Curve& c;
    int id,N,n=0;
    I V,termSum[3],regularSum[3],err[3];
    Integral(int f):job(f),c(job.c),id(f),N(f==12?112:192),V(c.speed){}
    int kind(int j)const{
        if(id==12)return j==0?0:2;
        if(id==24)return j==0?1:2;
        return j==2?1:0;
    }
    int count()const{return c.free?3:2;}
    void assign(Site& y,int j,V3 normal)const{
        V3 delta=offset(kind(j),y.point.G);
        assert(norm2(delta).b<square(R0).a);
        y.D[j]=cross(delta,normal);
        assert(dot(y.D[j],y.point.d).a>0);
    }
    Site corner(bool end)const{
        Site y{};y.point=job.vertex(end);
        auto locked=[](const Chart& t,int f,int j){
            auto& p=faces[f].m[j];
            return unit(t.linear(p.gu,p.gv));
        };
        if(id==12)assign(y,0,I(-1)*locked(c.B,0,2));
        if(id==24)assign(y,0,locked(c.B,1,end?1:0));
        if(c.free){
            assign(y,0,locked(c.B,0,end?1:2));
            assign(y,1,I(-1)*locked(c.A1,0,end?1:0));
            assign(y,2,locked(c.Y,1,end?2:1));
        }else assign(y,1,V3{1,0,0});
        return y;
    }
    Site at(const Site& a,I s){
        Site y{};y.point=job.step(a.point,s,true);
        auto sheet=[&](const Chart& f){
            C1 u=f.first(y.point.G);
            Jet h(u.h,u.p,u.q);
            if(c.free)h=f.correct(h,y.point.d,V3{});
            return f.normal(h);
        };
        assign(y,0,I(id==12?-1:1)*sheet(c.B));
        if(c.free){
            assign(y,1,I(-1)*sheet(c.A1));
            assign(y,2,sheet(c.Y));
        }else assign(y,1,V3{1,0,0});
        return y;
    }
    I factor(I d,int f)const{
        // Third derivatives of D=(G-site) cross n, and of G.
        I z=expI(-frac(9,25)*logI(d));
        I H2=frac(f==0?149:225,1000)*z;
        I Hq=frac(id==24?225:149,1000)*z;
        I H3=frac(11,100)*z/d,H4=frac(243,1000)*z/square(d);
        I K=frac(c.free?224:125,100)*norm(c.m)*V;
        I g2=K*square(V)*Hq;
        I g3=K*(V*square(V)*H3+3*Hq*V*g2);
        I p=H2*V,q=H3*square(V)+H2*g2;
        I r=H4*V*square(V)+3*H3*V*g2+H2*g3;
        I n1=p,n2=q+3*square(p),n3=r+9*p*q+36*p*square(p);
        if(f==2)n1=n2=n3=I();
        I D1=V+R0*n1,D2=g2+2*V*n1+R0*n2;
        I D3=g3+3*g2*n1+3*V*n2+R0*n3;
        return ((V*D3+D1*g3)/576 + D2*g2/24).hi();
    }
    Site panel(const Site& a,I s,int depth=0){
        assert(depth<20);
        I x=a.point.s,h=absI(s-x),mid=(x+s)/2;
        assert(h.a>0);
        auto halve=[&](){
            auto m=panel(a,mid,depth+1);
            return panel(m,s,depth+1);
        };
        I d=clipdist(id,x,s);
        I price[3];
        for(int j=0;j<count();j++){
            price[j]=factor(d,kind(j))*square(square(h));
        }
        Site m,b;
        try{m=at(a,mid); b=at(m,s);}
        catch(Divide&){return halve();}
        V3 dx=b.point.G-a.point.G;
        V3 midG=m.point.G-frac(1,2)*(a.point.G+b.point.G);
        for(int j=0;j<count();j++){
            V3 mean=frac(1,2)*(a.D[j]+b.D[j]);
            I estimate=dot(mean,dx)+frac(2,3)*(dot(m.D[j]-mean,dx)-dot(midG,b.D[j]-a.D[j]));
            regularSum[j]=regularSum[j]+estimate;
            err[j]=err[j]+price[j];
        }
        ++n;
        return b;
    }
    Site terminals(bool end){
        Site a=corner(end);
        int sign=end?-1:1;
        for(int i=1;i<=N;i++){
            I x=I(end)+sign*cut*i/N;
            Site b=at(a,x);
            for(int j=0;j<count();j++){
                I val=dot(frac(1,2)*(a.D[j]+b.D[j]),b.point.G-a.point.G);
                termSum[j]=termSum[j]+sign*val;
            }
            a=b;
        }
        I L=cut*V,d=clipdist(id,a.point.s,a.point.s);
        I integral=L*expI(-frac(9,25)*logI(d))/frac(64,100);
        for(int j=0;j<count();j++){
            int f=kind(j);
            I B=f==2?I():frac(f==0?149:225,1000);
            err[j]=err[j]+L*(L+R0*B*integral)/(2*N);
        }
        return a;
    }
    Site half(bool end){
        auto a=terminals(end);
        I l=cut;
        while(l.b<S/2){
            I r=lower(2*l,frac(1,2));
            // Keep the last knot exact. Intermediate lower dyadics define
            // valid new subdivision points independent of their purpose.
            assert(r.a>l.b);
            I start=end?1-l:l,stop=end?1-r:r;
            I d=clipdist(id,start,stop),h=absI(stop-start);
            I C=factor(d,1);
            int steps=1;
            while((C*square(square(h/steps))*steps).b>dec(8).a || (h/steps).b>frac(4,100).a)
                ++steps;
            for(int i=1;i<=steps;i++){
                I x=i==steps?stop:start+(stop-start)*i/steps;
                a=panel(a,x);
            }
            l=r;
        }
        if(id==12){
            I x=frac(1,2);
            I C=factor(frac(14,100),1);
            int steps=12;
            while((C*square(square(x/steps))*steps).b>dec(8).a)++steps;
            for(int i=1;i<=steps;i++)a=panel(a,i==steps?I(1):x+x*i/steps);
        }
        return a;
    }
    void run(){
        // Only use orientations after all measurements on one half.
        auto a=half(false);
        if(id!=12){
            I left[3];
            for(int j=0;j<count();j++){
                left[j]=regularSum[j];regularSum[j]=I();
            }
            auto b=half(true);
            assert(one_norm(a.point.G-b.point.G).b<dec(11).a);
            for(int j=0;j<count();j++)regularSum[j]=left[j]-regularSum[j];
        }
        for(int j=0;j<count();j++)print_interval(id,j,kind(j),termSum[j]+regularSum[j]+sym(err[j]));
        cerr<<"family "<<id<<" terminal steps "<<N*(id==12?1:2)<<" regular panels "<<n
            <<" solves "<<job.solves<<endl;
    }
};
int main(){
    init();separation();
    assert(norm(U0-A).a>frac(483,1000).b);
    assert((frac(3,2)-ak-bk).a>(frac(327,1000)*root(3)).b);
    for(int f:{12,24,48})Integral(f).run();
}
