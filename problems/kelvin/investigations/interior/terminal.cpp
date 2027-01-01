// A desingularized continuation in u=t^(nu-1) for the terminal arcs.
namespace ends {
I norm_jet(Jet j){return root(square(j.c)+2*square(j.d)+square(j.e)+dec(18)).hi();}
I mx(I a,I b){return a.hull(b).hi();}
I mag3(V3 a){return mx(magnitude(a[0]),mx(magnitude(a[1]),magnitude(a[2])));}
V3 ball(V3 a,I r){for(I& x:a)x=x+sym(r);return a;}

struct Range {
    I t,tau,w,high,logt;
    bool tip;
    Range(I lo,I hi){
        assert(lo.a>=0 && hi.b>0 && hi.b<=frac(6,1000).b);
        t=lo.hull(hi);
        tip=!lo.a;
        high=logI(t.hi());
        if(!tip)logt=logI(t);
        tau=tip?I(0,expI((nu-1)*high).b):expI((nu-1)*logt);
        w=expI((nu-frac(164,100))*high).hi();
    }
    // Polar sum after division by t^nu. The inputs are tangent-plane
    // coordinates about the vertex in units of t.
    Jet polar(const Polar& W,I x,I y)const{
        enough(x.a>0);
        I rr=square(x)+square(y),ir=1/rr,X=x*ir,Y=y*ir;
        enough(rr.b<S);
        Jet l(logI(rr)/2,X,Y,square(Y)-square(X),-2*X*Y,square(X)-square(Y));
        Jet a(atanI(y/x),-Y,X,2*X*Y,square(Y)-square(X),-2*X*Y);
        vector<V3> rad(W.rad.size()),ang(W.ang.size()),rows(rad.size());
        auto power=[](I z){return array<I,6>{0,0,1,z,square(z),z*square(z)};};
        auto L=power((tip?high:logt)+l.h),T=power(a.h);
        int i=0;
        for(auto [v,p,k]:W.rad){
            I delta=v-nu;
            I e;
            if(delta.a<=0){
                assert(v.a==nu.a && v.b==nu.b && !p);
                e=expI(v*l.h);
            }else{
                if(tip)assert((delta*(-high-l.h)).a>p*S);
                e=expI(v*l.h+delta*(tip?high:logt));
            }
            auto one=[&](int j){
                I b=e*L[j];
                return tip&&delta.a>0?b.hull(I()):b;
            };
            assert(0<=p && p<=3);
            I f=one(p+2),g=one(p+1),h=one(p);
            rad[i++]={f,v*f+p*g,square(v)*f+(2*p)*v*g+(p*(p-1))*h};
        }
        i=0;
        for(auto [v,p,k]:W.ang){
            assert(0<=p && p<=3);
            auto [s,c]=sc(v*a.h);
            I f=k?s:c,g=k?c:-s;
            ang[i++]=V3{f*T[p+2],v*g*T[p+2]+p*f*T[p+1],
                -square(v)*f*T[p+2]+(2*p)*v*g*T[p+1]+(p*(p-1))*f*T[p]};
        }
        for(auto [i,j,u]:W.terms)rows[i]=rows[i]+u*ang[j];
        Jet z;
        for(size_t i=0;i<rad.size();i++){
            auto [f,g,h]=rad[i];auto [u,v,w]=rows[i];
            z=z+Jet(f*u,g*u,f*v,h*u,g*v,f*w);
        }
        return z.lift(l,a);
    }

    Jet core(const Corner& c,Jet u,Jet v)const{
        Jet X=c.xu*u+c.xv*v,Y=c.yu*u+c.yv*v;
        I ax=c.ax*tau,ay=c.ay*tau;
        I r=frac(1,10);
        auto F=[&](I z){return polar(c.W,X.h-ax*z,Y.h-ay*z);};
        Jet j=F(sym(r));
        I den=1+ax*j.p+ay*j.q;
        enough(den.a>S/2);
        I z=F(0).h/den;
        enough(z.abs()<r.a);
        j=F(z);
        den=1+ax*j.p+ay*j.q;
        enough(den.a>S/2);
        Jet W(z);
        for(int k=0;k<2;k++){
            Jet e=j.lift(X-ax*W,Y-ay*W)-W;
            e.h=0;
            W=W+e*(1/den);
        }
        return W*c.invn;
    }
    Jet ring(const Face& f,Jet x,Jet y,int i,int k,Jet l)const{
        if(!k)return Jet();
        assert(k<=4 && !tip);
        Jet one(I(1)),pref(I(1)),angle,ramp,h;
        if(i==0){
            Jet r=(x*x+y*y).log()*frac(1,2);
            if(f.id){
                pref=y.divide(r.exp())*(1/f.c0);
                angle=pref*pref*I(2)-one;
            }else angle=(x.divide(r.exp())-f.c0)*(2/(1-f.c0))-one;
        }else{
            Jet p=f.ca[i]*x-f.sa[i]*y,q=f.sa[i]*x+f.ca[i]*y;
            enough(p.h.a>0);
            angle=q.divide(p).atan()*(1/f.th[i]);
        }
        enough(angle.h.abs()<S);
        if(k%2){
            I a=f.knots[k-1],b=f.knots[k];
            Jet z=(l-a)*(1/(b-a));
            I v=clip(z.h,I(0,S)),w=clip(v*(1-v),I(0,S/4));
            auto cut=[](I x){
                return square(square(x))*x*(126+x*(-420+x*(540+x*(-315+70*x))));
            };
            ramp=z.map(cut(v.lo()).hull(cut(v.hi())),630*square(square(w)),2520*w*w*w*(1-2*v));
        }
        for(int j=0;j<2;j++)if(2*j+1<=k && k<=2*j+3){
            I a=f.knots[2*j],b=f.knots[2*j+3],c=(a+b)/2;
            Jet s=(l-c)*(2/(b-a));
            s.h=clip(s.h,sym(1));
            Jet weight=(I(8)*(l-c)+Jet(frac(11,4)*c-nu*logt)).exp()*pref;
            if(k%2)weight=weight*(k==2*j+1?ramp:one-ramp);
            h=h+weight*f.poly[1+3*i+j](s,angle);
        }
        return h;
    }

    // h stores the height difference divided by t, first partials are
    // unscaled and second partials are multiplied by t^(2-nu).
    Jet raw(const Face& f,int i,I x,I y)const{
        const auto& c=f.m[i];
        Jet u(x,1,0),v(y,0,1);
        Jet H=core(c,u,v);
        I rr=square(x)+square(y);
        enough(rr.a>0 && rr.b<S);
        if(tip){
            enough((high+logI(rr)/2).b<f.knots[0].a);
        }else{
            Jet l=(u*u+v*v).log()*frac(1,2)+Jet(logt);
            enough(l.h.b<f.knots[4].a);
            int n=0;
            Jet a;
            for(int k=0;k<=4;k++){
                if(k && l.h.b<f.knots[k-1].a)continue;
                if(l.h.a>f.knots[k].b)continue;
                Jet z=l;
                if(k)z.h=clip(z.h,f.knots[k-1].hull(f.knots[k]));
                Jet p=ring(f,u,v,i,k,z);
                a=n?a.hull(p):p;n++;
            }
            assert(n);
            H=H+a;
        }
        return {c.gu*x+c.gv*y+tau*H.h,c.gu+tau*H.p,c.gv+tau*H.q,H.c,H.d,H.e};
    }
    Jet eval(const Chart& f,int i,V3 X)const{
        auto [x,y,z]=f.F.project(X);return raw(*f.face,i,x,y);
    }
};

struct Arc {
    Check base;
    const Curve& c;
    bool end;
    int B,Ai,Y;
    V3 m,d0;
    int panels=0,splits=0;
    Z worst[3]={};
    Arc(int id,bool e):base(id),c(base.c),end(e){
        B=id==12?2:(id==24?int(e):(e?1:2));
        Ai=int(e);Y=e?2:1;
        m=I(e?-1:1)*c.m;
        d0=I(e?-1:1)*base.vertex(e).d;
        if(c.free){
            const auto& a=c.Y.face->m[Y];
            V3 L=c.Y.linear(a.gu,a.gv);
            d0=d0+(dot(L,d0)/2)*c.Y.F.n;
        }
    }
    struct System {
        V3 X,G,r;
        Mat J;
        Jet b,a,y;
        System(const Arc& o,const Range& t,V3 x):X(x),G(x){
            auto& c=o.c;
            b=t.eval(c.B,o.B,x);
            J[0]=c.B.linear(b.p,b.q);
            r[0]=b.h-dot(c.B.F.n,x);
            J[2]=o.m;
            if(c.free){
                a=t.eval(c.A1,o.Ai,x);
                y=t.eval(c.Y,o.Y,x);
                J[1]=c.A1.linear(a.p,a.q);
                r[1]=a.h-dot(c.A1.F.n,x);
                G=G+((y.h-dot(c.Y.F.n,x))/3)*c.Y.F.n;
                J[2]=o.m-(dot(o.m,c.Y.F.n)/3)*c.Y.linear(y.p,y.q);
            }else{
                J[1]={1,0,0};r[1]=-x[0];
            }
            r[2]=1-dot(o.m,G);
            enough(absI(dot(J[0],cross(J[1],J[2]))).a>frac(1,10).b);
        }
    };
    void test(const Range& t,const System& z){
        Z accepted[3]={};
        V3 dx=solve(z.J,{0,0,1});
        V3 dd=solve(z.J,{c.B.quadratic(z.b,dx),c.free?c.A1.quadratic(z.a,dx):I(0),
                  c.free?-dot(m,c.Y.F.n)*c.Y.quadratic(z.y,dx)/3:I(0)});
        V3 d=dx;
        if(c.free){
            V3 L=c.Y.linear(z.y.p,z.y.q);
            dd=dd+((c.Y.quadratic(z.y,dx)-dot(L,dd))/3)*c.Y.F.n;
            d=d-(dot(L,dx)/3)*c.Y.F.n;
        }
        auto face=[&](const Chart& f,int i,int j,Jet h){
            auto [x,y,tangent]=f.F.project(z.G);
            const auto& p=f.face->m[i];
            if(c.free){
                int op=j==0?(end?2:1):(j==1?(end?0:1):(end?1:2));
                const auto& other=f.face->m[op];
                I gap=other.origin[0]-p.origin[0];
                enough((gap*x).a>0 && 2*(t.t*x).abs()+frac(2,100000).b<absI(gap).a);
                enough(4*absI(x).a>y.abs());
                if(i)enough((p.origin[1]+t.t*y).a>0);
                else enough(y.a>0);
                if(j==2){
                    if(end)enough(y.a>0);
                    else enough((p.origin[1]+t.t*y).a>f.face->m[2].origin[1].b);
                }
                enough(absI(dot(f.F.u,d)).a>frac(1,10).b);
                h=f.correct(h,d,dd);
            }else{
                if(c.family==12||end)enough(x.a>0);
                else enough((p.origin[0]+t.t*x).a>f.coordinates(A)[0].b);
                if(c.family==24)enough((p.origin[0]+t.t*x).a>frac(8,100).b);
            }
            I radius=norm(V2{x,y});
            I bound=t.w*expI(frac(9,25)*logI(radius))*norm_jet(h);
            enough(bound.b<frac(j==2||c.family==24?225:149,1000).a);
            accepted[j]=bound.b;
        };
        face(c.B,B,0,c.free?t.eval(c.B,B,z.G):z.b);
        if(c.free){
            face(c.A1,Ai,1,t.eval(c.A1,Ai,z.G));face(c.Y,Y,2,z.y);
        }
        for(int i=0;i<3;i++)worst[i]=std::max(worst[i],accepted[i]);
    }
    V3 panel(I a,I b,V3 left,int depth=0){
        assert(depth<24);
        auto halve=[&](){
            ++splits;
            I m=(a+b)/2;
            V3 q=panel(a,m,left,depth+1);
            return panel(m,b,q,depth+1);
        };
        if(!a.a && b.b>frac(1,5000).a)return halve();
        if(a.a && (b-a).b>a.a/9)return halve();
        Range t(a,b);
        try{
            V3 x=midpoint(left);
            System trial(*this,t,x);
            V3 y=x+solve(trial.J,trial.r);
            x=midpoint(y);
            I r=mx(mag3(y-x)*2,mag3(left-x)*frac(11,10))+dec(9);
            enough(r.b<frac(1,200).a);
            System tube(*this,t,ball(x,r));
            V3 e=System(*this,t,x).r;
            V3 q=x+solve(tube.J,e);
            enough(mag3(q-x).b<r.a);
            V3 right=x+solve(tube.J,System(*this,Range(b,b),x).r);
            enough(mag3(right-x).b<r.a);
            System z(*this,t,q);
            test(t,z);
            panels++;
            return right;
        }catch(Divide&){
            if(depth>17)cerr<<"split "<<c.family<<" "<<end<<" "<<a<<" "<<b<<" "<<depth<<endl;
            return halve();
        }
    }
    void compare(V3 x){
        // At t=.006 compare the six raw quantities in the two unrelated
        // scalar implementations. Use an actual fixed point in space as
        // the argument of both. It need not be on the curve.
        I t=grid[1],scale=expI((2-nu)*logI(t));
        V3 p=end?(c.free?U0:A):c.start;
        Range w(t,t);
        auto common=[](I a,I b){
            assert(a.a<=b.b && b.a<=a.b);
            assert(a.rad()<dec(7).a && b.rad()<dec(7).a);
        };
        auto one=[&](const Chart& f,int i){
            Jet j=w.eval(f,i,x),k=f.point(p+t*x);
            for(int a=0;a<3;a++)common(f.coordinates(p)[a],f.face->m[i].origin[a]);
            common(f.face->m[i].origin[2]+t*j.h,k.h);
            common(j.p,k.p);common(j.q,k.q);
            common(j.c,scale*k.c);common(j.d,scale*k.d);common(j.e,scale*k.e);
        };
        one(c.B,B);
        if(c.free){one(c.A1,Ai);one(c.Y,Y);}
    }
    void run(){
        V3 last=panel(0,grid[1],d0);
        compare(midpoint(last));
        cout<<"Family "<<c.family<<" end "<<int(end)<<", "<<panels<<" panels, "<<splits<<" splits."<<endl;
        for(int j=0;j<(c.free?3:1);j++)cout<<"  Sheet "<<j<<" weighted Hessian below "<<long(worst[j]*1000000000LL/S+1)<<"e-9."<<endl;
    }
};

void axis(){
    I w=faces[1].m[2].origin[1],x=0;
    Z worst=0;
    int count=0;
    for(int j=1;j<=64;j++){
        I y=grid[1]*j/64;
        Range t(x,y);
        Jet h=t.raw(faces[1],2,0,-w);
        h.e=0;
        I bound=t.w*expI(frac(9,25)*logI(w))*norm_jet(h);
        assert(bound.b<frac(225,1000).a);
        worst=std::max(worst,bound.b);
        count++;
        x=y;
    }
    cout<<"Axis, "<<count<<" panels, weighted Hessian below "<<long(worst*1000000000LL/S+1)<<"e-9."<<endl;
}
}
int main(){
    init();separation();
    assert(nu.a>frac(164,100).b && nu.b<2*S);
    for(auto& f:faces)assert(expI(f.knots[7]).b<frac(7,100).a);
    ends::axis();
    for(int f:{12,24,48}){
        for(int end=0;end<=(f!=12);end++){
            cerr<<"begin "<<f<<" "<<end<<endl;
            ends::Arc(f,end).run();
        }
    }
}
