// Certified fourth-order estimates on regular edges. The driver prefixes
// the same interval, raw-data and endpoint definitions used by chord.cpp.
// Each array of Taylor coefficients uses divided derivatives in the
// indicated scale. The main comparison is equation (1.1) of fourth.tex.
namespace fourth {
using Row=array<I,5>;
inline bool zero(I x){return !x.a && !x.b;}
inline I over(I a,I b){return a.hull(b).hi();}
inline I hnorm(I a,I b,I c){return root(square(a)+2*square(b)+square(c)+dec(23)).hi();}

struct J {
    Row r[5];
    J()=default;
    explicit J(I x){r[0][0]=x;}
    Row& operator[](int i){return r[i];}
    const Row& operator[](int i)const{return r[i];}
    I val()const{return r[0][0];}
    J operator+(const J& b)const{
        J z;
        for(int i=0;i<5;i++)for(int j=0;j+i<5;j++)z[i][j]=r[i][j]+b[i][j];
        return z;
    }
    J operator-(const J& b)const{
        J z;
        for(int i=0;i<5;i++)for(int j=0;j+i<5;j++)z[i][j]=r[i][j]-b[i][j];
        return z;
    }
    J hull(const J& b)const{
        J z;
        for(int i=0;i<5;i++)for(int j=0;j+i<5;j++)z[i][j]=r[i][j].hull(b[i][j]);
        return z;
    }
    J operator*(I b)const{
        J z;
        for(int i=0;i<5;i++)for(int j=0;j+i<5;j++)z[i][j]=r[i][j]*b;
        return z;
    }
    J operator*(const J& b)const{
        J z;
        for(int i=0;i<5;i++)for(int j=0;j+i<5;j++){
            I c=r[i][j];if(zero(c))continue;
            for(int k=0;k+i+j<5;k++)for(int l=0;l+k+i+j<5;l++){
                if(!zero(b[k][l]))z[i+k][j+l]=z[i+k][j+l]+c*b[k][l];
            }
        }
        return z;
    }
    // Compose with the positive-degree parts of a and b.
    J compose(J a,J b)const{
        a[0][0]=b[0][0]=0;
        J z;
        for(int i=4;i>=0;i--){
            J t(r[i][4-i]);
            for(int j=3-i;j>=0;j--){t=t*b;t[0][0]=r[i][j];}
            z=z*a+t;
        }
        return z;
    }
    J map(Row f)const{
        J x=*this;x[0][0]=0;
        J z(f[4]);
        for(int i=3;i>=0;i--){z=z*x;z[0][0]=f[i];}
        return z;
    }
    J exponential()const{
        I e=expI(val());
        return map({e,e,e/2,e/6,e/24});
    }
};

// Log radius and argument by the complex logarithm.
array<J,2> polar_coordinates(J u,J v,bool need_angle){
    I x=u.val(),y=v.val(),rr=square(x)+square(y);
    enough(rr.a>0 && (!need_angle || x.a>0));
    u[0][0]=v[0][0]=0;
    J a=(u*x+v*y)*(1/rr),b=(v*x-u*y)*(1/rr);
    J l(logI(rr)/2),t(need_angle?atanI(y/x):I(0));
    J c=a,d=b;
    for(int i=1;i<=4;i++){
        I e=frac((i%2?1:-1),i);
        l=l+c*e;t=t+d*e;
        if(i<4){
            J h=c*a-d*b;
            d=c*b+d*a;c=h;
        }
    }
    return {l,t};
}

// Taylor transfer for the rectangular bulk polynomial. Local argument
// scales are divided by four to limit the largest intermediate values.
constexpr int degree=8;
using Wide=array<I,degree+1>;
using Big=array<Wide,degree+1>;

vector<Wide> high_cheb(I x,I d,int n){
    vector<Wide> t(n+1);
    t[0][0]=1;t[1][0]=x;t[1][1]=d;
    I z=1-square(x);
    enough(z.a>frac(1,200).b);
    I s=root(z);
    I theta=pi/2-atanI(x/s);
    for(int k=2;k<=n;k++){
        auto [a,b]=sc(k*theta);
        t[k][0]=clip(b,sym(1));
        t[k][1]=d*k*clip(a,sym(1))/s;
        for(int j=0;j+2<=degree && j+2<=k;j++){
            I v=(2*j+1)*d*x*t[k][j+1]-(k*k-j*j)*square(d)*t[k][j]/(j+1);
            t[k][j+2]=v/z/(j+2);
        }
    }
    return t;
}
Big sum_poly(const Polynomial& p,I x,I y,I dx,I dy){
    auto a=high_cheb(x,dx,p.ni),b=high_cheb(y,dy,p.nj);
    vector<Wide> rows(a.size());
    for(auto [i,j,c]:p.terms){
        for(int k=0;k<=degree;k++)rows[i][k]=rows[i][k]+c*b[j][k];
    }
    Big z;
    for(size_t i=0;i<a.size();i++){
        for(int u=0;u<=degree;u++)for(int v=0;u+v<=degree;v++)z[u][v]=z[u][v]+a[i][u]*rows[i][v];
    }
    return z;
}
int choose(int n,int k){
    int c=1;
    for(int i=1;i<=k;i++)c=c*(n+1-i)/i;
    return c;
}
Wide diffs(I x,I r){
    I d=I(x.rad(),x.rad())/r;
    enough(d.b<S);
    Wide z;z[0]=1;
    for(int i=1;i<=degree;i++)z[i]=d*z[i-1];
    for(int i=1;i<=degree;i++)z[i]=(i%2?sym(z[i]):I(0,z[i].b));
    return z;
}

J tight(const Polynomial& p,I x,I y,I dx,I dy){
    dx=dx/4;dy=dy/4;
    auto a=diffs(x,dx),b=diffs(y,dy);
    auto center=sum_poly(p,x.mid(),y.mid(),dx,dy),area=sum_poly(p,x,y,dx,dy);
    J h;
    for(int i=0;i<5;i++)for(int j=0;i+j<5;j++){
        I z;
        for(int u=i;u<=degree;u++)for(int v=j;u+v<=degree;v++){
            I d=u+v==degree?area[u][v]:center[u][v];
            z=z+d*a[u-i]*b[v-j]*(choose(u,i)*choose(v,j));
        }
        h[i][j]=z*(1<<(2*(i+j)));
    }
    return h;
}

// The explicit polar sum is smooth at each box here. A separate
// Taylor transfer avoids multiplying the errors of cancelling modes.
constexpr int N=6;
using V=array<I,N+1>;
using W=array<V,N+1>;

V wmode(I v,int n,int kind,I x){
    assert(0<=n && n<=3);
    V a;
    if(kind<0){
        a[0]=expI(v*x);
        for(int i=1;i<=N;i++)a[i]=a[i-1]*v/i;
    }else{
        auto [s,c]=sc(v*x);
        a[0]=kind?s:c;a[1]=v*(kind?c:-s);
        for(int i=2;i<=N;i++)a[i]=-square(v)*a[i-2]/(i*(i-1));
    }
    for(int k=0;k<n;k++){
        for(int i=N;i>=0;i--)a[i]=x*a[i]+(i?a[i-1]:I(0));
    }
    return a;
}
W prod(const W& a,const W& b){
    W z;
    for(int i=0;i<=N;i++)for(int j=0;j+i<=N;j++){
        I c=a[i][j];if(zero(c))continue;
        for(int k=0;k+i+j<=N;k++)for(int l=0;l+k+i+j<=N;l++){
            if(!zero(b[k][l]))z[i+k][j+l]=z[i+k][j+l]+c*b[k][l];
        }
    }
    return z;
}
W polar_wide(const Polar& p,I x,I y,I R){
    I rr=square(x)+square(y);
    enough(x.a>0 && rr.a>0);
    I l=logI(rr)/2,t=atanI(y/x);
    vector<V> a,b,rows(p.rad.size());
    for(auto [v,n,k]:p.rad)a.push_back(wmode(v,n,-1,l));
    for(auto [v,n,k]:p.ang)b.push_back(wmode(v,n,k,t));
    for(auto [i,j,c]:p.terms){
        for(int q=0;q<=N;q++)rows[i][q]=rows[i][q]+c*b[j][q];
    }
    W z;
    for(size_t i=0;i<a.size();i++){
        for(int u=0;u<=N;u++)for(int v=0;v+u<=N;v++)z[u][v]=z[u][v]+a[i][u]*rows[i][v];
    }
    // Expand log(1+w) where w=(r+i s)(du+i dv).
    I r=R*x/rr,s=-R*y/rr,f=1,g;
    W real,imag;
    for(int k=1;k<=N;k++){
        I d=r*f-s*g;g=s*f+r*g;f=d;
        I c=f,h=g;
        for(int j=0;j<=k;j++){
            I m=frac((k%2?1:-1)*choose(k,j),k);
            real[k-j][j]=c*m;imag[k-j][j]=h*m;
            I e=-h;h=c;c=e;
        }
    }
    W ans;
    for(int i=N;i>=0;i--){
        W col;
        for(int j=N-i;j>=0;j--){
            col=prod(col,imag);col[0][0]=z[i][j];
        }
        ans=prod(ans,real);
        for(int r=0;r<=N;r++)for(int s=0;r+s<=N;s++)ans[r][s]=ans[r][s]+col[r][s];
    }
    return ans;
}

J polar(const Polar& p,I x,I y,I R){
    auto a=diffs(x,R),b=diffs(y,R);
    auto center=polar_wide(p,x.mid(),y.mid(),R),area=polar_wide(p,x,y,R);
    J h;
    for(int i=0;i<5;i++)for(int j=0;i+j<5;j++){
        I z;
        for(int u=i;u<=N;u++)for(int v=j;u+v<=N;v++){
            I d=u+v==N?area[u][v]:center[u][v];
            z=z+d*a[u-i]*b[v-j]*(choose(u,i)*choose(v,j));
        }
        h[i][j]=z;
    }
    return h;
}

// Mean-value enclosure of the implicit scalar displacement. This is
// the root test from gradient.hpp before the first derivatives are taken.
I scalar(const Corner& c,I X,I Y){
    double w=0;
    for(int j=0;j<14;j++)w=c.W.guess(X.approx()-c.ax.approx()*w,Y.approx()-c.ay.approx()*w);
    assert(std::abs(w)<1);
    Z m=Z(w*double(S)),r=4*(X.rad()+Y.rad())+dec(9).b;
    I z(m,m),tube=z.inflate(r).hull(I());
    enough((X-c.ax*tube).a>0);
    C1 j=polar_first(c.W,X-c.ax*tube,Y-c.ay*tube);
    I der=1+c.ax*j.p+c.ay*j.q;
    enough((der-1).abs()<S*9/10);
    I residual=polar_first(c.W,X.mid()-c.ax*z,Y.mid()-c.ay*z).h-z;
    I delta=(residual+j.p*I().inflate(X.rad())+j.q*I().inflate(Y.rad()))/der;
    enough(delta.abs()<r);
    return z+delta;
}

J corner(const Corner& c,I x,I y,I R,int sign=1){
    I u=x-c.origin[0],v=sign*y-c.origin[1];
    I X=c.xu*u+c.xv*v,Y=c.yu*u+c.yv*v;
    I h=scalar(c,X,Y);
    J p=polar(c.W,X-c.ax*h,Y-c.ay*h,R)*(1/R);
    p[0][0]=0;
    I den=1+c.ax*p[1][0]+c.ay*p[0][1];
    enough(den.a>S/2);
    // w holds the increment of the implicit scalar divided by R.
    // Each homogeneous layer solves a scalar linear equation.
    J a,b,w;
    a[1][0]=c.xu;a[0][1]=sign*c.xv;
    b[1][0]=c.yu;b[0][1]=sign*c.yv;
    for(int n=1;n<=4;n++){
        J m=p.compose(a-w*c.ax,b-w*c.ay);
        for(int j=0;j<=n;j++)w[n-j][j]=m[n-j][j]/den;
    }
    J z=w*(c.invn*R);
    z[0][0]=c.origin[2]+c.gu*u+c.gv*v+c.invn*h;
    z[1][0]=z[1][0]+R*c.gu;z[0][1]=z[0][1]+R*c.gv*sign;
    return z;
}

vector<Row> chebyshev(I x,I d,int n){
    vector<Row> t(n+1);
    t[0][0]=1;t[1][0]=x;t[1][1]=d;
    enough(x.abs()<=S);
    for(int k=2;k<=n;k++){
        for(int j=0;j<=4;j++){
            I v;
            for(int i=0;i<=j;i++)v=v+t[k/2][i]*t[k-k/2][j-i];
            t[k][j]=2*v-t[k%2][j];
        }
        t[k][0]=clip(t[k][0],sym(1));
    }
    return t;
}

J polynomial(const Polynomial& p,I x,I y,I dx,I dy){
    auto a=chebyshev(x,dx,p.ni),b=chebyshev(y,dy,p.nj);
    vector<Row> rows(a.size());
    for(auto [i,j,c]:p.terms){
        for(int k=0;k<5;k++)rows[i][k]=rows[i][k]+c*b[j][k];
    }
    J z;
    for(size_t i=0;i<a.size();i++){
        for(int u=0;u<5;u++)for(int v=0;u+v<5;v++)z[u][v]=z[u][v]+a[i][u]*rows[i][v];
    }
    return z;
}


J outer0(const Face& f,I x,I y,I R,int skip){
    J z=tight(f.poly[0],(x-f.um)/f.ur,y/f.vr,R/f.ur,R/f.vr);
    for(int j=0;j<3;j++){
        if(j!=skip)z=z+corner(f.m[j],x,y,R);
        if(j)z=z+corner(f.m[j],x,y,R,-1)*I(f.id?-1:1);
    }
    return z;
}

// In the last ring the outer residual is small before multiplication
// by the radial switch. Tighten its lower coefficients on that box.
J outer(const Face& f,I x,I y,I R,int skip){
    J area=outer0(f,x,y,R,skip);
    if(skip<0)return area;
    J center=outer0(f,x.mid(),y.mid(),R,skip);
    auto a=diffs(x,R),b=diffs(y,R);
    J h;
    for(int i=0;i<5;i++)for(int j=0;i+j<5;j++){
        I z;
        for(int u=i;u<=4;u++)for(int v=j;u+v<=4;v++){
            I d=u+v==4?area[u][v]:center[u][v];
            z=z+d*a[u-i]*b[v-j]*(choose(u,i)*choose(v,j));
        }
        h[i][j]=z;
    }
    return h;
}

J cutoff(J z){
    I x=clip(z.val(),I(0,S)),b=clip(x*(1-x),I(0,S/4)),a=1-2*x;
    auto f=[](I t){return square(square(t))*t*(126+t*(-420+t*(540+t*(-315+70*t))));};
    I q=square(b),r=b*q;
    return z.map({f(x.lo()).hull(f(x.hi())),630*square(q),1260*r*a,
        1260*q*square(a)-840*r,630*b*a*square(a)-1890*q*a});
}

J ring(const Face& f,I x,I y,I R,int i,int k,J l){
    J h=corner(f.m[i],x,y,R),one(I(1)),ramp,pref(I(1)),angle;
    if(!k)return h;
    J u(x-f.m[i].origin[0]),v(y-f.m[i].origin[1]);
    u[1][0]=R;v[0][1]=R;
    if(i==0){
        J s=(l*I(-1)).exponential();
        if(f.id){pref=v*s*(1/f.c0);angle=pref*pref*I(2)-one;}
        else angle=(u*s-J(f.c0))*(2/(1-f.c0))-one;
    }else{
        J a=u*f.ca[i]-v*f.sa[i],b=u*f.sa[i]+v*f.ca[i];
        angle=polar_coordinates(a,b,true)[1]*(1/f.th[i]);
    }
    if(k%2){
        I a=f.knots[k-1],b=f.knots[k];
        ramp=cutoff((l-J(a))*(1/(b-a)));
    }
    if(k==7)h=h+ramp*outer(f,x,y,R,i);
    for(int j=0;j<3;j++)if(2*j+1<=k && k<=2*j+3){
        I a=f.knots[2*j],b=f.knots[2*j+3],c=(a+b)/2;
        J s=(l-J(c))*(2/(b-a));
        J e=((l-J(c))*I(8)+J(frac(11,4)*c)).exponential()*pref;
        if(k%2)e=e*(k==2*j+1?ramp:one-ramp);
        J p=polynomial(f.poly[1+3*i+j],clip(s.val(),sym(1)),angle.val(),frac(1,8),frac(1,8));
        h=h+e*p.compose(s*I(8),angle*I(8));
    }
    return h;
}

J raw(const Face& f,I x,I y,I R){
    J z;
    int seen=0;
    for(int i=0;i<3;i++){
        J a(x-f.m[i].origin[0]),b(y-f.m[i].origin[1]);
        a[1][0]=R;b[0][1]=R;
        I rr=square(a.val())+square(b.val());
        enough(rr.a>0);
        if(logI(rr).a>2*f.knots[7].b)continue;
        J l=polar_coordinates(a,b,false)[0];
        enough(!seen);
        for(int j=0;j<=8;j++){
            if(j && l.val().b<f.knots[j-1].a)continue;
            if(j<8 && l.val().a>f.knots[j].b)continue;
            J p=j==8?outer(f,x,y,R,-1):ring(f,x,y,R,i,j,l);
            z=seen?z.hull(p):p;seen++;
        }
    }
    return seen?z:outer(f,x,y,R,-1);
}
// Univariate Taylor coefficients in the normalized edge parameter.
struct Line {
    Row u;
    Line()=default;
    explicit Line(I x){u[0]=x;}
    I& operator[](int i){return u[i];}
    const I& operator[](int i)const{return u[i];}
    Line operator+(Line b)const{
        Line z; for(int i=0;i<5;i++)z[i]=u[i]+b[i];return z;
    }
    Line operator-(Line b)const{
        Line z; for(int i=0;i<5;i++)z[i]=u[i]-b[i];return z;
    }
    Line operator*(Line b)const{
        Line z;for(int i=0;i<5;i++)for(int j=0;i+j<5;j++)z[i+j]=z[i+j]+u[i]*b[j];
        return z;
    }
    Line operator*(I x)const{
        Line z;for(int i=0;i<5;i++)z[i]=u[i]*x;return z;
    }
    Line derivative()const{
        Line z;for(int i=1;i<5;i++)z[i-1]=i*u[i];return z;
    }
    Line div2(Line b)const{
        enough(absI(b[0]).a>0);
        Line z;
        for(int i=0;i<=2;i++){
            I t=u[i];for(int j=1;j<=i;j++)t=t-b[j]*z[i-j];
            z[i]=t/b[0];
        }
        return z;
    }
};
using Path=array<V3,5>;
Line projection(const Path& p,V3 n){
    Line z;for(int i=1;i<5;i++)z[i]=dot(p[i],n);return z;
}
// Evaluate the (a,b) partial of the polynomial h on a formal foot
// with zero constant term. Only the first 4-a-b degrees are certified.
Line restrict(const J& h,const Line& u,const Line& v,int a,int b){
    Line z;
    for(int i=4-b;i>=a;i--){
        Line y;
        for(int j=4-i;j>=b;j--){
            y=y*v;
            int f=1;
            for(int k=0;k<a;k++)f*=i-k;
            for(int k=0;k<b;k++)f*=j-k;
            y[0]=f*h[i][j];
        }
        z=z*u+y;
    }
    return z;
}

// Given the scaled spatial jets, restrict the corrected Hessian to
// the edge and return its second-order Taylor coefficient.
#ifdef FOURTH_DIAGNOSTICS
V3 signed_coefficient;
#endif
I measure(const Chart& f,J h,const Path& g,bool free){
    auto u=projection(g,f.F.u),v=projection(g,f.F.v),z=projection(g,f.F.n);
    auto b=restrict(h,u,v,1,1),c=restrict(h,u,v,0,2);
    I a;
    if(free){
        auto q=restrict(h,u,v,0,1);
        auto du=u.derivative(),dv=v.derivative(),dz=z.derivative();
        enough(absI(du[0]).a>frac(1,10).b);
        auto p=(dz-q*dv).div2(du);
        auto hxx=dz.derivative()-p*du.derivative()-q*dv.derivative()
            -b*du*dv*I(2)-c*dv*dv;
        a=hxx.div2(du*du)[2];
    }else a=restrict(h,u,v,2,0)[2];
#ifdef FOURTH_DIAGNOSTICS
    signed_coefficient={a,b[2],c[2]};
#endif
    return hnorm(a,b[2],c[2]);
}

I smaller(I x,I y){Z t=std::min(x.b,y.b);return {t,t};}
I distance_hi(const Chart& f,V3 G,V3 p){
    auto [u,v,h]=f.F.project(G-p);
    return root(square(u)+square(v)+dec(18)).hi();
}

J graph(const Chart& f,V3 X,I R){
    auto [u,v,h]=f.coordinates(X);
    J z=raw(*f.face,u,v,R);
    z[0][0]=0;
    return z*(1/R);
}

struct Arc {
    Check base;
    const Curve& c;
    int n=0,tries=0;
    I worst[3];
#ifdef FOURTH_DIAGNOSTICS
    V3 signed_second[3];
#endif
    Arc(int id):base(id),c(base.c){}

    struct Point{
        V3 X,G;
        I s;
        Point()=default;
        Point(const State& p):X(p.X),G(p.G),s(p.s){}
    };
    Point step(const Point& left,I b,int depth=0){
        assert(depth<24 && tries<50000);
        I a=left.s,h=b-a;
        assert(absI(h).a>0);
        auto halve=[&](){
            auto p=step(left,(a+b)/2,depth+1);
            return step(p,b,depth+1);
        };
        I lo=lower(a,b),hi=over(a,b);
        I d=c.family==12?frac(292,1000)*lo:
            (c.free?frac(47,100):frac(327,1000))*lower(lo,1-hi);
        I R=lower(frac(14,100),d)/8;
        if(h.abs()>R.b*3/4)return halve();
        int stage=0;
        try{
            tries++;
            // First predict the raw direction using the left point.
            Section start(c,left.X,false);
            V3 dX=solve(start.J,{0,0,1});
            I H=h.hull(I(0));
            V3 tube=left.X+H*dX;
            for(I& x:tube)x=x+sym(magnitude(h)*frac(3,100));
            J t[3];
            Mat M;
            V3 L{};
            auto set=[&](int i,const Chart& f){
                t[i]=graph(f,tube,R);
                V3 l=f.linear(t[i][1][0],t[i][0][1]);
                if(i<2)M[i]=l;else L=l;
            };
            set(0,c.B);
            if(c.free){set(1,c.A1);set(2,c.Y);}else M[1]={1,0,0};
            I coeff=dot(c.m,c.Y.F.n)/3;
            M[2]=c.m-coeff*L;
            stage=1;
            enough(absI(dot(M[0],cross(M[1],M[2]))).a>frac(1,10).b);
            Path X{},G{};
            // Check that the branch cannot exit the proposed tube.
            X[1]=solve(M,{0,0,1});
            V3 actual=left.X+H*X[1];
            for(int i=0;i<3;i++)enough(actual[i].a>tube[i].a && actual[i].b<tube[i].b);
            stage=2;
            G[1]=X[1]-(dot(L,X[1])/3)*c.Y.F.n;
            // For each higher degree the nonlinear forcings depend
            // only on the degrees already found. Reuse the Jacobian.
            auto forcing=[&](int i,const Chart& f,int k){
                auto u=projection(X,f.F.u),v=projection(X,f.F.v);
                J h=t[i];
                h[1][0]=h[0][1]=0;
                return restrict(h,u,v,0,0)[k];
            };
            for(int k=2;k<=4;k++){
                I e=forcing(0,c.B,k),a,y;
                if(c.free){a=forcing(1,c.A1,k);y=forcing(2,c.Y,k);}
                X[k]=solve(M,{e,a,-coeff*y});
                G[k]=X[k]+((y-dot(L,X[k]))/3)*c.Y.F.n;
            }
            V3 box=left.G+H*G[1];
            I high=frac(14,100).hi();
            auto support=[&](const Chart& f){
                high=smaller(high,distance_hi(f,box,A));
                if(c.family!=12)high=smaller(high,distance_hi(f,box,c.free?U0:D));
                auto [u,v,h]=f.coordinates(box);
                auto l=f.coordinates(A),r=f.coordinates(U0);
                if(c.free){
                    if(l[0].a>r[0].b)std::swap(l,r);
                    enough(u.a>l[0].b && u.b<r[0].a && v.a>0);
                    for(auto p:{l,r}){
                        I z=absI(u-p[0]);
                        enough(z.a>frac(2,100000).b || (v-p[1]).abs()<4*z.a);
                    }
                    if(f.id==2)enough(v.a>f.coordinates(U0)[1].b);
                }else{
                    enough(u.a>l[0].b);
                    if(c.family==24)enough(u.a>frac(8,100).b);
                }
            };
            support(c.B);
            if(c.free){support(c.A1);support(c.Y);}
            stage=3;
            I speed2=over(norm2(G[1]).lo(),(1/norm2(c.m)).lo());
            I ratio=2*expI(frac(59,25)*logI(high))/(R*square(R)*speed2);
            I val[3];
            auto check=[&](int i,const Chart& f){
                J j=c.free&&i<2?graph(f,box,R):t[i];
                val[i]=(measure(f,j,G,c.free)*ratio).hi();
#ifdef FOURTH_DIAGNOSTICS
                for(int k=0;k<3;k++)signed_second[i][k]=2*signed_coefficient[k]/(R*square(R));
#endif
                if(depth>10 && val[i].b>=frac(243,1000).a)cerr<<"cost "<<a<<" "<<b<<" "<<val[i]<<endl;
                enough(val[i].b<frac(243,1000).a);
            };
            check(0,c.B);
            if(c.free){check(1,c.A1);check(2,c.Y);}
            stage=4;
            // One interval Newton correction, using the validated tube.
            V3 end=left.X+h*X[1],z=midpoint(end);
            Section fix(c,z,false);
            V3 shift=solve(M,fix.errors(b));
            Point right;
            right.X=z+shift;
            right.G=fix.G+shift-(dot(L,shift)/3)*c.Y.F.n;
            right.s=b;
            for(int i=0;i<3;i++)worst[i]=over(worst[i],val[i]);
            n++;
            if(n%100==0)cerr<<"count "<<n<<" location "<<b<<" max "<<worst[0]<<endl;
            return right;
        }catch(Divide&){
            if(depth>=12)cerr<<"split "<<stage<<" "<<a<<" "<<b<<" "<<depth<<endl;
            return halve();
        }
    }
    Point start(bool end){
        return Point(base.startCone(base.vertex(end),grid[end?19:1]));
    }
    V3 refine(V3 x){
        for(int i=0;i<3;i++){
            Section z(c,midpoint(x),false);
            Mat m=z.regular(c,radius(x));
            x=z.X+solve(m,z.errors(frac(1,2)));
        }
        return x;
    }
    void run(){
        Point p=start(false);
        int e=c.free?10:(c.family==12?20:19);
        for(int i=2;i<=e;i++){
            p=step(p,grid[i]);
            cerr<<"front "<<c.family<<" "<<i<<" n "<<n<<" trials "<<tries<<" worst "<<worst[0]<<endl;
        }
        if(c.free){
            Point q=start(true);
            for(int i=18;i>=10;i--){
                q=step(q,grid[i]);
                cerr<<"back "<<c.family<<" "<<i<<" n "<<n<<" trials "<<tries<<" worst "<<worst[0]<<endl;
            }
            assert(p.s.a==S/2 && p.s.b==S/2 && q.s.a==S/2 && q.s.b==S/2);
            V3 x=refine(p.X),y=refine(q.X);
            assert(one_norm(x-y).b<dec(12).a);
            Section z(c,x,false);z.regular(c,dec(11));
        }
        cout<<"Family "<<c.family<<", "<<n<<" panels of "<<tries<<" attempts."<<endl;
        for(int i=0;i<(c.free?3:1);i++)cout<<"  "<<i<<" quotient below "<<long(worst[i].b*1000000000LL/S+1)<<"e-9."<<endl;
    }
};
struct Axis {
    int n=0;
    I worst;
    void step(I a,I b,int depth=0){
        assert(depth<22 && b.a>a.b);
        auto halve=[&](){
            step(a,(a+b)/2,depth+1);step((a+b)/2,b,depth+1);
        };
        if((b-a).b>frac(1,50).a || (b-a).b>(1-b).a/10)return halve();
        I w=faces[1].m[2].origin[1];
        I D=lower(frac(14,100),w*(1-b));
        I d=smaller(frac(14,100),w*(1-a));
        I R=D/8;
        try{
            J h=raw(faces[1],0,a.hull(b)*w,R);
            I price=hnorm(4*h[2][2],6*h[1][3],I())*expI(frac(59,25)*logI(d))/square(square(R));
            if(price.b>=frac(243,1000).a){
                if(depth>11)cerr<<"axis fail "<<a<<" "<<b<<" "<<price<<endl;
                return halve();
            }
            worst=over(worst,price);n++;
        }catch(Divide&){
            if(depth>11)cerr<<"axis divide "<<a<<" "<<b<<endl;
            return halve();
        }
    }
    void run(){
        for(int k=1;k<=19;k++){step(grid[k-1],grid[k]);cerr<<"axis "<<k<<" panels "<<n<<" max "<<worst<<endl;}
        cout<<"Axis, "<<n<<" panels, quotient below "<<long(worst.b*1000000000LL/S+1)<<"e-9."<<endl;
    }
};
}
#if !defined(FOURTH_LIBRARY) && !defined(FOURTH_DIAGNOSTICS)
int main(int argc,char** argv){
    assert(argc==2);
    int family=std::stoi(argv[1]);
    assert(family==0 || family==8 || family==12 || family==24 || family==48);
    init();separation();
    if(!family||family==8)fourth::Axis().run();
    for(int id:{48,24,12})if(!family||family==id)fourth::Arc(id).run();
}
#endif
