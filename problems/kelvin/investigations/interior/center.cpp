// Enclose all implicit corner roots throughout the two projected faces.
// The expanded chord hull is tested before a log-polar subdivision.
namespace center {
using fourth::V;
using fourth::W;
using fourth::N;
using fourth::over;
using fourth::wmode;
using fourth::diffs;
using fourth::choose;

W coefficients(const Polar& p,I L,I T){
    vector<V> rad,ang,rows(p.rad.size());
    for(auto [v,n,k]:p.rad)rad.push_back(wmode(v-1,n,-1,L));
    for(auto [v,n,k]:p.ang)ang.push_back(wmode(v,n,k,T));
    for(auto [i,j,c]:p.terms)
        for(int q=0;q<=N;q++)rows[i][q]=rows[i][q]+c*ang[j][q];
    W z;
    for(size_t i=0;i<rad.size();i++){
        for(int u=0;u<=N;u++)for(int v=0;v+u<=N;v++)
            z[u][v]=z[u][v]+rad[i][u]*rows[i][v];
    }
    return z;
}

struct Heights {
    int f,i;
    const Corner& c;
    const Polar& p;
    I slope,total,turn,rmax;
    const I C=frac(2,5),angle=frac(117,100);
    int panels=0,attempts=0;
    Heights(int a,int b):f(a),i(b),c(faces[a].m[b]),p(c.W){}

    void hull(){
        // Coordinates of vertices in the order of the five sides.
        V2 v[5];
        for(int j=0;j<5;j++){
            const int ord[2][5]={{2,1,0,1,2},{0,1,2,2,1}};
            auto P=faces[f].m[ord[f][j]].origin;
            v[j]={P[0],(j<3?1:-1)*P[1]};
        }
        I r;
        auto check=[&](V2 u){
            I dx=u[0]-c.origin[0],dy=u[1]-c.origin[1];
            V2 x={c.xu*dx+c.xv*dy,c.yu*dx+c.yv*dy};
            I len=norm(x);
            assert(x[0].a>(frac(47,100)*len).b);
            if(i)assert((faces[f].ca[i]*dx-faces[f].sa[i]*dy).a>0);
            r=over(r,len);
        };
        for(int j=0;j<5;j++){
            if(j!=(f?i:2-i))check(v[j]);
            V2 a=v[j],b=v[(j+1)%5],d=b-a;
            V2 w=V2{-d[1],d[0]},m=frac(1,2)*(a+b);
            for(int k:{-1,1})check(m+frac(26*k,1000)*w);
        }
        slope=root(square(c.ax)+square(c.ay)+dec(18)).hi();
        assert(slope.b<frac(175,1000).a);
        rmax=(r*(1+C*slope)).hi();
        assert(rmax.b<S && logI(rmax).a>-7*S);
        if(!i){
            for(auto [v,n,k]:p.ang)assert((n+k)%2==f);
        }
        cerr<<"type "<<f+1<<" index "<<i<<" radius "<<rmax<<" tilt "<<slope<<endl;
    }

    bool accept(I h,I a,I b){
        I value=(1+C*slope)*magnitude(h);
        I product=slope*root(square(a)+square(b)+dec(18));
        if(value.b>=C.a || product.b>=frac(9,10).a)return false;
        total=over(total,value);
        turn=over(turn,product);
        panels++;
        return true;
    }

    void tip(){
        auto pow=[](I x,int j){I y=1;while(j-->0)y=y*x;return y;};
        vector<V2> r,a;
        for(auto [v,n,k]:p.rad){
            assert(((v-1)*7).a>n*S);
            I e=expI(-7*(v-1)),l=pow(7,n);
            r.push_back({e*l,e*(v*l+n*pow(7,n-1))});
        }
        for(auto [v,n,k]:p.ang){
            I q=pow(angle,n);
            a.push_back({q,magnitude(v)*q+n*pow(angle,n-1)});
        }
        I h,x,y;
        for(auto [j,k,v]:p.terms){
            I u=magnitude(v);
            h=h+u*r[j][0]*a[k][0];
            x=x+u*r[j][1]*a[k][0];
            y=y+u*r[j][0]*a[k][1];
        }
        assert(accept(h,x,y));
    }

    void box(I L,I T,int depth=0){
        assert(depth<28 && attempts<30000);
        auto split=[&](){
            if(L.rad()>T.rad()){
                box(I(L.a,L.mid().a),T,depth+1);box(I(L.mid().a,L.b),T,depth+1);
            }else{
                box(L,I(T.a,T.mid().a),depth+1);box(L,I(T.mid().a,T.b),depth+1);
            }
        };
        if(L.rad()>S/2 || T.rad()>S/2)return split();
        attempts++;
        auto a=diffs(L,I(1)),b=diffs(T,I(1));
        auto mid=coefficients(p,L.mid(),T.mid()),all=coefficients(p,L,T);
        auto value=[&](int i,int j){
            I z;
            for(int u=i;u<=N;u++)for(int v=j;u+v<=N;v++){
                I d=u+v==N?all[u][v]:mid[u][v];
                z=z+d*a[u-i]*b[v-j]*(choose(u,i)*choose(v,j));
            }
            return z;
        };
        I h=value(0,0),x=h+value(1,0),y=value(0,1);
        if(!accept(h,x,y)){
            if(depth>=19)cerr<<"failed "<<L<<" "<<T<<" "<<h<<" "<<x<<" "<<y<<endl;
            return split();
        }
    }

    void run(){
        hull();tip();
        box(I(-7*S,logI(rmax).b),sym(angle));
        auto upper=[](I x){return long(x.b*1000000000LL/S+1);};
        cout<<"F"<<f+1<<" corner "<<i<<", "<<panels<<" regions, radius below "<<upper(rmax)
            <<"e-9, size below "<<upper(total)<<"e-9, derivative product below "<<upper(turn)<<"e-9."<<endl;
    }
};

// Check the unshifted F1 feet on the regular free arc. The inverse shift
// uses only the F2 gradient along the corrected curve, whose projected
// F2 foot is the same. The provisional raw equations on a positive half
// may therefore be checked before imposing the reflected convention.
struct RawFoot {
    Check base{48};
    int count=0;
    I least=1;

    State advance(State p,I s,int depth=0){
        assert(depth<22);
        auto cut=[&](){
            auto a=advance(p,(p.s+s)/2,depth+1);
            return advance(a,s,depth+1);
        };
        I L=base.c.speed*absI(s-p.s);
        if(L.b>frac(1,100).a)return cut();
        try{
            auto [x,y,h]=base.c.Y.coordinates(p.G);
            C1 h2=gradient(*base.c.Y.face,x+sym(L),y+sym(L));
            // N2, U2, V2 are orthonormal. This also gives a strictly
            // positive lower bound on the spatial residual gradient.
            I B=root(1+square(h2.p)+square(h2.q));
            I R=L*(1+B/2);
            I clearance=lower(p.X[0],p.X[1])-R;
            if(clearance.a<=0)return cut();
            State q=base.step(p,s);
            least=lower(least,clearance);
            count++;
            if(count%100==0)cerr<<"raw feet "<<count<<" s "<<s<<endl;
            return q;
        }catch(Divide&){
            return cut();
        }
    }
    void run(){
        State p=base.startCone(base.vertex(false),grid[1]);
        for(int i=2;i<=10;i++){
            p=advance(p,grid[i]);cerr<<"raw front "<<i<<" total "<<count<<endl;
        }
        State q=base.startCone(base.vertex(true),grid[19]);
        for(int i=18;i>=10;i--){
            q=advance(q,grid[i]);cerr<<"raw back "<<i<<" total "<<count<<endl;
        }
        assert(one_norm(p.X-q.X).b<dec(12).a);
        Section z(base.c,p.X,false);
        z.regular(base.c,dec(11));
        cout<<"Free raw first-type feet, "<<count<<" panels, second coordinate above "
            <<long(least.a*1000000000LL/S)<<"e-9."<<endl;
    }
};

// The three free-profile intervals in graph coordinates are the open
// ranges between the projections of A and U. The two first-type
// intervals touch only at U. Graph identities at vertices follow from
// the orthonormal frame formulas, independently of interval widths.
void coordinates(){
    for(int i=0;i<2;i++){
        const auto& c=faces[i].m;
        for(int j:{1,2})assert(c[j].origin[1].a>frac(159,1000).b);
        assert(expI(faces[i].knots[7]).b<frac(7,100).a);
        for(auto [a,b,v]:faces[i].poly[0].terms)assert(b%2==i);
    }
    const auto& a=faces[0].m;
    assert(a[0].origin[0].b<a[1].origin[0].a);
    assert(a[1].origin[0].b<a[2].origin[0].a);
    assert(faces[1].m[1].origin[0].a>frac(8,100).b);
    for(int id:{12,24,48}){
        Curve c(id);
        assert(dot(c.m,c.first).a>0);
        assert(dot(c.m,c.last()).a>0);
    }
}

void join(){
    gauge::Continue c(24);
    auto p=c.first(false);
    for(int i=2;i<=19;i++){
        p=c.advance(p,grid[i]);cerr<<"mirror 24 "<<i<<" panels "<<c.accepted<<endl;
    }
    State q=c.base.startCone(c.base.vertex(true),grid[19]);
    assert(p.p.s.a==q.s.a && p.p.s.b==q.s.b);
    assert(one_norm(p.p.X-q.X).b<dec(12).a);
    Section z(c.c,p.p.X,false);
    z.regular(c.c,dec(11));
    cout<<"Mirror 24, common nonsingular Jacobian at .994 after "<<c.accepted<<" regular panels."<<endl;
}
}
int main(){
    init();separation();
    assert(sc(frac(109,100))[1].b<frac(47,100).a);
    assert(sc(frac(71,1000))[0].a>frac(7,100).b);
    for(int f:{0,1})for(int i=0;i<3;i++)center::Heights(f,i).run();
    center::coordinates();
    center::join();
    center::RawFoot().run();
}
