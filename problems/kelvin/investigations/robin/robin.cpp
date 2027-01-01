#include "raw.hpp"
#include <iomanip>
using std::cout;
using std::cerr;
using std::endl;
using std::string;

static constexpr int count=20;
static const char *labels[]={"12","24","b","2","a","flat12","flat24"};
static I knots[count+1];
struct Target { I q,v; };
static Target target[7][count];
static bool extended=false,speeds=false,debug=false;
static int total=0;
static I invsqrt3,V;
static void init(){
    read_geometry();
    invsqrt3=1/root(3);
    V=frac(51,100);
    for(I& x:knots)x=readI();
    for(int j=0;j<7;j++)
        for(int i=(j==0 || j==5)?0:1;i<19;i++){
            I a=readI(),b=readI(),c=readI(),d=readI();
            target[j][i]={I(a.a,b.b),I(c.a,d.b)};
        }
    assert(std::cin);
    assert(bk.a>frac(29,100).b && bk.b<frac(30,100).a);
    assert(ak.a>frac(63,100).b && ak.b<frac(64,100).a);
    assert(norm(U0-A).a>frac(48,100).b && norm(U0-A).b<frac(49,100).a);
}

struct Bounds{
    I H,D3,D4;
    Bounds(I d,bool fourth=true){
        assert(d.a>0);
        I base=expI(-frac(9,25)*logI(d.lo()));
        H=(frac(23,100)*base).hi();
        D3=(frac(11,100)*base/d.lo()).hi();
        if(fourth)D4=(frac(243,1000)*base/square(d.lo())).hi();
    }
    I robin2()const{
        return (frac(116,100)*(D4+30*H*D3+168*H*H*H)).hi();
    }
    I speed2(I m,I v)const{
        return (2*v*v*v*square(m)*9*square(H)+v*v*m*(3*D3+45*square(H))).hi();
    }
};
struct Point {
    I s;V3 position,velocity;
    I speed,q[7];
};
static I lower(I x,I y){return I(std::min(x.a,y.a),std::min(x.a,y.a));}

static const I weld0=dec(14),weld1=dec(14),weld2=dec(11);
struct Foot {
    Frame f;
    V3 n;
    I rhs;
    Jet g;
    Foot()=default;
    Foot(int which,V3 a,I r,I d){
        int id=(which==1 || which==3);
        f=id?f2:(which==4?fa:f1);
        auto [x,y,z]=f.project(a);
        if(id)y=y+root(3)/2;
        auto& face=faces[id];
        V2 p={x,y};
        // Evaluate at an interior point. The unknown foot and this point
        // are joined by a segment to the star disk of radius .23.
        I k=(frac(9,2)*r).hi();
        assert(k.b<S && k.a*23>r.b*100);
        V2 inner=p+k*(face.disk-p);
        I h=(r+k*norm(p-face.disk)).hi();
        assert(h.b<d.a);
        Bounds limits(d-h,false);
        g=face.evaluate(inner[0],inner[1]);
        n=f.n-g.p*f.u-g.q*f.v;
        rhs=g.h-z+g.p*(x-inner[0])+g.q*(y-inner[1])
            +sym(weld0+2*weld1*h+limits.H*square(h)/2);
        I grad=sym(weld1+limits.H*h),hess=sym(weld2+limits.D3*h);
        g.p=g.p+grad;g.q=g.q+grad;
        g.c=g.c+hess;g.d=g.d+hess;g.e=g.e+hess;
    }
    V3 normal()const{return unit(f.n-g.p*f.u-g.q*f.v);}
    V3 outward(V3 t,int sign)const{
        V3 w=dot(f.v,t)*f.u-dot(f.u,t)*f.v;
        V3 n=normal();
        return I(sign)*unit(w-dot(w,n)*n);
    }
    I curvature(V3 t)const{
        V3 eta=cross(normal(),t);
        I x=dot(eta,f.u), y=dot(eta,f.v);
        return (g.c*square(x)+2*g.d*x*y+g.e*square(y))/root(1+square(g.p)+square(g.q));
    }
};
struct Split{};
struct Arc{
    int family;
    V3 origin,axis,first;
    I axis_norm;
    int samples=0,panels=0;
    Z worst=S,wide=0;
    bool sign_control[7]={};
    Arc(int id):family(id){
        if(id==12){origin=A;axis={0,-1/bk,0};first=xRay;}
        if(id==24){origin=D;axis={0,-1/(frac(3,2)-ak-bk),-1/(frac(3,2)-ak-bk)};first=dRay;}
        if(id==48){origin=A;axis=(1/norm2(U0-A))*(U0-A);first=zRay;}
        axis_norm=norm(axis).hi();
        assert(axis_norm.b<frac(7,2).a && dot(first,axis).a>(1/V).b);
    }
    I distance(I x,I y)const{
        return frac(28,100)*lower(frac(1,2),family==12?x:lower(x,1-y));
    }
    Point advance(const Point& p,I s){
        I h=s-p.s;
        assert(h.a>dec(9).b);
        I d=distance(s,s);
        I initial=p.s.b==0?d:distance(p.s,s);
        Bounds prior(initial,false);
        // The inverse speed is axis . T in the affine parameter. Curvature
        // is at most 3H. At the starting tip integrate the singular power.
        I err=frac(22,10)*prior.H*square(h);
        err=p.s.b==0?err/(frac(64,100)*frac(164,100)):err/2;
        V3 predict=p.position+h*p.velocity;
        V3 trial=midpoint(predict);
        I r=(radius(predict)+err+4*weld0).hi();
        if(5*r.b>=d.a)throw Split{};
        ++samples;
        if(debug)cerr<<"Advance "<<family<<" "<<s<<" r "<<r<<endl;
        for(int iter=0;iter<8;iter++){
            int which=family==12?0:(family==24?1:2);
            Foot a(which,trial,r,d),b;
            if(family==48)b=Foot(4,trial,r,d);
            else {b.n={1,0,0};b.rhs=-trial[0];}
            I gauge=s-dot(axis,trial-origin);
            if(family==48)gauge=gauge+sym(2*weld0);
            V3 delta=solve({a.n,b.n,axis},{a.rhs,b.rhs,gauge});
            V3 enclosure=trial+delta;
            if(debug)cerr<<"  "<<iter<<" radius "<<radius(enclosure)<<" r "<<r<<endl;
            assert(norm2(delta).a<=square(r).b);
            if(r.b<=dec(12).a){
                Point result{};
                result.s=s;result.position=enclosure;
                V3 n1=a.normal(),n2=family==48?b.normal():b.n;
                assert(dot(n1,n2).abs()<frac(6,10).a);
                V3 T=unit(cross(n1,n2));
                if(dot(axis,T).b<0)T=I(-1)*T;
                result.speed=1/dot(axis,T);
                assert(result.speed.a>0 && result.speed.b<V.a);
                result.velocity=result.speed*T;
                I ca=a.curvature(T);
                if(family==48){
                    Foot c(3,trial,r,d);
                    I cb=b.curvature(T),cc=c.curvature(T);
                    V3 n3=c.normal();
                    assert(dot(a.outward(T,1),n3+n2).a>frac(17,10).b);
                    assert(dot(c.outward(T,1),I(-1)*(n2+n1)).a>frac(17,10).b);
                    assert(dot(b.outward(T,-1),n1-n3).a>frac(17,10).b);
                    result.q[2]=(cc+cb)*invsqrt3;
                    result.q[3]=-(ca+cb)*invsqrt3;
                    result.q[4]=(ca-cc)*invsqrt3;
                    result.speed=result.speed*(1+sym(3*weld1));
                }else{
                    V3 reflected={n1[0],-n1[1],-n1[2]};
                    V3 flat={family==12?-1:1,0,0};
                    // On 12 the continuation runs in decreasing physical parameter.
                    assert(dot(a.outward(T,1),reflected-flat).a>frac(17,10).b);
                    result.q[which]=(family==12?ca:-ca)*invsqrt3;
                    result.q[which+5]=-2*result.q[which];
                }
                return result;
            }
            trial=midpoint(enclosure);
            I next=(radius(enclosure)+dec(18)).hi();
            if(next.b>=r.b)throw Split{};
            r=next;
        }
        throw Split{};
    }
    Point interval(const Point& left,I s,int id,int depth=0,const Point* known=nullptr){
        assert(depth<32);
        I width=s-left.s;
        auto halve=[&](const Point* q){
            auto p=interval(left,(s+left.s)/2,id,depth+1);
            return interval(p,s,id,depth+1,q);
        };
        if(width.b>frac(4,100).a)return halve(known);
        Point right;
        try{right=known?*known:advance(left,s);}catch(Split&){return halve(known);}
        Bounds limits(distance(left.s,s));
        I v=family==12?frac(30,100):V;
        I price=square(v*width)/8;
        I rq=limits.robin2()*price,rv=limits.speed2(axis_norm,v)*price;
        Z slack=S;
        auto assess=[&](I x,I y,I t,I r,int j,bool speed){
            auto m=x.hull(y);
            Z margin=std::min(m.a-t.a,t.b-m.b);
            if(margin<=0){
                cerr<<"Mismatch "<<labels[j]<<" "<<id<<" "<<(speed?"speed":"q")<<" "<<left.s<<" "<<s
                    <<" observed "<<x<<" "<<y<<" expected "<<t<<endl;
                throw std::runtime_error("sample inconclusive or wrong");
            }
            slack=std::min(slack,margin-r.b);
        };
        for(int j=0;j<7;j++){
            bool use=family==12?(j==0 || (extended && j==5)):
                     family==24?(j==1 || (extended && j==6)):
                         (j==2 || j==3 || (extended && j==4));
            if(!use)continue;
            auto t=target[j][id];
            auto opposite=-left.q[j];
            if(opposite.a>t.q.b || opposite.b<t.q.a)sign_control[j]=true;
            assess(left.q[j],right.q[j],t.q,j>=5?2*rq:rq,j,false);
            if(speeds)assess(left.speed,right.speed,t.v,rv+10*weld1,j,true);
            wide=std::max({wide,left.q[j].rad(),right.q[j].rad()});
        }
        if(slack<=0)return halve(&right);
        worst=std::min(worst,slack);++panels;
        return right;
    }
    void run(){
        Point tip{};
        tip.position=origin;tip.velocity=(1/dot(first,axis))*first;
        Point p=advance(tip,knots[1]);
        int n=family==12?19:18;
        for(int i=1;i<=n;i++){
            int id=family==12?19-i:i;
            p=interval(p,knots[i+1],id);
            if(debug)cerr<<"Complete "<<family<<" "<<id<<" "<<panels<<" panels"<<endl;
        }
        if(family==48)assert(sign_control[2] && sign_control[3] && (!extended || sign_control[4]));
        if(family==12)assert(sign_control[0] && (!extended || sign_control[5]));
        if(family==24)assert(sign_control[1] && (!extended || sign_control[6]));
        int checked=family==48?n*(extended?3:2):n*(extended?2:1);
        total+=checked;
        cout<<"Family "<<family<<" certified "<<checked<<" segment bounds using "<<panels
            <<" interpolation panels and "<<samples<<" point solves. Minimum slack > "
            <<long((worst*1000000000000LL)/S)<<"e-12. Max sample radius < "
            <<long((wide*1000000000000LL)/S+1)<<"e-12."<<endl;
    }
};

int main(int argc,char**argv){
    assert(argc==5);
    int family=std::stoi(argv[1]);
    extended=std::stoi(argv[2]);speeds=std::stoi(argv[3]);debug=std::stoi(argv[4]);
    cerr<<std::setprecision(15);
    init();
    for(int f:{12,24,48})if(!family || family==f)Arc(f).run();
    if(!family)assert(total==(extended?128:73));
    cout<<"Checked "<<total<<" signed coefficient intervals";
    if(speeds)cout<<" and corresponding speeds";
    cout<<" under the stated scalar bounds."<<endl;
}
