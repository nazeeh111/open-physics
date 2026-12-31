// Recheck the three-line certificate in Osman's depolarizing paper.
// Adapted in part from Luqman Osman's 2026 MIT-licensed booster.py.
// See OSMAN-LICENSE.txt and README.md. The original data are read separately.
#include "enclosure.hpp"
#include <fstream>
#include <iomanip>
#include <utility>

namespace replay {
using namespace enclosure;
using enclosure::abs;
using enclosure::exp;
using enclosure::log;
using enclosure::sinh;
using enclosure::cosh;
using enclosure::atanh;
using enclosure::sin;
using enclosure::cos;

constexpr int M = 12500, S = 9117, left = -7500, right = S, N = 131072;
const I d = I(S)/M, t = 1-I(4)*221448135/3000000000.;
const I a = (1+t)/2, b = (1-t)/2, rho = b/(a+t), nu = (1-rho)/(1+rho);
const I eta = I(656885714)/1e10, s = I(885275)/1e8, extra = s/(1-s);
const I omega = (1-d-eta)*log(b)+(d+eta)*log(a+t);
const I beta = I(133)/1000, step = I(6)/N, PI=pi();
using Bound = array<double,3>;
using Level = array<array<C,3>,3>;
using Grid = vector<double>;

vector<long> input(std::string file,int n,long limit) {
    std::ifstream stream(file);
    need(bool(stream),"input missing");
    vector<long> v(n);
    for(auto &x:v) need(bool(stream>>x) && x>-limit && x<limit,"data bounds");
    std::string rest;
    need(!(stream>>rest),"trailing data");
    return v;
}

// All four edges of the physical x,y rectangle are covered, including knots.
struct Span {
    I x,y,fx,fy,deviation;
    int l=-1,r=-1;
};
struct Tree {
    vector<Span> spans;
    int root_index;
    Tree(int start,const vector<long>& ordinates,double scale) {
        auto split=[&](auto&& self,int i,int j)->int {
            auto m=ordinates[i],h=ordinates[j];
            __int128 excess=0;
            for(int k=i+1;k<j;k++)
                excess=max(excess,__int128(ordinates[k]-m)*(j-i)-__int128(h-m)*(k-i));
            double approx=double(excess);
            I e=I(0,up(approx))/(j-i)/scale;
            // Store the proved upper deviation as a single dyadic.
            Span node{I(start+i)/M,I(start+j)/M,I(m)/scale,I(h)/scale,upper(e)};
            if(j-i>1) {
                node.l=self(self,i,(i+j)/2);
                node.r=self(self,(i+j)/2,j);
            }
            spans.push_back(node);
            return int(spans.size())-1;
        };
        root_index=split(split,0,int(ordinates.size())-1);
    }
};

// These floating-point choices propose tilts only. Substituting any finite
// tilt gives an upper bound by the variational definition of the rate.
double propose(double x,double y,double p,double q) {
    double f=(p-q)*y-(p*p+q*q)*x, w=p*q;
    return .5*std::log((std::sqrt(f*f+4*w*w*(1-x*x))-f)/(2*w*(1-x)));
}
std::pair<I,I> mgf(I h,I p,I q) {
    I z=exp(h), l=log(p*z+q/z),r=log(q*z+p/z);
    return {(l+r)/2,(l-r)/2};
}
std::pair<Grid,double> receiver(const vector<long>& data) {
    Tree tree(left,data,1e14);
    Grid upper_grid(2*M+1,-INFINITY);
    double warm=0;
    for(int i=0;i<2*M;i++) {
        I y=I(i-M)/M,z=I(i+1-M)/M;
        double mid=(y.mid()+z.mid())*.5, favorite=warm;
        double low=-INFINITY,high=-INFINITY;
        auto visit=[&](auto&& self,int k)->void {
            const Span &v=tree.spans[k];
            double slope=((v.fy-v.fx)/(v.y-v.x)).mid();
            double u=propose(v.x.mid(),mid,a.mid(),b.mid());
            double w=propose(v.y.mid(),mid,a.mid(),b.mid());
            I h(min(max(slope,u),w));
            auto [r,j]=mgf(h,a,b);
            I f=r+max(v.fx-h*v.x,v.fy-h*v.y)+v.deviation;
            double dl=(f+j*y).h,dh=(f+j*z).h;
            if(dl<=low && dh<=high) return;
            double split=(v.x.mid()+v.y.mid())*.5;
            if(v.l<0) {
                if(dl>low) warm=split;
                low=max(low,dl); high=max(high,dh);
            } else {
                self(self,favorite>split?v.r:v.l);
                self(self,favorite>split?v.l:v.r);
            }
        };
        visit(visit,tree.root_index);
        upper_grid[i]=max(upper_grid[i],low);
        upper_grid[i+1]=high;
    }
    double out=-INFINITY;
    for(int i=0;i<2*M;i++) {
        I h=atanh(I(2*(i-M)+1)/(2*M)),v=log(cosh(h));
        for(int j:{i,i+1})
            out=max(out,((I(upper_grid[j])+upper_grid[2*M-j])/2+v-h*(j-M)/M).h);
    }
    return {std::move(upper_grid),out};
}

Tree make_menu(int first,int last,int line,const vector<long>& raw,const Grid& y) {
    vector<long> data(last-first+1,-4000000000000000L);
    for(int j=first;j<last;j++) {
        I x=I(2*j+1)/(2*S), tilt=atanh(x);
        I v=d*log(cosh(tilt)),w=-tilt;
        if(line==2) {
            I p=(1+rho)/2,q=(1-rho)/2;
            I h=propose(x.mid(),x.mid(),p.mid(),q.mid());
            auto [r,z]=mgf(h,p,q);
            v=v+d*r; w=w+z-h;
        }
        for(int k:{j,j+1}) {
            I f=v+w*k/M;
            if(line!=2) f=f-I(raw[k-left])/1e14;
            if(line==1) f=f+s*(I(y[k+M])-omega);
            data[k-first]=max(data[k-first],ceiling(f*1e15));
        }
    }
    return Tree(first,data,1e15);
}
struct Wave {
    I zero,center,third;
    vector<array<I,6>> terms;
    Wave(const vector<long>& raw,int off,int n,array<int,4> limits) {
        int m=n/2;
        auto coef=[&](int k){return I(raw[off+m+k])/1e14;};
        zero=coef(0);
        array<I,4> bound{};
        for(int k=-m;k<=m;k++) {
            I f=PI*k/6;
            I x=coef(k);
            I val=abs(x)*(k>0?exp(f*extra):I(1));
            for(int j=0;j<4;j++) {
                bound[j]=bound[j]+val;
                val=val*abs(f);
            }
            center=center+x*exp((-abs(f)+f*extra)/2);
        }
        for(int j=0;j<4;j++) need(bound[j].h<limits[j],"absolute wave moment");
        third=ceiling(bound[3]);
        for(int j=1;j<=m;j++) {
            I v=PI*j/6, e=exp(-v), k=exp(v*extra), x=coef(j), y=coef(-j);
            terms.push_back({x*k+y*e/k,x*k-y*e/k,x+y*e,x-y*e,x*e+y,x*e-y});
        }
    }
};
using Waves = array<Wave,3>;
I saddle(const Waves& waves) {
    I q=waves[0].center,h=waves[1].center,z=waves[2].center;
    I m=I(441396267795153.)/1e15; // a freely chosen small tilt
    I Z=((1-rho)*cosh(m)+1+rho)/2;
    I x=d*(1-rho)*sinh(m)/(2*Z);
    need((M*x).l>left && (M*x).h<right,"tilted bias");
    I A=d*log(Z)+(q-m)*x+h*sq(x-beta)/(2*(1-z*(x-beta)));
    I u=(1-d)/2-eta, balance=omega-log(I(2));
    for(I f:{d+eta,eta,u,u}) balance=balance-f*log(f);
    std::cout<<"balance "<<balance<<" amplitude "<<A<<std::endl;
    return balance+2*A;
}

// Use the same bounded table for every harmonic and for the FFT. This
// avoids interval enlargement from iterating complex multiplications.
vector<C> roots;
void roots_of_unity() {
    roots.reserve(2*N);
    for(int k=0;k<N;k++) {
        I angle=PI*k/N;
        roots.emplace_back(cos(angle),sin(angle));
    }
    for(int k=0;k<N;k++) roots.push_back(-roots[k]);
}
array<Level,3> values(int j,const Waves& ww) {
    array<Level,3> L{};
    array<array<C,3>,71> rotations{};
    for(int i=1;i<=70;i++) {
        C z=roots[(i*j)%(2*N)];
        I f=PI*i/6;
        rotations[i]={z,C(-z.b,z.a)*f,z*(-sq(f))};
    }
    for(int w=0;w<3;w++) {
        const auto &v=ww[w];
        for(int l=0;l<3;l++) {
            L[l][w][0]=C(v.zero);
            for(int o=0;o<3;o++) {
                C& sum=L[l][w][o];
                for(size_t i=0;i<v.terms.size();i++) {
                    C z=rotations[i+1][o];
                    sum.a=sum.a+z.a*v.terms[i][2*l];
                    sum.b=sum.b+z.b*v.terms[i][2*l+1];
                }
            }
        }
    }
    return L;
}
using Bounds=array<array<I,3>,3>;
Bounds bounds(const Waves& ww,const Level& a) {
    Bounds b{};
    for(int i=0;i<3;i++) {
        I w=ww[i].third;
        for(int j=2;j>=0;j--) {
            w=upper(abs(a[i][j])+step*w);
            b[i][j]=w;
        }
    }
    need((a[2][0].a-step*b[2][1]+I(107)/100).l>0 &&
         (I(161)/100-a[2][0].a-step*b[2][1]).l>0,"pole range");
    return b;
}

// Prune spans only when a proved upper bound has already been retained.
double envelope(const Tree& tree,const Level& a,const Bounds& B,double& warm) {
    C q=a[0][0],h=a[1][0],z=a[2][0];
    I h0=B[1][0],h1=B[1][1],h2=B[1][2],z1=B[2][1],z2=B[2][2];
    I hi=positive(z.a+z1*step),lo=positive(-z.a+z1*step);
    double best=-INFINITY, favorite=warm;
    auto at=[&](I x,I f) {
        I w=x-beta;
        return upper(f+q.a*x+sq(w)*(h/(C(1)-z*w)).a/2);
    };
    auto visit=[&](auto&& self,int k,I f,I g)->void {
        const auto& v=tree.spans[k];
        I dm=positive(beta-v.x),dp=positive(v.y-beta),r=max(dm,dp);
        I den=1-max(hi*dp,lo*dm);
        need(den.l>0,"bias pole");
        I x=r/den;
        I curvature=d*B[0][2]+r/2*(h2*x+2*h1*sq(x)*z1+h0*(2*cube(x)*sq(z1)+sq(x)*z2));
        I val=max(f,g)+v.deviation+(h0*sq(v.y-v.x)/cube(den)+sq(step)*curvature)/8;
        if(val.h<=best) return;
        double mid=(v.x.mid()+v.y.mid())/2;
        if(v.l<0) {
            warm=mid; best=val.h;
        } else {
            const auto& u=tree.spans[v.l];
            I m=at(u.y,u.fy);
            if(favorite>mid) {self(self,v.r,m,g); self(self,v.l,f,m);}
            else {self(self,v.l,f,m); self(self,v.r,m,g);}
        }
    };
    const auto& v=tree.spans[tree.root_index];
    visit(visit,tree.root_index,at(v.x,v.fx),at(v.y,v.fy));
    need(std::isfinite(best),"empty menu");
    return best;
}

I lognorm(C z) {
    return d*log(((1+rho)*cosh(z.a)+(1-rho)*cos(z.b))/2);
}
C slope(C z) {
    return d*C(sinh(z.a),nu*sin(z.b))/(cosh(z.a)+nu*cos(z.b));
}
D newton(D q,D h,D z,D initial) {
    // Only proposes a shift. No approximation from the solve enters a bound.
    double d0=d.mid(), n=nu.mid(),b0=beta.mid();
    auto tilt=[&](D v) {
        auto y=v-b0, k=1.-z*y;
        return y*(1.-z*y*.5)/(k*k);
    };
    D Q=q+h*tilt(initial);
    for(int i=0;i<7;i++) {
        double U=std::sinh(Q.real()),V=std::cosh(Q.real());
        double f=n*std::cos(Q.imag()),g=n*std::sin(Q.imag()),w=V+f;
        D u=d0*D(U,g)/w;
        D e=Q-q-h*tilt(u), m=1.-z*(u-b0), r=h*d0/(w*w*m*m*m);
        D l=1.-r*D(1+V*f,-g*U), k=D(0,1)-r*D(U*g,n*n+V*f);
        Q-=D((std::conj(e)*k).imag(),(std::conj(l)*e).imag())/(std::conj(l)*k).imag();
    }
    return slope(C(Q)).mid();
}

long contours=0;
void horizontal(C Q,C g,C z) {
    I f0=lognorm(Q), lin=(slope(Q)*g).a;
    I k=(1+beta*z.a)/2-I(1)/100;
    need(k.l>0,"positive curvature budget");
    int end=0;
    for(int e:{2,3,4,5,6,8,10,12,16,20,24,32,48,64,96,128,256,512,1024}) {
        bool ok=true;
        for(int sign:{-1,1}) {
            I loss=(k-sign*d*z.a/2)*e*e-positive(sign*d*Q.a-f0)-abs(sign*d*g.a-lin)*e;
            ok=ok && loss.l>0;
        }
        if(ok) {end=e; break;}
    }
    need(end>0,"horizontal tail");
    auto value=[&](double r) {
        C A=Q+(g+z*(r/2))*r;
        I f=abs(A.a).h>80?upper(d*abs(A.a)):lognorm(A);
        return (f-f0-(lin+k*r)*r).h;
    };
    auto verify=[&](auto&& self,double x,double y,double vx,double vy,int depth)->void {
        I w(x,y),err=sq(I(y)-x)/8;
        C j=g+z*w;
        I v=max(vx,vy);
        if((v+err*(9*sqnorm(j)+2*abs(z)+2*k)).h<0) {contours++; return;}
        C u=Q+(g+z*w/2)*w;
        if(abs(u.a).h<80) {
            I sh=sinh(u.a),ch=cosh(u.a),A=nu*cos(u.b),H=nu*sin(u.b),p=ch+A;
            if(p.l>0) {
                I cur=d*((1+ch*A)*sq(j.a)+2*sh*H*j.a*j.b-(sq(nu)+ch*A)*sq(j.b))/sq(p);
                cur=cur+d*(sh*z.a-H*z.b)/p-2*k;
                if(((x==0||y==0) && cur.h<0) || (v+err*abs(cur)).h<0) {contours++; return;}
            }
        }
        need(depth<32,"horizontal depth");
        double m=(x+y)/2,vm=value(m);
        need(vm<0,"horizontal midpoint");
        self(self,x,m,vx,vm,depth+1); self(self,m,y,vm,vy,depth+1);
    };
    verify(verify,-end,0,value(-end),0,0);
    verify(verify,0,end,0,value(end),0);
}


struct Node {
    Bound H;
    Level edge;
    Bounds B;
    C root_h,shift,Q,g;
};
using Menus = array<Tree,3>;
Node node(int j,const Waves& ww,const Menus& menus,D& tilt,Bound& warm) {
    auto edges=values(j,ww);
    Node u;
    for(int line=0;line<3;line++) {
        Bounds B=bounds(ww,edges[line]);
        u.H[line]=envelope(menus[line],edges[line],B,warm[line]);
        if(line==2) {u.edge=edges[line];u.B=B;}
    }
    C q=u.edge[0][0],h=u.edge[1][0],z=u.edge[2][0];
    tilt=newton(q.mid(),h.mid(),z.mid(),tilt);
    C y=C(tilt)-C(beta);
    u.root_h=root(h);
    u.shift=u.root_h*y/(C(1)-z*y);
    u.g=u.root_h+z*u.shift;
    u.Q=q+u.root_h*u.shift+z*sq(u.shift)/2;
    I F=lognorm(u.Q)-(sq(u.shift)/2+beta*(u.Q-q)).a;
    need(F.l>-5,"saddle lower bound");
    I r=abs((slope(u.Q)*u.g-u.shift-beta*u.g).a);
    if((r*1e8).h>=1) std::cerr<<"residual at "<<j<<" "<<r<<"\n";
    need((r*1e8).h<1,"saddle residual");
    horizontal(u.Q,u.g,z);
    u.H[2]=max(u.H[2],(F+I(1)/1e13).h);
    return u;
}

I vertical(const Node& a,const Node& b) {
    auto [q,h,z]=a.B;
    I l=abs(a.root_h);
    bool flip=abs(a.root_h+b.root_h).h<l.l;
    C root1=flip?-b.root_h:b.root_h, sh1=flip?-b.shift:b.shift;
    need(abs(a.root_h-root1).h<l.l,"analytic square-root branch");
    I lo=sq(l)-step*h[1];
    need(lo.l>0,"vanishing square root");
    I dl=h[1]/(2*root(lo)),ddl=(h[2]+2*sq(dl))/(2*root(lo));
    I m=max(abs(a.shift),abs(sh1)),da=abs(a.shift-sh1)/step;
    I g1=dl+z[1]*m+z[0]*da,g2=ddl+z[2]*m+2*z[1]*da,mg=abs(a.g)+step*g1;
    I q1=q[1]+dl*m+z[1]*sq(m)/2+mg*da;
    I q2=q[2]+ddl*m+2*dl*da+z[2]*sq(m)/2+2*z[1]*m*da+z[0]*sq(da);
    I R=sq(da)+beta*(q2+q[2]);
    I Z=a.edge[2][0].a;
    I lo2=(1-max((d-beta)*(Z+step*z[1]),-(d+beta)*(Z-step*z[1])))/2-I(1)/200;
    I MQ=abs(a.Q)+step*q1, c=d*MQ+sq(m)/2+beta*(MQ+q[0])+5, d1=(d+beta)*mg+m;
    int cap=0;
    for(int k:{6,8,12,16,20,24,32,40,48,64,80,96,128,160,192,256,384,512,768,1024}) {
        if((lo2*k*k-c-d1*k).l>0) {cap=k; break;}
    }
    need(cap>0,"tail between height nodes");
    I A=18*sq(q1)+2*q2+R+I(11)/10*g2;
    I U=18*sq(g1+cap*z[1]/2)+I(11)/10*(g2+z[2]);
    need((U*sq(step)/8*1000).h<4,"interior Gaussian decay");
    return upper(A*sq(step)/8);
}


// DFT of an even sequence specified from 0 through N.
// Positive sign gives the same real cosine transform as negative sign.
using Intervals=vector<I>;
Intervals transform(const Intervals& input) {
    need(input.size()==N+1,"cosine transform length");
    int n=2*N;
    vector<C> v(n);
    for(int j=0;j<n;j++) v[j]=C(input[min(j,n-j)]);
    for(int j=1,k=0;j<n;j++) {
        int bit=n/2;
        for(;k&bit;bit>>=1) k^=bit;
        k^=bit;
        if(j<k) std::swap(v[j],v[k]);
    }
    for(int len=2;len<=n;len*=2) {
        for(int k=0;k<n;k+=len) {
            for(int j=0;j<len/2;j++) {
                C u=v[k+j],w=v[k+j+len/2]*roots[j*(n/len)];
                v[k+j]=u+w;v[k+j+len/2]=u-w;
            }
        }
    }
    Intervals out(N+1);
    for(int j=0;j<=N;j++) {
        need(v[j].b.l<=0 && v[j].b.h>=0,"even transform imaginary part");
        out[j]=v[j].a;
    }
    return out;
}
I ratio(I u,I v) {
    // sinh(u) / sinh(v) with the large exponential factored out.
    return exp(u-v)*(1-exp(-2*u))/(1-exp(-2*v));
}
I harmonic(const vector<Bound>& nodes,const vector<long>& lift) {
    I width=1-s,span=1+extra;
    I tail=I(1)/1e20;
    I decay=exp(-PI*extra/6);
    need(extra.h<1 && exp(-2*PI*N/6).h<.5 &&
         (80*exp(-N*PI*extra/6)/(1-decay)-tail).h<0,"Fourier tail");
    Intervals l(N+1),r(N+1),target(N+1);
    for(int j=0;j<=N;j++) {
        need(lift[j]>=0,"right-boundary lift");
        l[j]=nodes[j][2];
        r[j]=upper(I(nodes[j][0])+I(lift[j])/0x1p48);
        target[j]=nodes[j][1];
        need(abs(l[j]).h<10 && abs(r[j]).h<10,"harmonic data");
    }
    auto u=transform(l),v=transform(r);
    Intervals q(N+1),q2(N+1);
    q[0]=(s*u[0]+width*v[0])/(2*N);
    I cost=(u[0]+v[0])/(2*N)+2*tail,err=0;
    for(int j=1;j<N;j++) {
        I freq=PI*j/6, x=PI*j/(2*N), scale=sq(sin(x)/x)/(2*N);
        I L=ratio(extra*freq,span*freq),R=ratio(freq,span*freq);
        I center=ratio(span*freq/2,span*freq);
        q[j]=scale*(L*u[j]+R*v[j]);
        q2[j]=-q[j]*sq(freq);
        cost=cost+4*(u[j]+v[j])*scale*center;
        err=err+abs(q2[j])*freq;
    }
    auto val=transform(q),curv=transform(q2);
    err=2*step*err;
    double shift=0;
    for(int j=0;j<=N;j++) {
        I deficit=target[j]+tail-val[j]+(abs(curv[j])+err)*sq(step)/8;
        shift=max(shift,deficit.h);
    }
    std::cout<<"harmonic cost "<<cost<<" safe shift "<<shift<<std::endl;
    return cost+2*I(shift);
}

int check(const std::string& dir,const std::string& liftfile,int end) {
    environment();
    need(sizeof(long)>=8 && end>=1 && end<=N,"argument range");
    need(eta.l>0 && (1-d-2*eta).l>0 && rho.l>0 && rho.h<1 &&
         d.l>.72 && d.h<.74 && s.l>0 && s.h<.01 && nu.l>0 && nu.h<.83 &&
         (2*d/(1-nu)).h<9 && (sq(d)/(1-sq(nu))).h<4,"physical parameters");
    auto raw=input(dir+"/profile.txt",right-left+1,200000000000000L);
    auto wave=input(dir+"/wave.txt",335,1L<<52);
    auto lift=input(liftfile,N+1,1L<<52);
    Waves ww{Wave(wave,0,141,{18,220,5000,250000}),
             Wave(wave,141,111,{22,260,5500,250000}),
             Wave(wave,252,83,{20,270,5500,250000})};
    I center=saddle(ww);
    auto [rates,affinity]=receiver(raw);
    std::cout<<"receiver affinity correction <= "<<affinity<<std::endl;
    Menus menus{make_menu(left,right,0,raw,rates),make_menu(left,right,1,raw,rates),
                make_menu(-S,left,2,raw,rates)};
    roots_of_unity();
    D tilt=0.;
    Bound warm{};
    vector<Bound> nodes;
    Node prev{};
    for(int j=0;j<=end;j++) {
        try {
            Node u=node(j,ww,menus,tilt,warm);
            nodes.push_back(u.H);
            if(j) {
                I bump=vertical(prev,u);
                nodes[j-1][2]=max(nodes[j-1][2],(prev.H[2]+bump).h);
                nodes[j][2]=(u.H[2]+bump).h;
            }
            if(j==0 || j%4096==0 || j==end)
                std::cout<<"cell "<<j<<" / "<<N<<", contour intervals "<<contours<<std::endl;
            prev=u;
        } catch(...) {std::cerr<<"cell "<<j<<"\n";throw;}
    }
    if(end!=N) {
        std::cout<<"Partial arithmetic test only\n";
        return 0;
    }
    I cost=harmonic(nodes,lift);
    I margin=center-affinity-cost;
    std::cout<<"three-line margin enclosure "<<margin<<std::endl;
    need((margin-I(4)/1e8).l>0,"strict three-line margin");
    std::cout<<"PASS three-line inequality\n";
    return 0;
}
} // namespace replay

int main(int argc,char** argv) {
    try {
        std::cout<<std::setprecision(17);
        enclosure::need(argc==3 || argc==4,"usage: compare certificate-directory uncompressed-lift [height-cells]");
        return replay::check(argv[1],argv[2],argc==4?std::stoi(argv[3]):replay::N);
    } catch(const std::exception& e) {
        std::cerr<<"Stopped: "<<e.what()<<"\n"; return 1;
    }
}
