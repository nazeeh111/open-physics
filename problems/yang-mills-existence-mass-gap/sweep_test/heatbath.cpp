// Single-link heat bath for exp(beta * sum_p ReTr(U_p)/2) on an even periodic 4-torus.
// c++ -std=c++17 -O3 heatbath.cpp -o heatbath
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Vec = std::array<int,4>;
struct Q { double w,x,y,z; };
constexpr Q one{1,0,0,0};
constexpr double pi = 3.1415926535897932384626433832795;
Q operator*(Q a,Q b) {
    return {a.w*b.w-a.x*b.x-a.y*b.y-a.z*b.z, a.w*b.x+a.x*b.w+a.y*b.z-a.z*b.y,
            a.w*b.y-a.x*b.z+a.y*b.w+a.z*b.x, a.w*b.z+a.x*b.y-a.y*b.x+a.z*b.w};
}
Q operator+(Q a,Q b) { return {a.w+b.w,a.x+b.x,a.y+b.y,a.z+b.z}; }
Q operator*(double c,Q a) { return {c*a.w,c*a.x,c*a.y,c*a.z}; }
Q inv(Q a) { return {a.w,-a.x,-a.y,-a.z}; }
double dot(Q a,Q b) { return a.w*b.w+a.x*b.x+a.y*b.y+a.z*b.z; }
double length(Q a) { return std::sqrt(dot(a,a)); }

struct Random {
    std::mt19937_64 engine;
    explicit Random(std::uint64_t seed) : engine(seed) {}
    // Strictly between zero and one. No dependence on the standard library's distributions.
    double u() { return (static_cast<double>(engine() >> 12)+0.5)*0x1p-52; }
    unsigned index(unsigned n) {
        const std::uint64_t limit = -static_cast<std::uint64_t>(n) % n;
        std::uint64_t value;
        do { value=engine(); } while(value<limit);
        return static_cast<unsigned>(value%n);
    }
    std::array<double,3> disk() {
        double x,y,s;
        do { x=2*u()-1; y=2*u()-1; s=x*x+y*y; } while(s>=1 || s==0);
        return {x,y,s};
    }
    Q haar() {
        const auto a=disk(), b=disk();
        const double c=std::sqrt((1-a[2])/b[2]);
        return {a[0],a[1],c*b[0],c*b[1]};
    }
    Q tilted(Q staple,double beta) {
        if(beta==0) return haar();
        const double h=length(staple), k=beta*h;
        if(k==0) return haar();
        const Q n=(1/h)*staple;
        if(k<=1) {
            Q q;
            do { q=haar(); } while(std::log(u())>k*(dot(n,q)-1));
            return q;
        }
        // y=k(1-w) has density proportional to exp(-y)*sqrt(y)*sqrt(1-y/(2k)).
        // Gamma(3/2,1) = one exponential plus half the square of one N(0,1).
        double y;
        for(;;) {
            const auto a=disk();
            y=-std::log(u())-a[0]*a[0]*std::log(a[2])/a[2];
            if(y<2*k && u()<std::sqrt(1-y/(2*k))) break;
        }
        const double t=y/k, w=1-t, radius=std::sqrt(t*(2-t));
        const auto b=disk();
        const double c=2*radius*std::sqrt(1-b[2]);
        return n*Q{w,c*b[0],c*b[1],radius*(1-2*b[2])};
    }
};

using Links = std::vector<std::array<Q,4>>;
struct Measurements { double trace,mode,mode2; };
struct Lattice {
    int side,volume;
    std::vector<Vec> up,down;
    std::array<std::vector<int>,2> color_sites;
    std::array<std::array<std::vector<int>,2>,2> slice_sites; // [time parity][spatial parity]
    std::vector<std::array<double,3>> weights;
    std::vector<std::array<double,3>> weights2;

    static int sites(int l) {
        if(l<4 || l%2) throw std::runtime_error("L must be even and at least 4");
        std::int64_t v=1;
        for(int i=0;i<4;++i) {
            if(v>std::numeric_limits<int>::max()/l) throw std::runtime_error("lattice too large");
            v*=l;
        }
        return static_cast<int>(v);
    }
    Vec coordinate(int site) const {
        Vec x{};
        for(int i=0;i<4;++i) { x[i]=site%side; site/=side; }
        return x;
    }
    int site(Vec x) const {
        int id=0;
        for(int i=3;i>=0;--i) id=side*id+(x[i]%side+side)%side;
        return id;
    }
    explicit Lattice(int l) : side(l),volume(sites(l)),up(volume),down(volume),
                              weights(volume),weights2(volume) {
        for(int id=0;id<volume;++id) {
            Vec x=coordinate(id);
            color_sites[(x[0]+x[1]+x[2]+x[3])%2].push_back(id);
            slice_sites[x[3]%2][(x[0]+x[1]+x[2])%2].push_back(id);
            for(int i=0;i<4;++i) {
                Vec neighbor=x; ++neighbor[i]; up[id][i]=site(neighbor);
                neighbor[i]-=2; down[id][i]=site(neighbor);
            }
            int face=0;
            for(int i=0;i<3;++i) for(int j=i+1;j<3;++j) {
                double sum=0,sum2=0;
                for(int axis=0;axis<3;++axis) {
                    const double center=x[axis]+((axis==i || axis==j)?0.5:0.0);
                    sum+=std::cos(2*pi*center/side);
                    const double center2=x[axis]+((axis==i || axis==j)?1.0:0.0);
                    sum2+=std::cos(2*pi*center2/side);
                }
                weights[id][face]=sum;
                weights2[id][face++]=sum2;
            }
        }
    }
    Links initial(bool hot,Random &rng) const {
        Links u(volume);
        for(auto &row:u) for(Q &q:row) q=hot?rng.haar():one;
        return u;
    }
    Q staple(const Links &u,int x,int mu,int directions=4) const {
        Q h{};
        for(int nu=0;nu<directions;++nu) if(nu!=mu) {
            const int y=down[x][nu];
            h=h+(u[x][nu]*u[up[x][nu]][mu])*inv(u[up[x][mu]][nu]);
            h=h+(inv(u[y][nu])*u[y][mu])*u[up[y][mu]][nu];
        }
        return h;
    }
    double ape_mode(const Links &u,int steps,Links &current,Links &next,
                    std::array<double,2> *parity=nullptr) const {
        // Only spatial links and staples participate; each pass reads the previous pass.
        current=u;
        next.resize(volume);
        for(int pass=0;pass<steps;++pass) {
            for(int x=0;x<volume;++x) for(int i=0;i<3;++i) {
                const Q sum=0.5*current[x][i]+0.125*staple(current,x,i,3);
                const double norm=length(sum);
                // The exact zero is a null event. Retaining U respects gauge covariance there.
                next[x][i]=norm>0?(1/norm)*sum:current[x][i];
            }
            current.swap(next);
        }
        double mode=0;
        if(parity) parity->fill(0);
        for(int x=0;x<volume;++x) {
            int face=0;
            const int time_parity=parity?(x/(volume/side))%2:0;
            for(int i=0;i<3;++i) for(int j=i+1;j<3;++j) {
                const Q ab=current[x][i]*current[up[x][i]][j];
                const Q ba=current[x][j]*current[up[x][j]][i];
                if(parity) {
                    const double term=weights[x][face++]*(1-dot(ab,ba));
                    mode+=term;
                    (*parity)[time_parity]+=term;
                } else {
                    mode+=weights[x][face++]*(1-dot(ab,ba));
                }
            }
        }
        if(parity) for(double &sum:*parity) sum/=(9.0*volume);
        return mode/(9.0*volume);
    }
    Measurements measure(const Links &u) const {
        double total=0,mode=0,mode2=0;
        for(int x=0;x<volume;++x) {
            int spatial=0;
            for(int i=0;i<4;++i) for(int j=i+1;j<4;++j) {
                const Q ab=u[x][i]*u[up[x][i]][j], ba=u[x][j]*u[up[x][j]][i];
                const double tr=dot(ab,ba);
                total+=tr;
                if(j<3) {
                    mode+=weights[x][spatial]*(1-tr);
                    const int xi=up[x][i], xj=up[x][j];
                    const int xii=up[xi][i], xjj=up[xj][j];
                    const Q path1=(u[x][i]*u[xi][i])*(u[xii][j]*u[up[xii][j]][j]);
                    const Q path2=(u[x][j]*u[xj][j])*(u[xjj][i]*u[up[xjj][i]][i]);
                    mode2+=weights2[x][spatial++]*(1-dot(path1,path2));
                }
            }
        }
        return {total/(6.0*volume),mode/(9.0*volume),mode2/(9.0*volume)};
    }
    void sweep(Links &u,const std::array<int,8> &order,double beta,Random &rng) const {
        for(int color:order) {
            const int mu=color/2;
            for(int x:color_sites[color%2]) {
                u[x][mu]=beta==0?rng.haar():rng.tilted(staple(u,x,mu),beta);
            }
        }
    }
    void eto(Links &u,const std::array<int,8> &order,double beta,Random &rng) const {
        // Fixed time origin. All spatial links at even times, then all temporal links,
        // then all spatial links at odd times. Spatial frame and spatial origin vary.
        auto update=[&](int x,int mu) {
            u[x][mu]=beta==0?rng.haar():rng.tilted(staple(u,x,mu),beta);
        };
        for(int time_parity:{0,1}) {
            if(time_parity==1) {
                for(int j=6;j<8;++j) for(int t:{0,1})
                    for(int x:slice_sites[t][order[j]%2]) update(x,3);
            }
            for(int j=0;j<6;++j)
                for(int x:slice_sites[time_parity][order[j]%2]) update(x,order[j]/2);
        }
    }
};

struct Frame { std::array<int,3> axis,sign; };
std::vector<Frame> frames() {
    std::vector<Frame> result;
    std::array<int,3> a{0,1,2};
    do {
        int inversions=(a[0]>a[1])+(a[0]>a[2])+(a[1]>a[2]);
        for(int mask=0;mask<8;++mask) {
            std::array<int,3> s{};
            int det=inversions%2?-1:1;
            for(int i=0;i<3;++i) { s[i]=(mask&(1<<i))?-1:1; det*=s[i]; }
            if(det==1) result.push_back({a,s});
        }
    } while(std::next_permutation(a.begin(),a.end()));
    return result;
}
std::array<int,8> color_order(const Frame &frame,int origin_parity) {
    std::array<int,8> result{};
    for(int i=0;i<4;++i) for(int parity=0;parity<2;++parity) {
        const int dir=i<3?frame.axis[i]:3;
        const int flip=i<3 && frame.sign[i]<0;
        // Negative axis maps the base of a positive link to the opposite endpoint.
        result[2*i+parity]=2*dir+(parity^origin_parity^flip);
    }
    return result;
}

void check(bool ok,const char *msg) { if(!ok) throw std::runtime_error(msg); }

void self_test() {
    Lattice lat(4);
    Random rng(415),aux(9127);
    Links u=lat.initial(true,rng), other=u;
    const auto baseline=lat.measure(u);
    std::vector<Q> gauge(lat.volume);
    for(Q &q:gauge) q=rng.haar();
    for(int x=0;x<lat.volume;++x) for(int i=0;i<4;++i)
        other[x][i]=gauge[x]*u[x][i]*inv(gauge[lat.up[x][i]]);
    const auto gauged=lat.measure(other);
    Links ape_current,ape_next;
    const double base_ape=lat.ape_mode(u,3,ape_current,ape_next);
    std::array<double,2> parity{}, shifted_parity{};
    const double check_ape=lat.ape_mode(u,3,ape_current,ape_next,&parity);
    check(std::abs(check_ape-parity[0]-parity[1])<1e-14,"APE parity sum");
    Links shifted=u;
    for(int x=0;x<lat.volume;++x) shifted[lat.up[x][3]]=u[x];
    lat.ape_mode(shifted,3,ape_current,ape_next,&shifted_parity);
    check(std::abs(parity[0]-shifted_parity[1])<1e-14 &&
          std::abs(parity[1]-shifted_parity[0])<1e-14,"APE time-parity translation");
    check(std::abs(lat.ape_mode(u,0,ape_current,ape_next)-baseline.mode)<1e-15,
          "unsmeared APE normalization");
    check(std::abs(lat.ape_mode(other,3,ape_current,ape_next)-base_ape)<1e-13,
          "spatial APE gauge invariance");
    // Change *only* the temporal links; a spatial measurement must be identical.
    Links time_changed=u;
    for(auto &row:time_changed) row[3]=one;
    check(lat.ape_mode(time_changed,3,ape_current,ape_next)==base_ape,"APE slice locality");
    check(std::abs(gauged.mode-baseline.mode)<1e-13 && std::abs(gauged.trace-baseline.trace)<1e-13
          && std::abs(gauged.mode2-baseline.mode2)<1e-13,
          "gauge invariance");
    const auto rotations=frames();
    check(rotations.size()==24,"cubic group size");
    const Links flat=lat.initial(false,aux);
    const auto f0=lat.measure(flat);
    check(f0.trace==1 && f0.mode==0 && f0.mode2==0,"flat-field normalization");
    check(lat.ape_mode(flat,3,ape_current,ape_next)==0,"flat APE mode");
    for(const auto *table:{&lat.weights,&lat.weights2}) {
        double sum=0,squares=0;
        for(const auto &row:*table) for(double w:row) { sum+=w; squares+=w*w; }
        check(std::abs(sum)<1e-10 && std::abs(squares-4.5*lat.volume)<1e-10,
              "first-shell phase normalization");
    }
    // With shared noise at beta=0 the result is *identical* from two inputs.
    // This checks full replacement, including the time/parity loops in ETO.
    for(bool use_eto:{false,true}) {
        Links a=u,b=flat;
        Random first(193),second(193);
        const auto order=color_order(rotations.back(),1);
        if(use_eto) { lat.eto(a,order,0,first); lat.eto(b,order,0,second); }
        else { lat.sweep(a,order,0,first); lat.sweep(b,order,0,second); }
        for(int x=0;x<lat.volume;++x) for(int i=0;i<4;++i) {
            Q q=a[x][i],r=b[x][i];
            check(q.w==r.w && q.x==r.x && q.y==r.y && q.z==r.z,"beta=0 forgets initial state");
        }
    }
    for(const Frame &f:rotations) {
        for(int x=0;x<lat.volume;++x) {
            const Vec source=lat.coordinate(x);
            Vec target=source;
            for(int i=0;i<3;++i) target[f.axis[i]]=f.sign[i]*source[i];
            const int y=lat.site(target);
            other[y][3]=u[x][3];
            for(int i=0;i<3;++i) {
                const int j=f.axis[i];
                if(f.sign[i]>0) other[y][j]=u[x][i];
                else other[lat.down[y][j]][j]=inv(u[x][i]);
            }
        }
        const auto rotated=lat.measure(other);
        check(std::abs(lat.ape_mode(other,3,ape_current,ape_next)-base_ape)<1e-13,
              "spatial APE cubic invariance");
        check(std::abs(rotated.mode-baseline.mode)<1e-13 && std::abs(rotated.trace-baseline.trace)<1e-13
              && std::abs(rotated.mode2-baseline.mode2)<1e-13,
              "spatial cube rotation");
        auto ordered=color_order(f,1); std::sort(ordered.begin(),ordered.end());
        for(int i=0;i<8;++i) check(ordered[i]==i,"color permutation");
    }
    // Local energy increment against independent evaluation on all faces.
    other=u;
    for(int i=0;i<4;++i) {
        int x=static_cast<int>(rng.index(lat.volume));
        Q old=other[x][i], h=lat.staple(other,x,i), replacement=rng.haar();
        double before=lat.measure(other).trace;
        other[x][i]=replacement;
        double delta=(lat.measure(other).trace-before)*6*lat.volume;
        check(std::abs(delta-(dot(replacement,h)-dot(old,h)))<1e-11,"conditional tilt/energy");
        const double step=1e-4;
        other[x][i]=Q{std::cos(step),std::sin(step),0,0}*old;
        double plus=lat.measure(other).trace;
        other[x][i]=Q{std::cos(step),-std::sin(step),0,0}*old;
        double minus=lat.measure(other).trace;
        double deriv=(plus-minus)*(6*lat.volume)/(2*step);
        check(std::abs(deriv-dot(Q{0,1,0,0}*old,h))<1e-7,"link derivative");
    }
    // Seed-fixed moment check against quadrature of sin^2(theta) exp(k cos(theta)).
    Q n=rng.haar();
    for(double k:{0.0,0.3,1.0,1.1,6.0,24.0}) {
        double mass=0,m1=0,m2=0;
        for(int j=0;j<2048;++j) {
            const double angle=pi*(j+0.5)/2048,w=std::cos(angle);
            const double wt=std::pow(std::sin(angle),2)*std::exp(k*(w-1));
            mass+=wt; m1+=wt*w; m2+=wt*w*w;
        }
        m1/=mass; m2/=mass;
        const int samples=25000;
        double mean=0;
        for(int j=0;j<samples;++j) {
            Q q=rng.tilted(n,k);
            check(std::abs(dot(q,q)-1)<3e-14,"quaternion unit norm");
            mean+=dot(q,n);
        }
        check(std::abs(mean/samples-m1)<7*std::sqrt((m2-m1*m1)/samples),"vMF mean");
    }
    // At beta=0 one sweep replaces every link by independent Haar draws.
    // Distinct elementary trace variables are uncorrelated; each has variance 1/4.
    double sum_mode2=0,sum_trace2=0,sum_cross=0,sum_big2=0,sum_mixed=0;
    int samples=3000;
    for(int j=0;j<samples;++j) {
        const auto order=color_order(rotations[rng.index(24)],rng.index(2));
        if(j%2) { lat.eto(u,order,0,rng); lat.eto(other,order,0,aux); }
        else { lat.sweep(u,order,0,rng); lat.sweep(other,order,0,aux); }
        auto a=lat.measure(u),b=lat.measure(other);
        sum_mode2+=a.mode*a.mode; sum_trace2+=a.trace*a.trace; sum_cross+=a.mode*b.mode;
        sum_big2+=a.mode2*a.mode2; sum_mixed+=a.mode*a.mode2;
    }
    check(std::abs(72*lat.volume*sum_mode2/samples-1)<0.10,"Haar mode variance");
    check(std::abs(24*lat.volume*sum_trace2/samples-1)<0.10,"Haar plaquette variance");
    check(std::abs(72*lat.volume*sum_cross/samples)<0.09,"Haar fork independence");
    check(std::abs(72*lat.volume*sum_big2/samples-1)<0.1,"Haar large-loop variance");
    check(std::abs(72*lat.volume*sum_mixed/samples)<0.09,"Haar distinct-loop orthogonality");
    std::cout<<"Gauge and cubic invariance, conditional energy and derivative, unit norm, "
                "vMF means, and beta=0 moments passed.\n";
}

#ifndef WILSON_HEATBATH_NO_MAIN
int main(int argc,char **argv) try {
    if(argc==2 && std::string(argv[1])=="--self-test") { self_test(); return 0; }
    int l=4,sweeps=100,burn=0,stride=1,fork_stride=0,ape_steps=0;
    bool parity_ape=false;
    double beta=0;
    std::uint64_t seed=1;
    std::string start="hot",schedule="eight";
    for(int i=1;i<argc;++i) {
        std::string key=argv[i];
        if(key=="--help") {
            std::cout<<"--L EVEN --beta B --sweeps TOTAL --burn N --stride N --fork-stride K "
                        "--seed UINT64 --start hot|cold --schedule eight|eto --ape-steps J [--parity-ape]\n"
                        "Fork every Kth measured row (0 disables); burn counts among total sweeps.\n";
            return 0;
        }
        if(key=="--parity-ape") { parity_ape=true; continue; }
        if(i+1==argc) throw std::runtime_error("missing value for "+key);
        std::string arg=argv[++i];
        std::size_t consumed=0;
        if(key=="--L") l=std::stoi(arg,&consumed);
        else if(key=="--beta") beta=std::stod(arg,&consumed);
        else if(key=="--sweeps") sweeps=std::stoi(arg,&consumed);
        else if(key=="--burn") burn=std::stoi(arg,&consumed);
        else if(key=="--stride") stride=std::stoi(arg,&consumed);
        else if(key=="--fork-stride") fork_stride=std::stoi(arg,&consumed);
        else if(key=="--ape-steps") ape_steps=std::stoi(arg,&consumed);
        else if(key=="--seed" && !arg.empty() && arg[0]!='-') seed=std::stoull(arg,&consumed);
        else if(key=="--start") { start=arg; consumed=arg.size(); }
        else if(key=="--schedule") { schedule=arg; consumed=arg.size(); }
        else throw std::runtime_error("unknown or invalid option "+key);
        if(consumed!=arg.size()) throw std::runtime_error("invalid value for "+key);
    }
    if(!std::isfinite(beta) || beta<0 || beta>std::numeric_limits<double>::max()/16 ||
       sweeps<1 || burn<0 || burn>=sweeps || stride<1 || fork_stride<0 ||
       (sweeps-burn)<stride || ape_steps<0 || (parity_ape && ape_steps==0) ||
       (start!="hot" && start!="cold") ||
       (schedule!="eight" && schedule!="eto"))
        throw std::runtime_error("invalid parameters; see --help");
    Lattice lat(l);
    Random chain(seed), twin_rng(seed^UINT64_C(0x9e3779b97f4a7c15));
    Links u=lat.initial(start=="hot",chain),twin,ape_current,ape_next;
    const auto rotations=frames();
    std::cout<<std::setprecision(17)
             <<"L,beta,seed,start,schedule,sweep,plaquette_trace,mode,mode2,mode_twin,mode2_twin";
    if(ape_steps>0) std::cout<<",ape_steps,mode_ape,mode_ape_twin";
    if(parity_ape) std::cout<<",ape_before,even_before,odd_before,even_after,odd_after,even_twin,odd_twin";
    std::cout<<'\n';
    auto advance=[&](Links &state,const std::array<int,8> &order,Random &rng) {
        if(schedule=="eight") lat.sweep(state,order,beta,rng);
        else lat.eto(state,order,beta,rng);
    };
    for(std::int64_t t=1;t<=sweeps;++t) {
        const bool measure=t>burn && (t-burn)%stride==0;
        const bool fork=measure && fork_stride>0 && ((t-burn)/stride)%fork_stride==0;
        std::array<double,2> pre{},post{},other{};
        double pre_sum=0;
        if(measure && parity_ape) pre_sum=lat.ape_mode(u,ape_steps,ape_current,ape_next,&pre);
        if(fork) twin=u;
        const unsigned frame=chain.index(24),origin=chain.index(2);
        const auto order=color_order(rotations[frame],origin);
        advance(u,order,chain);
        if(measure) {
            const auto a=lat.measure(u);
            std::cout<<l<<','<<beta<<','<<seed<<','<<start<<','<<schedule<<','<<t
                     <<','<<a.trace<<','<<a.mode<<','<<a.mode2<<',';
            if(fork) {
                advance(twin,order,twin_rng);
                const auto b=lat.measure(twin);
                std::cout<<b.mode<<','<<b.mode2;
            } else std::cout<<',';
            if(ape_steps>0) {
                std::cout<<','<<ape_steps<<','<<lat.ape_mode(u,ape_steps,ape_current,ape_next,
                                                           parity_ape?&post:nullptr)<<',';
                if(fork) std::cout<<lat.ape_mode(twin,ape_steps,ape_current,ape_next,
                                                parity_ape?&other:nullptr);
                if(parity_ape) {
                    std::cout<<','<<pre_sum<<','<<pre[0]<<','<<pre[1]<<','<<post[0]<<','<<post[1]<<',';
                    if(fork) std::cout<<other[0]<<','<<other[1]; else std::cout<<',';
                }
            }
            std::cout<<'\n';
        }
    }
    return 0;
} catch(const std::exception &e) { std::cerr<<"heatbath: "<<e.what()<<'\n'; return 1; }
#endif
