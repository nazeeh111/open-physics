// c++ -std=c++17 -O3 toron-relax.cpp -o toron-relax && ./toron-relax > toron-relax.csv
// Deliberately initialized near different flat winding holonomies. No heat bath runs.
#define WILSON_HEATBATH_NO_MAIN
#include "../sweep_test/heatbath.cpp"

Q difference(Q x,Q y) { return x+(-1)*y; }
double square(Q x) { return dot(x,x); }
Q unit(Q x) { return (1/length(x))*x; }

struct Environment {
    std::array<Q,6> terms;
    Q center;
    double h,deficit;
    double incident(Q link) const {
        double cost=0;
        for(Q path:terms) cost+=square(difference(link,path))/2;
        return cost;
    }
};
Environment environment(const Lattice &lat,const Links &u,int x,int mu) {
    Environment e{};
    Q total{};
    int count=0;
    for(int nu=0;nu<4;++nu) if(nu!=mu) {
        const int y=lat.down[x][nu];
        e.terms[count++]=unit((u[x][nu]*u[lat.up[x][nu]][mu])*inv(u[lat.up[x][mu]][nu]));
        e.terms[count++]=unit((inv(u[y][nu])*u[y][mu])*u[lat.up[y][mu]][nu]);
    }
    for(Q path:e.terms) total=total+path;
    e.h=length(total);
    e.center=e.h?(1/e.h)*total:one;
    // 36-h²=sum_{i<j}|path_i-path_j|². Stable for h close to six.
    for(int i=0;i<6;++i) for(int j=0;j<i;++j)
        e.deficit+=square(difference(e.terms[i],e.terms[j]));
    e.deficit/=6+e.h;
    return e;
}
double action(const Lattice &lat,const Links &u) {
    double sum=0;
    for(int x=0;x<lat.volume;++x) for(int i=0;i<4;++i) for(int j=i+1;j<4;++j) {
        const Q ab=unit(u[x][i]*u[lat.up[x][i]][j]), ba=unit(u[x][j]*u[lat.up[x][j]][i]);
        sum+=square(difference(ab,ba))/2;
    }
    return sum;
}
double winding(const Lattice &lat,const Links &u) {
    Q p=one;
    int site=0;
    for(int i=0;i<lat.side;++i) { p=p*u[site][0]; site=lat.up[site][0]; }
    return p.w*p.w;
}
struct Perturbation { double transverse=0,max_chord=0; int count=0; };
Links near_flat(const Lattice &lat,bool seam,double radius,Random &rng,Perturbation &p) {
    Links u(lat.volume);
    for(int x=0;x<lat.volume;++x) for(int mu=0;mu<4;++mu) {
        const Q background=seam && mu==0 && lat.coordinate(x)[0]==lat.side-1?Q{0,0,0,1}:one;
        const double chord=radius*std::cbrt(rng.u());
        const auto d=rng.disk();
        const double axis_x=2*d[0]*std::sqrt(1-d[2]), axis_y=2*d[1]*std::sqrt(1-d[2]);
        const double axis_z=1-2*d[2], sine=chord*std::sqrt(1-chord*chord/4);
        const Q noise{1-chord*chord/2,sine*axis_x,sine*axis_y,sine*axis_z};
        u[x][mu]=unit(background*noise);
        p.max_chord=std::max(p.max_chord,length(difference(u[x][mu],background)));
        p.transverse+=axis_x*axis_x+axis_y*axis_y; ++p.count;
    }
    return u;
}
void test(int side,int sweeps,double beta,double delta,std::uint64_t seed) {
    Lattice lat(side); Random rng(seed);
    Perturbation perturb;
    Links x=near_flat(lat,false,delta/sweeps,rng,perturb);
    Links y=near_flat(lat,true,delta/sweeps,rng,perturb);
    check(perturb.max_chord<=delta/sweeps+1e-15,"initial link chord");
    const double transverse=perturb.transverse/perturb.count;
    check(transverse>0.5 && transverse<0.8,"transverse directions missing");
    const double f0=winding(lat,x)-winding(lat,y);
    const double initial=action(lat,x)+action(lat,y);
    const int attempts=4*lat.volume*sweeps;
    check(attempts*initial<3,"chosen configuration outside the doubling estimate");
    const double ceiling=initial/(1-attempts*initial/6);
    // Each full sweep visits only L links of the chosen winding line. Each
    // proposal changes the two squared traces by at most four link displacements.
    const double fbound=f0-8*lat.side*sweeps*std::sqrt(2*ceiling/(6-ceiling));
    check(fbound>0.5,"chosen configuration outside certified winding range");
    double running=initial,max_change=0,max_ratio=0,max_bound=0,max_recompute=0;
    int accepted=0;
    for(int sweep=0;sweep<sweeps;++sweep) {
        for(int mu=0;mu<4;++mu) for(int parity=0;parity<2;++parity)
            for(int site:lat.color_sites[parity]) {
                const auto a=environment(lat,x,site,mu), b=environment(lat,y,site,mu);
                const Q oldx=x[site][mu],oldy=y[site][mu];
                const Q u=unit(inv(a.center)*oldx), v=unit(inv(b.center)*oldy);
                const Q frame=rng.haar();
                const Q newx=unit(a.center*((frame*v)*inv(frame)));
                const Q newy=unit(b.center*((inv(frame)*u)*frame));
                // Delta S = (h1-h2)(Re u-Re v), unweighted two-copy Wilson action.
                const double change=(b.deficit-a.deficit)*
                    (square(difference(v,one))-square(difference(u,one)))/2;
                const double direct=a.incident(newx)+b.incident(newy)-a.incident(oldx)-b.incident(oldy);
                const double allowance=256*std::numeric_limits<double>::epsilon()*std::sqrt(running);
                check(std::abs(direct-change)<=allowance,"incident action change");
                const double bound=running*running/(6-running);
                check(std::abs(change)<=bound && running<6,"one-proposal action bound");
                if(std::abs(change)>max_change) {
                    max_change=std::abs(change); max_bound=bound;
                }
                max_ratio=std::max(max_ratio,std::abs(change)/bound);
                if(std::log(rng.u()) < std::min(0.0,-beta*change)) {
                    x[site][mu]=newx; y[site][mu]=newy; ++accepted;
                    running+=change;
                }
            }
        const double recomputed=action(lat,x)+action(lat,y);
        max_recompute=std::max(max_recompute,std::abs(running-recomputed));
        check(std::abs(running-recomputed)<1e-7*initial,"global action bookkeeping");
        running=recomputed;
        check(running<=ceiling && winding(lat,x)-winding(lat,y)>=fbound,"path bound");
    }
    std::cout<<side<<','<<beta<<','<<sweeps<<','<<seed<<','<<delta<<','<<perturb.max_chord<<','
             <<transverse<<','<<attempts<<','<<accepted<<','<<initial<<','<<running<<','<<ceiling<<','
             <<max_change<<','<<max_bound<<','<<max_ratio<<','<<max_recompute<<','
             <<f0<<','<<winding(lat,x)-winding(lat,y)<<','<<fbound<<'\n';
}
int main() try {
    std::cout<<std::setprecision(16)<<"L,beta,n,seed,delta,max_initial_chord,mean_transverse_axis_squared,"
       "attempts,accepted,S0,Send,S_ceiling,max_abs_deltaS,bound_at_max_abs_deltaS,"
       "max_pointwise_ratio,max_recompute_discrepancy,F0,Fend,F_lower\n";
    for(int n:{1,2,8,32}) test(4,n,2.4,1.0/8192,95720000+n);
    return 0;
} catch(const std::exception &e) { std::cerr<<"toron-relax: "<<e.what()<<'\n'; return 1; }
