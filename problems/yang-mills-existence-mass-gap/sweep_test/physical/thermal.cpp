// Build as a separate executable. The original sampler CLI and CSV are unchanged.
#define WILSON_HEATBATH_NO_MAIN
#include "../heatbath.cpp"

int main(int argc,char **argv) try {
    if(argc!=5) throw std::runtime_error("usage: thermal L beta seed hot|cold");
    const int l=std::stoi(argv[1]);
    const double beta=std::stod(argv[2]);
    const std::uint64_t seed=std::stoull(argv[3]);
    const std::string start=argv[4];
    check((l==4 || l==6) && (beta==2.4 || (l==4 && beta==0))
          && (start=="hot" || start=="cold"),"unsupported pilot settings");
    Lattice lat(l);
    Random rng(seed);
    Links u=lat.initial(start=="hot",rng), current, next;
    const auto rotations=frames();
    std::cout<<std::setprecision(17)<<"L,beta,seed,start,sweep,trace";
    for(int t=0;t<l;++t) std::cout<<",F"<<t;
    std::cout<<'\n';
    const int burn=beta==0?32:1000, stride=2, keep=4096, space=lat.volume/l;
    for(int sweep=1;sweep<=burn+stride*keep;++sweep) {
        const unsigned frame=rng.index(24),shift=rng.index(2);
        lat.eto(u,color_order(rotations[frame],shift),beta,rng);
        if(sweep<=burn || (sweep-burn)%stride) continue;
        const double full=lat.ape_mode(u,3,current,next);
        std::vector<double> layer(l);
        for(int x=0;x<lat.volume;++x) {
            int face=0;
            for(int i=0;i<3;++i) for(int j=i+1;j<3;++j) {
                const Q a=current[x][i]*current[lat.up[x][i]][j];
                const Q b=current[x][j]*current[lat.up[x][j]][i];
                layer[x/space]+=lat.weights[x][face++]*(1-dot(a,b));
            }
        }
        double average=0;
        for(double &f:layer) { f/=9.0*space; average+=f/l; }
        check(std::abs(average-full)<1e-12,"slice normalization against whole-lattice mode");
        std::cout<<l<<','<<beta<<','<<seed<<','<<start<<','<<sweep<<','<<lat.measure(u).trace;
        for(double f:layer) std::cout<<','<<f;
        std::cout<<'\n';
    }
    return 0;
} catch(const std::exception &e) { std::cerr<<"thermal: "<<e.what()<<'\n'; return 1; }
