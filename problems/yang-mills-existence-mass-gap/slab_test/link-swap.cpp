// Fixed-design finite-volume check. Build: c++ -O3 -std=c++17 -pthread link-swap.cpp -o link-swap
// Then run ./link-swap > link-swap.csv. Both replicas are evolved independently.
// No proposed swap is used to update either chain. Block lengths count saved pairs.
// Eight independent Markov chains per coupling yield four replica-pair streams.
// SE64, SE256 and SE512 use nonoverlapping within-stream batch means; SEbetween
// uses the four whole-stream means. These quantities diagnose Monte Carlo
// variability on one small torus and carry no rigorous finite-sample coverage.
#define WILSON_HEATBATH_NO_MAIN
#include "../sweep_test/heatbath.cpp"
#include <future>

using Row = std::array<double,7>;
constexpr int burn_steps=2048, saved=4096, stride=2, pairs=4;

struct Scores {
    double raw, aligned, cap;
};

Scores swap_scores(Q x,Q y,Q s,Q t,double beta) {
    const double hs=length(s), ht=length(t);
    const Q a=hs>0?(1/hs)*s:one, b=ht>0?(1/ht)*t:one;
    const Q u=inv(a)*x, v=inv(b)*y;
    const double k=beta*hs, l=beta*ht;
    const double old=k*u.w+l*v.w;
    const double direct=beta*(dot(s,y)+dot(t,x))-old;
    // Exchange the noises x=a*u, y=b*v into x'=a*v, y'=b*u.
    const double aligned=(k-l)*(v.w-u.w);
    // A relative source-site gauge rotation leaves u and v fixed. For a Haar h,
    // the exchanged score is k*Re(h*v)+l*Re(inv(h)*u) = dot(h, z).
    const Q z{k*v.w+l*u.w,l*u.x-k*v.x,l*u.y-k*v.y,l*u.z-k*v.z};
    const double radius=length(z);
    double twice_favorable;
    if(radius==0) {
        twice_favorable=old==0?1:(old<0?2:0);
    } else {
        const double cut=std::clamp(old/radius,-1.0,1.0);
        const double angle=std::acos(cut);
        twice_favorable=2*(angle-std::sin(angle)*cut)/pi;
    }
    // At stationarity, mean Metropolis uptake = 2 Pr(strictly favorable)+Pr(tie)
    // by the measure-preserving raw exchange and change of variables. The cap
    // averages this latter estimator, not the Metropolis function pointwise.
    return {std::exp(std::min(0.0,direct)),std::exp(std::min(0.0,aligned)),twice_favorable};
}

void orientation_checks() {
    Lattice lat(4);
    Random rng(76131001);
    Links u=lat.initial(true,rng), v=lat.initial(true,rng);
    const Q x=u[0][0], y=v[0][0], s=lat.staple(u,0,0), t=lat.staple(v,0,0);
    const Q a=(1/length(s))*s, b=(1/length(t))*t;
    const double beta=2.4;
    const auto score=swap_scores(x,y,s,t,beta);
    const double original=lat.measure(u).trace+lat.measure(v).trace;
    auto actual=[&](Q new_x,Q new_y) {
        u[0][0]=new_x; v[0][0]=new_y;
        const double change=lat.measure(u).trace+lat.measure(v).trace-original;
        return beta*(6*lat.volume)*change;
    };
    const double raw_log=actual(y,x);
    check(std::abs(raw_log-beta*(dot(s,y)+dot(t,x)-dot(s,x)-dot(t,y)))<1e-10,
          "signed raw action orientation");
    check(std::abs(std::exp(std::min(0.0,raw_log))-score.raw)<1e-10,"raw Metropolis");
    const Q xa=a*(inv(b)*y), yb=b*(inv(a)*x);
    const double aligned_log=actual(xa,yb);
    check(std::abs(aligned_log-beta*(length(s)-length(t))*(dot(b,y)-dot(a,x)))<1e-10,
          "signed aligned action orientation");
    check(std::abs(std::exp(std::min(0.0,aligned_log))-score.aligned)<1e-10,"aligned Metropolis");
    check(length(a*(inv(b)*yb)+(-1)*x)<1e-12 &&
          length(b*(inv(a)*xa)+(-1)*y)<1e-12,"aligned proposal involution");
    check(swap_scores(x,y,s,t,0).cap==1,"Haar tie convention");
}

std::vector<Row> simulate(double beta,int case_id,int j) {
    // First two pairs hot/hot, last two cold/cold. Seeds in distinct blocks
    // for each coupling and pair, and distinct for the two replicas.
    const std::uint64_t seed=86500000+1000*case_id+10*j;
    Random rx(seed), ry(seed+1);
    Lattice lat(4);
    Links x=lat.initial(j<2,rx), y=lat.initial(j<2,ry);
    const auto rotations=frames();
    auto advance=[&](Links &links,Random &rng) {
        const auto frame=rng.index(24), origin=rng.index(2);
        lat.eto(links,color_order(rotations[frame],origin),beta,rng);
    };
    std::vector<Row> data;
    data.reserve(saved);
    for(int step=1;step<=burn_steps+stride*saved;++step) {
        advance(x,rx);
        advance(y,ry);
        if(step<=burn_steps || (step-burn_steps)%stride) continue;
        const Q s=lat.staple(x,0,0), t=lat.staple(y,0,0);
        const auto a=swap_scores(x[0][0],y[0][0],s,t,beta);
        data.push_back({(length(s)+length(t))/2,a.raw,a.cap,a.aligned,
                        a.cap-a.raw,a.aligned-a.cap,std::pow(6*beta,1.5)*a.cap});
    }
    return data;
}

Row average(const std::vector<Row> &rows,int start,int count) {
    Row value{};
    for(int i=start;i<start+count;++i)
        for(std::size_t j=0;j<value.size();++j) value[j]+=rows[i][j]/count;
    return value;
}
Row error(const std::array<std::vector<Row>,pairs> &data,int size) {
    std::vector<Row> batches;
    for(const auto &chain:data) for(int i=0;i<saved;i+=size)
        batches.push_back(average(chain,i,size));
    const int count=static_cast<int>(batches.size());
    const Row mean=average(batches,0,count);
    Row squared{};
    for(const Row &batch:batches) for(std::size_t j=0;j<mean.size();++j)
        squared[j]+=(batch[j]-mean[j])*(batch[j]-mean[j]);
    for(double &x:squared) x=std::sqrt(x/((count-1)*count));
    return squared;
}

int main(int argc,char **argv) try {
    orientation_checks();
    if(argc==2 && std::string(argv[1])=="--self-test") {
        std::cout<<"Signed action changes, proposals and tie convention passed.\n";
        return 0;
    }
    if(argc!=1) throw std::runtime_error("usage: link-swap [--self-test]");
    const std::array<double,3> couplings{2.4,6,12};
    const std::array<std::string,7> names{"mean_staple_norm","raw_direct","raw_cap",
            "aligned","raw_cap_minus_direct","aligned_minus_raw_cap","raw_cap_scaled"};
    std::cout<<std::setprecision(10)
             <<"L,beta,pairs_saved,observable,estimate,SE64,SE256,SE512,SEbetween,"
               "hot0,hot1,cold2,cold3\n";
    for(int i=0;i<3;++i) {
        std::array<std::future<std::vector<Row>>,pairs> results;
        for(int j=0;j<pairs;++j) results[j]=std::async(std::launch::async,simulate,couplings[i],i,j);
        std::array<std::vector<Row>,pairs> data;
        std::vector<Row> replicate_means;
        for(int j=0;j<pairs;++j) {
            data[j]=results[j].get();
            replicate_means.push_back(average(data[j],0,saved));
        }
        const Row grand=average(replicate_means,0,pairs);
        std::vector<Row> se;
        for(int block:{64,256,512,saved}) se.push_back(error(data,block));
        for(std::size_t j=0;j<names.size();++j) {
            std::cout<<4<<','<<couplings[i]<<','<<pairs*saved<<','<<names[j]<<','<<grand[j];
            for(const Row &s:se) std::cout<<','<<s[j];
            for(const Row &m:replicate_means) std::cout<<','<<m[j];
            std::cout<<'\n';
        }
    }
    return 0;
} catch(const std::exception &e) { std::cerr<<"link-swap: "<<e.what()<<'\n'; return 1; }
