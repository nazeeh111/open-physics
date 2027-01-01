// A floating search followed by a separate, exact positive-vector bound.
// Input uses integers. H = sum J_ij S_i.S_j - sum h_i S_i^z, in units 1/D.
// Only the sector of total S^z = 0 is checked. See the reflection lemma.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using u32 = std::uint32_t;
using wide = unsigned __int128;
using std::vector;
struct Bond { int a, b; u64 w; };
struct Entry { u32 at, weight; };
struct Graph {
    int n;
    vector<Bond> edges;
    vector<long long> h;
    vector<u32> basis, index;
    u64 sum_w = 0, sum_h = 0;

    explicit Graph(int count): n(count), h(count), index(1u<<count, UINT32_MAX) {
        for (u32 x=0; x<(1u<<n); ++x) if (__builtin_popcount(x)==n/2) {
            index[x]=static_cast<u32>(basis.size());
            basis.push_back(x);
        }
    }
    void read(int count) {
        vector<int> color(n);
        for (int &s:color) {
            if (!(std::cin>>s) || (s!=1 && s!=-1)) throw std::runtime_error("bad bipartition");
        }
        for(int k=0;k<count;++k) {
            Bond e{};
            if (!(std::cin>>e.a>>e.b>>e.w) || e.a<0 || e.b<0 || e.a>=n || e.b>=n
                || color[e.a]==color[e.b] || e.w==0 || e.w>UINT32_MAX)
                throw std::runtime_error("bad edge");
            edges.push_back(e);
            sum_w+=e.w;
        }
        for (auto &x:h) {
            if (!(std::cin>>x) || x< -4294967295LL || x>4294967295LL)
                throw std::runtime_error("bad field");
            sum_h+=std::abs(x);
        }
        // K = 2 (C I - H), with C=sum_w/4+sum_h/2 in integer coupling units.
        // Its row sums are <= 2 (sum_w+sum_h). All later integer products fit.
        if (sum_w+sum_h >= (1ULL<<38)) throw std::runtime_error("row too large");
    }
};

// Only for finding a candidate. Stopping too early weakens the bound.
vector<double> search(const Graph &g, double tolerance, int &iterations) {
    size_t n=g.basis.size();
    vector<size_t> offset(n+1);
    vector<Entry> entries;
    entries.reserve(n*(g.edges.size()/2+2));
    vector<double> diagonal(n),v(n,1.);
    for (size_t i=0;i<n;++i) {
        auto x=g.basis[i];
        for (auto b:g.edges) if (((x>>b.a)^(x>>b.b))&1) {
            diagonal[i]+=b.w;
            entries.push_back({g.index[x^(1u<<b.a)^(1u<<b.b)],static_cast<u32>(b.w)});
        }
        for (int j=0;j<g.n;++j) if (bool(x&(1u<<j))==(g.h[j]>0))
            diagonal[i]+=2.*std::abs(g.h[j]);
        offset[i+1]=entries.size();
    }
    double lambda=0., top=*std::max_element(diagonal.begin(),diagonal.end());
    // A nonlinear Gauss-Seidel search. Every eighth pass estimates the
    // Rayleigh quotient and row ratios on the unmodified vector.
    for(iterations=1;iterations<=1600;++iterations) {
        if (iterations==1 || iterations%8==0) {
            double vv=0.,ray=0.,bound=0.;
            for(size_t i=0;i<n;++i) {
                double z=diagonal[i]*v[i];
                for(size_t k=offset[i];k<offset[i+1];++k)
                    z+=entries[k].weight*v[entries[k].at];
                bound=std::max(bound,z/v[i]);
                vv+=v[i]*v[i]; ray+=z*v[i];
            }
            if (bound-ray/vv<tolerance) break;
            lambda=std::max(ray/vv,top*1.02);
        }
        double peak=0.;
        for(size_t i=0;i<n;++i) {
            double z=0.;
            for(size_t k=offset[i];k<offset[i+1];++k)
                z+=entries[k].weight*v[entries[k].at];
            double u=z/(lambda-diagonal[i]);
            double accelerated=u+0.64*(u-v[i]);
            v[i]=accelerated>0.1*u?accelerated:u*.1;
            peak=std::max(peak,v[i]);
        }
        if (!(peak>0.) || !std::isfinite(peak)) throw std::runtime_error("search failed");
        for (auto &v_i:v) v_i/=peak;
    }
    return v;
}

u64 verify(const Graph &g, const vector<double>& candidate) {
    vector<wide> z;
    for (double x:candidate) {
        if (!(x>0. && x<=4.)) throw std::runtime_error("no positive vector");
        z.push_back(std::max<wide>(1,static_cast<wide>(std::ldexp(x,85))));
    }
    // Reconstruct every row from the original bonds and spin labels. No
    // eigenvalue, stopping tolerance or floating matrix enters this loop.
    // max z <= 2^87, row sum < 2^39, product sum < 2^126.
    u64 ceiling=0;
    for(size_t i=0;i<z.size();++i) {
        auto x=g.basis[i];
        wide row=0;
        for (const auto &e:g.edges) {
            u32 a=1u<<e.a,b=1u<<e.b;
            if (bool(x&a)==bool(x&b)) continue;
            auto j=g.index.at(x^a^b);
            row+=e.w*(z[i]+z.at(j));
        }
        for(int k=0;k<g.n;++k) {
            long long h=g.h[k];
            if (((x>>k)&1) ? (h>0) : (h<0)) row+=2*static_cast<wide>(std::abs(h))*z[i];
        }
        wide c=(row+z[i]-1)/z[i];
        if(c>(1ULL<<40)) throw std::runtime_error("candidate too ill-conditioned");
        ceiling=std::max(ceiling,static_cast<u64>(c));
    }
    return ceiling;
}

int main() try {
    std::string name;
    int n,m;
    u64 unit;
    double eps;
    while(std::cin>>name>>n>>m>>unit>>eps) {
        if(n<2 || n>24 || n%2 || m<1 || m>64 || unit==0 || !(eps>0.))
            throw std::runtime_error("bad header");
        Graph g(n);
        g.read(m);
        int it=0;
        auto v=search(g,eps*2.*unit,it);
        u64 c=verify(g,v);
        std::cout<<name<<" "<<g.basis.size()<<" "<<it<<" "<<c<<std::endl;
    }
    return 0;
} catch(const std::exception &e) {
    std::cerr<<e.what()<<std::endl;
    return 1;
}
