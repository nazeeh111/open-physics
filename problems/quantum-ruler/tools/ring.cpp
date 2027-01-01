// Homogeneous, even spin-half ladders in the zero-magnetization sector.
// Canonicalization only shares entries of a positive comparison vector.
// No assumption about the symmetry of an eigenvector is required.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using wide = unsigned __int128;
using std::vector;
static void require(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}

struct Row { u32 state, start; unsigned char leg, rung; unsigned short multiplicity; };
struct Mantissa { u64 m; int e; };
struct Lattice {
    int n;
    u32 mask;
    vector<vector<u32>> action, first, by_count;
    vector<u32> minimum, offset, rank, index;
    vector<Row> states;
    vector<u32> links;
    u64 represented = 0;
    explicit Lattice(int size): n(size), mask((1u<<n)-1),
        action(mask+1), first(mask+1), by_count(n+1),
        minimum(mask+1), offset(mask+1, UINT32_MAX), rank(mask+1) {
        for(u32 x=0; x<=mask;++x) {
            auto &lst=by_count[__builtin_popcount(x)];
            rank[x]=static_cast<u32>(lst.size());
            lst.push_back(x);
            u32 rev=0;
            for(int j=0;j<n;++j) rev|=((x>>j)&1u)<<(n-1-j);
            for(u32 z:{x,rev}) for(int j=0;j<n;++j)
                action[x].push_back(((z<<j)|(z>>(n-j)))&mask);
            minimum[x]=*std::min_element(action[x].begin(),action[x].end());
            for(int k=0;k<2*n;++k) if(action[x][k]==minimum[x])
                first[x].push_back(k);
        }
        for(u32 a=0;a<=mask;++a) if(minimum[a]==a && a<=minimum[mask^a]) {
            auto &cols=by_count[n-__builtin_popcount(a)];
            offset[a]=static_cast<u32>(index.size());
            index.resize(index.size()+cols.size(),UINT32_MAX);
            for(u32 b:cols) {
                if(canonical(a,b)!=code(a,b)) continue;
                index[offset[a]+rank[b]]=static_cast<u32>(states.size());
                states.push_back({code(a,b),0,0,0,0});
                int fixed=0;
                for(int i=0;i<2*n;++i) {
                    u32 x=action[a][i],y=action[b][i];
                    for(u32 f:{0u,mask}) {
                        fixed+=((x^f)==a && (y^f)==b);
                        fixed+=((y^f)==a && (x^f)==b);
                    }
                }
                require(fixed>0 && (8*n)%fixed==0,"invalid stabilizer");
                states.back().multiplicity=static_cast<unsigned short>(8*n/fixed);
                represented+=static_cast<u64>(8*n/fixed);
            }
        }
        u64 total=1;
        for(int j=1;j<=n;++j) total=total*(n+j)/j;
        require(total==represented,"some magnetization states were lost");
        links.reserve(states.size()*static_cast<size_t>(2*n));
        for(auto &row:states) {
            require(links.size()<UINT32_MAX,"too many edges");
            row.start=static_cast<u32>(links.size());
            u32 a=row.state>>n, b=row.state&mask;
            for(int j=0;j<n;++j) {
                u32 pair=(1u<<j)|(1u<<((j+1)%n));
                if (__builtin_popcount(a&pair)==1) links.push_back(label(a^pair,b));
                if (__builtin_popcount(b&pair)==1) links.push_back(label(a,b^pair));
            }
            row.leg=static_cast<unsigned char>(links.size()-row.start);
            for(int j=0;j<n;++j) if(((a^b)>>j)&1)
                links.push_back(label(a^(1u<<j),b^(1u<<j)));
            row.rung=static_cast<unsigned char>(links.size()-row.start-row.leg);
        }
    }
    u32 code(u32 a, u32 b) const { return (a<<n)|b; }
    u32 canonical(u32 a,u32 b) const {
        u32 best=UINT32_MAX;
        const auto scan=[&](u32 x, u32 y) {
            if(minimum[x]>(best>>n)) return;
            for(u32 k:first[x]) best=std::min(best,code(minimum[x],action[y][k]));
        };
        scan(a,b); scan(b,a); scan(mask^a,mask^b); scan(mask^b,mask^a);
        return best;
    }
    u32 label(u32 a,u32 b) const {
        u32 c=canonical(a,b);
        u32 head=offset[c>>n];
        require(head!=UINT32_MAX,"no representative");
        u32 i=index.at(head+rank[c&mask]);
        require(i<states.size() && states[i].state==c,"bad orbit lookup");
        return i;
    }
    // Deliberately different enumeration used to audit the fast routine.
    void audit(u32 a,u32 b) const {
        u32 best=UINT32_MAX;
        for(int start=0;start<n;++start) for(int dir:{-1,1}) {
            u32 x=0,y=0;
            for(int k=0;k<n;++k) {
                int j=(start+n+dir*k)%n;
                x=(x<<1)|((a>>j)&1);
                y=(y<<1)|((b>>j)&1);
            }
            for(u32 t:{0u,mask}) best=std::min({best,code(x^t,y^t),code(y^t,x^t)});
        }
        require(best==canonical(a,b),"different symmetry images");
    }
};

vector<double> search(const Lattice &g,u32 j,u32 r,int &steps) {
    vector<double> v(g.states.size(),1.);
    double lambda=0.;
    const double top=g.n*(2*j+r);
    for(steps=1;steps<=400;++steps) {
        bool probe=(steps==1 || steps%8==0);
        double vv=0., ray=0., bound=0., peak=0.;
        for(size_t i=0;i<v.size();++i) {
            auto row=g.states[i];
            const u32* p=g.links.data()+row.start;
            double x=0.,y=0.;
            for(int k=0;k<row.leg;++k) x+=v[*p++];
            for(int k=0;k<row.rung;++k) y+=v[*p++];
            double z=j*x+r*y;
            double diag=row.leg*j+row.rung*r;
            if(probe) {
                z+=diag*v[i];
                vv+=row.multiplicity*v[i]*v[i]; ray+=row.multiplicity*z*v[i]; bound=std::max(bound,z/v[i]);
            } else {
                double t=z/(lambda-diag);
                v[i]=std::max(.1*t,t+(steps<16?.12:.51)*(t-v[i]));
                peak=std::max(peak,v[i]);
            }
        }
        if(probe) {
            if(bound-ray/vv<j*1e-5) break;
            lambda=std::max(1.16*top,ray/vv);
        } else {
            require(peak>0. && std::isfinite(peak),"search diverged");
            for(auto &x:v) x/=peak;
        }
    }
    return v;
}

// Round each neighbor UP in the units of the central mantissa.
wide align_up(Mantissa m,int base) {
    int s=m.e-base;
    require(s<=32,"poor comparison vector");
    if(s>=0) return static_cast<wide>(m.m)<<s;
    if(s<=-53) return 1;
    return ((m.m-1)>>(-s))+1;
}
u64 verify(const Lattice &g, const vector<double> &v,u32 j,u32 r) {
    vector<Mantissa> a;
    a.reserve(v.size());
    for(double x:v) {
        require(x>0. && std::isfinite(x),"nonpositive entry");
        int e=0;
        double frac=std::frexp(x,&e);
        u64 m=static_cast<u64>(std::ldexp(frac,53));
        require(m>=(1ULL<<52) && m<(1ULL<<53),"invalid mantissa");
        a.push_back({m,e});
    }
    u64 cap=0;
    // Row sum < 2^17, aligned weights < 2^85, extra factor 2^20.
    // Hence numerator < 2^122. Reconstruct every coupling from bit pairs.
    for(size_t i=0;i<v.size();++i) {
        u32 state=g.states[i].state;
        if(g.n<=8 || i%4093==0) g.audit(state>>g.n,state&g.mask);
        wide sum=0;
        auto term=[&](int s,int t,u32 w) {
            if(((state>>s)&1)==((state>>t)&1)) return;
            u32 other=state^(1u<<s)^(1u<<t);
            u32 id=g.label(other>>g.n,other&g.mask);
            sum+=w*(a[i].m+align_up(a.at(id),a[i].e));
        };
        for(int k=0;k<g.n;++k) {
            term(k,k+g.n,r);
            int next=(k+1)%g.n;
            term(k,next,j);
            term(k+g.n,next+g.n,j);
        }
        wide lim=((sum<<20)+a[i].m-1)/a[i].m;
        require(lim<(1ULL<<55),"ill-conditioned bound");
        cap=std::max(cap,static_cast<u64>(lim));
    }
    return cap;
}
int main(int argc,char **argv) try {
    require(argc>=4 && argc%2==0,"usage: ring LENGTH J R [J R ...]");
    int n=std::stoi(argv[1]);
    require(n>=4 && n<=16 && n%2==0,"need an even length between 4 and 16");
    Lattice g(n);
    for(int k=2;k<argc;k+=2) {
        int j=std::stoi(argv[k]),r=std::stoi(argv[k+1]);
        require(j>0 && j<=1024 && r>0 && r<=1024,"exchange out of range");
        int it=0;
        auto v=search(g,j,r,it);
        u64 cap=verify(g,v,j,r);
        std::cout<<g.n<<" "<<j<<" "<<r<<" "<<g.represented<<" "<<g.states.size()
                 <<" "<<it<<" "<<cap<<std::endl;
    }
    return 0;
} catch(const std::exception &e) {
    std::cerr<<e.what()<<std::endl;
    return 1;
}
