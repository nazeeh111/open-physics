// Paired continuous-time heat-bath paths for a cubic antiferromagnet.
// We work in staggered coordinates, so the unperturbed target is all +1.
// The proposal stream is independent of the fields and reused for comparison.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using std::array;
using std::vector;
using U = std::uint64_t;

struct Stream {
    U key;
    U next() {
        U x = (key += 0x9e3779b97f4a7c15ULL);
        x = (x ^ (x >> 30))*0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27))*0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
    double unit() {return (double(next() >> 12)+0.5)*0x1p-52;}
    int choose(U n) {
        U r, lim = U(-n)%n;
        do {r = next();} while(r<lim);
        return int(r % n);
    }
};

void check(bool v) {
    if(!v) throw std::runtime_error("consistency check");
}

struct Model {
    int L, n, width;
    double beta, field;
    vector<array<int,6>> near;
    vector<signed char> spin, sign;
    int match, overlap, walls;
    double rates[2][7];

    int site(int x, int y, int z) const {
        return ((z+L)%L*L+(y+L)%L)*L+(x+L)%L;
    }

    Model(int l, int w, double b, double h):
            L(l), n(l*l*l), width(w), beta(b), field(h),
            near(n), spin(n,1), sign(n), match(0), overlap(n), walls(0) {
        check(l>=4 && l<=128 && w>0 && l%(2*w)==0 && h>=0 && b>0);
        for(int z=0; z<L; ++z) for(int y=0; y<L; ++y) for(int x=0; x<L; ++x){
            int i=site(x,y,z);
            sign[i]=(x/w%2==0 ? 1 : -1);
            near[i]={site(x-1,y,z),site(x+1,y,z),site(x,y-1,z),
                     site(x,y+1,z),site(x,y,z-1),site(x,y,z+1)};
        }
        for(int g=0; g<2; ++g)for(int k=0; k<7; ++k){
            // Difference E(+) - E(-) with k positive neighbors.
            double diff = (6-2*k) - 2*h*(2*g-1);
            rates[g][k]=1/(1+std::exp(beta*diff));
        }
    }
    void update(int i,double u){
        int k=3;
        int total=0;
        for(int j:near[i]) total+=spin[j];
        k+=total/2;
        int value=(u<rates[sign[i]>0][k] ? 1 : -1);
        if(value!=spin[i]){
            walls+=spin[i]*total;
            overlap+=2*value;
            match+=2*value*sign[i];
            spin[i]=value;
        }
    }
    array<int,3> direct() const {
        int m=0,q=0,b=0;
        for(int i=0; i<n; ++i){
            m+=spin[i];
            q+=spin[i]*sign[i];
            for(int j:near[i]) b+=(spin[i]!=spin[j]);
        }
        check(b%2==0);
        return {m,q,b/2};
    }
    void audit() const {
        auto v=direct();
        check(v[0]==overlap && v[1]==match && v[2]==walls);
        check(std::abs(match)<=width*walls);
    }
    void single_test(int i){
        auto v=direct();
        double before=v[2]-field*v[1];
        int k=0;
        for(int j:near[i]) k+=spin[j]>0;
        spin[i]=-spin[i];
        auto y=direct();
        double after=y[2]-field*y[1];
        double diff=spin[i]*(after-before);
        check(std::abs(1/(1+std::exp(beta*diff))-rates[sign[i]>0][k]) < 1.e-10);
        spin[i]=-spin[i];
    }
    void print(bool image) const{
        std::cout << "[" << overlap << "," << match << "," << walls;
        if(image){
            std::cout << ",\"";
            for(int y=0;y<L;y++) for(int x=0;x<L;x++)
                std::cout << (spin[site(x,y,L/2)]>0 ? '1':'0');
            std::cout << "\"";
        }
        std::cout << "]";
    }
};

int main(){
    int L,r,nt,image; double beta,h; U seed;
    while(std::cin>>L>>r>>beta>>h>>seed>>nt>>image){
        vector<double> times(nt);
        for(auto &t:times)std::cin>>t;
        Stream stream{seed};
        Model natural(L,r,beta,0), perturbed(L,r,beta,h);
        U moves=0;
        double time=-std::log(stream.unit())/natural.n;
        std::cout << "[";
        for(int j=0;j<nt;++j){
            while(time<=times[j]){
                int i=stream.choose(natural.n);
                double u=stream.unit();
                natural.update(i,u);perturbed.update(i,u);
                if(L<=8 && (moves%47)==0){
                    natural.single_test(i);perturbed.single_test(i);
                }
                ++moves;
                time+=-std::log(stream.unit())/natural.n;
            }
            natural.audit();perturbed.audit();
            if(j)std::cout << ",";
            std::cout << "[" << moves << ",";
            natural.print(image);std::cout << ",";
            perturbed.print(image);std::cout << "]";
        }
        std::cout << "]" << std::endl;
    }
}
