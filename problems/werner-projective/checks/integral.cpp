// Second one-sided check. On intervals where the sign is constant,
// integrate by the Fourier primitive. Bound unresolved intervals by variation.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using Z=__int128_t;
using I=int64_t;
constexpr int D=32768, M=2048;
constexpr I V=I(1)<<46, R=I(1)<<32;
using Row=array<I,13>;
using Mat=array<Row,23>;
using Trig=array<I,23>;
template<class T> void take(T* a,int n){cin.read((char*)a,sizeof(T)*n);assert(cin);}
I ab(I x){assert(x!=INT64_MIN);return x<0?-x:x;}
Z mag(Z x){return x<0?-x:x;}
I trig[2*D],prim[2*D];
struct Sum{
    Row a;
    I lipschitz,norm;
    Z mass;
    void interval(int p,int q){
        // Integral of G divided by pi, in units (60*V*R)^-1.
        // Test the midpoint using the derivative bound and two
        // units of trigonometric error at scale V.
        Z v=Z(a[0])*V;
        for(int i=1;i<=6;i++){
            int j=(i*(p+q))%(2*D);
            v+=Z(a[i])*trig[j]+Z(a[6+i])*trig[(j+3*D/2)%(2*D)];
        }
        Z error=Z(2)*norm+Z(lipschitz)*(2*V/D)*(q-p);
        bool good=mag(v)>error;
        if(!good && q-p>1){
            interval(p,(p+q)/2);
            interval((p+q)/2,q);
            return;
        }
        Z s=Z(a[0])*(q-p)*(60*V/D);
        for(int i=1;i<=6;i++){
            int l=(2*i*p)%(2*D),h=(2*i*q)%(2*D);
            s+=(60/i)*(Z(a[i])*(prim[(h+3*D/2)%(2*D)]-prim[(l+3*D/2)%(2*D)])
                    +Z(a[6+i])*(prim[l]-prim[h]));
        }
        mass+=mag(s)+Z(240)*norm;
        if(!good)mass+=Z(lipschitz)*4*60*V/(D*D);
    }
    Z calc(){
        norm=ab(a[0]);lipschitz=0;
        for(int i=1;i<=6;i++){
            auto b=ab(a[i])+ab(a[6+i]);
            norm+=b;lipschitz+=2*i*b;
        }
        assert(norm<64*R);
        mass=0;
        interval(0,D);
        return mass;
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    static_assert(sizeof(Z)==16 && endian::native==endian::little);
    I count;
    take(&count,1);assert(count>=1 && count<=500);
    take(trig,2*D);take(prim,2*D);
    for(I x:trig)assert(ab(x)<=V+1);
    for(I x:prim)assert(ab(x)<V);
    vector<Trig> c(M);take(c.data(),M);
    for(auto& r:c)for(I v:r)assert(ab(v)<=V+1);
    for(int b=0;b<count;b++){
        Mat a;take(&a,1);
        for(auto& r:a)for(I v:r)assert(ab(v)<(I(1)<<46));
        Z total=0;
        for(auto& x:c){
            Sum s;
            for(int j=0;j<13;j++){
                Z t=0;
                for(int i=0;i<23;i++)t+=Z(x[i])*a[i][j];
                s.a[j]=I(t>>(46+42-32));
            }
            total+=s.calc();
        }
        assert(total>0);
        cout.write(reinterpret_cast<char*>(&total),sizeof(Z));
        if(b%32==0)cerr<<"response "<<b<<" of "<<count<<"\n";
    }
    assert(cin.peek()==EOF);
}
