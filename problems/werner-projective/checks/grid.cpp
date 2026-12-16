// Evaluate the fixed-point trigonometric polynomials on equal-angle grids.
// Integer input and output, with separate bounds for both contractions.
#include <array>
#include <cassert>
#include <bit>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions are required.
#endif
using namespace std;
using Big = __int128_t;
using I = int64_t;
constexpr int nx=23, ny=13;
using Matrix=array<array<I,ny>,nx>;
template<class T> void read_in(T& a) {
    cin.read(reinterpret_cast<char*>(a.data()),sizeof(a[0])*a.size());
    assert(cin);
}
I magnitude(I x){assert(x!=INT64_MIN);return x<0?-x:x;}
int main(){
    static_assert(endian::native==endian::little && sizeof(int)==4);
    cin.tie(nullptr);ios::sync_with_stdio(false);
    array<int32_t,2> h;
    read_in(h);
    const int N=h[0],B=h[1];
    assert(N>=32 && N<=8192 && B>0 && B<=4096);
    vector<array<I,nx>> X(N);
    array<vector<int32_t>,ny> Y;
    read_in(X);
    for(auto& row:X) for(I x:row) assert(magnitude(x)<=(I(1)<<32));
    for(auto& c:Y){
        c.resize(N);read_in(c);
        for(int y:c)assert(magnitude(y)<=(I(1)<<27));
    }
    vector<I> row(N);
    for(int i=0;i<B;i++){
        Matrix A;read_in(A);
        for(auto& r:A)for(I a:r)assert(magnitude(a)<=(I(1)<<45));
        Big total=0;
        for(auto& x:X){
            array<I,ny> w{};
            I norm=0;
            for(int k=0;k<ny;k++){
                Big sum=0;
                for(int j=0;j<nx;j++)sum+=Big(x[j])*A[j][k];
                w[k]=I(sum>>42);
                norm+=magnitude(w[k]);
            }
            assert(norm<=(I(63)<<30));
            fill(row.begin(),row.end(),0);
            for(int k=0;k<ny;k++){
                const I a=w[k];
                for(int j=0;j<N;j++)row[j]+=a*Y[k][j];
            }
            for(I r:row)total+=r<0?-r:r;
        }
        cout.write(reinterpret_cast<char*>(&total),sizeof total);
        if(i%32==0)cerr<<"grid "<<i<<" of "<<B<<"\n";
    }
    assert(cin.peek()==EOF);
    return cout.good()?0:1;
}
