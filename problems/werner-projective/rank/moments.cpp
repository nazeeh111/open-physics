// Integer core. Compile as C++20 with 128-bit signed integers, assertions enabled.
// The driver checks all dimensions and builds the fixed-point input.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <bit>
#ifdef NDEBUG
#error Assertions are required.
#endif
using namespace std;
using Z=__int128_t;
using I=int64_t;
constexpr Z D=Z(1)<<100;
constexpr I S=I(1)<<47;
static_assert(sizeof(int)==4 && sizeof(I)==8);
static_assert(endian::native==endian::little && sizeof(Z)==16 && (-1>>1)==-1);

template<class T> void read_array(vector<T>& a) {
    cin.read(reinterpret_cast<char*>(a.data()),a.size()*sizeof(T));
    assert(cin);
}
Z mag(Z x){ return x<0?-x:x; }
// s and t in units of 2^-100. Dropping the product of the low words
// and flooring the cross terms costs strictly less than two units.
inline Z mul(Z s,Z t) {
    constexpr Z mask=(Z(1)<<50)-1;
    Z a=s>>50,b=t>>50;
    return a*b+((a*(t&mask)+(s&mask)*b)>>50);
}
struct State {
    Z u=0, v=0, p=0, q=0;
    int e=0;
};
struct Score {
    Z cross=0, energy=0;
};
struct Sum {
    I x=0, y=0;
};
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    vector<int32_t> header(5);
    read_array(header);
    const int B=header[0],N=header[1],H=header[2],K=header[3],J=header[4];
    assert(1<=B && B<=1024 && 8<=N && N<=4096 && has_single_bit(unsigned(N)));
    assert(2<=H && H<=4096 && has_single_bit(unsigned(H)) && 1<=J && 8*(J-1)<=7*H);
    assert(1<=K && K<=2048);
    const int logN=countr_zero(unsigned(N));
    vector<int32_t> h(2*B*N);
    vector<I> cosines(4*N),sinc(2*K);
    read_array(h);read_array(cosines);read_array(sinc);
    for(I x:h)assert(mag(x)<=I(J-1)*4096);
    for(I x:cosines)assert(mag(x)<=S+1);
    for(I x:sinc)assert(mag(x)<=S+1);
    // Above this last height both rows in the pair are identically zero
    // in the grouped sum. The extra cell covers fractional interpolation.
    vector<int> last(B,1);
    for(int i=0;i<B;i++){
        for(int j=0;j<2*N;j++){
            int top=(abs(h[2*i*N+j])+4095)/4096+1;
            last[i]=max(last[i],top);
        }
        assert(last[i]<=J);
    }
    vector<Z> z(J),r2(J);
    for(int j=0;j<J;j++){
        z[j]=j*(D/H);
        r2[j]=D-j*j*(D/(H*H));
    }
    vector<State> st(J);
    vector<I> val(J);
    vector<Score> out(B*K);
    vector<Sum> angles(2*B*J);
    vector<Z> diag(J*3);
    for(int m=0;m<2*K;++m) {
        if(m%128==0) cerr << "order " << m << " of " << 2*K-1 << '\n';
        // Accumulate the two half-circle Fourier sums by absolute height.
        fill(angles.begin(),angles.end(),Sum{});
        for(int i=0;i<2*B;++i){
            for(int j=0;j<N;++j) {
                int a=h[i*N+j];
                int sign=(a<0 && (m&1))?-1:1;
                int k=(m*(2*j+1))%(4*N);
                // An interpolated boundary is a convex mixture of the
                // adjacent quantized signs. Divide each phase between them.
                int index=i*J+abs(a)/4096, rem=abs(a)%4096;
                I x=sign*cosines[k],y=sign*cosines[(k+3*N)%(4*N)];
                I u=(rem*x)>>12,v=(rem*y)>>12;
                angles[index].x+=x-u;
                angles[index].y+=y-v;
                if(rem) {
                    angles[index+1].x+=u;
                    angles[index+1].y+=v;
                }
            }
        }
        read_array(diag);
        for(int j=0;j<J;++j) {
            Z p=diag[3*j],u=diag[3*j+1],e=diag[3*j+2];
            assert(p>=D/2 && p<32*D && mag(u)<3*D && 0<=e && e<=8192);
            st[j]={u,0,p,0,int(e)};
        }
        vector<Z> ab(2*(2*K-1-m));
        if(!ab.empty())read_array(ab);
        for(int n=m;n<2*K;++n) {
            if(n>m){
                const int i=2*(n-m-1);
                Z a=ab[i],b=ab[i+1];
                assert(D<=a && a<=96*D && 0<=b && b<2*D);
                Z c=a/(n+1),d=b*(n-2)/(n+1);
                assert(0<=c && c<=D && 0<=d && d<=D);
                for(int j=0;j<J;++j) {
                    auto& s=st[j];
                    Z next=mul(a,mul(z[j],s.p))-mul(b,s.q);
                    Z integral=mul(c,mul(r2[j],s.p>>min(s.e,126)))+mul(d,s.v);
                    s.v=s.u;s.u=integral;
                    s.q=s.p;s.p=next;
                    while(s.e>0 && mag(s.p)>16*D) {
                        s.e--;s.p>>=1;s.q>>=1;
                    }
                    assert(mag(s.p)<=128*D && mag(s.u)<3*D);
                    // The growing part of the recurrence needs a relative
                    // residual. Check the mantissa before using that bound.
                    if(I(j)*j*(4*n*n-1)>=4*I(H)*H*(n*n-m*m))assert(s.p>=D/4);
                }
            }
            if(!(n&1))continue;
            for(int j=0;j<J;++j)val[j]=I(st[j].u>>(100-47));
            for(int i=0;i<B;++i){
                Z ar=0,ai=0,br=0,bi=0;
                const Sum *p=&angles[2*i*J], *q=p+J;
                for(int j=0;j<last[i];++j){
                    ar+=Z(p[j].x)*val[j];ai+=Z(p[j].y)*val[j];
                    br+=Z(q[j].x)*val[j];bi+=Z(q[j].y)*val[j];
                }
                auto finish=[&](Z x){return ((x>>(47+logN))*sinc[m])>>47;};
                ar=finish(ar);ai=finish(ai);br=finish(br);bi=finish(bi);
                auto& s=out[i*K+n/2];
                int fac=m?2:1;
                s.cross+=fac*(ar*br+ai*bi);
                s.energy+=fac*(ar*ar+ai*ai+br*br+bi*bi);
            }
        }
    }
    assert(cin.peek()==EOF);
    cout.write(reinterpret_cast<char*>(out.data()),out.size()*sizeof(Score));
    return cout.good()?0:1;
}
