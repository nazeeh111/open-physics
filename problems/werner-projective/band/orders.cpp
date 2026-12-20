// Independent projection with fixed degree and descending order.
// The driver supplies enclosures for the scalar inputs.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <type_traits>
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
using namespace std;
using I=int64_t;
using Z=__int128_t;
static_assert(endian::native==endian::little && sizeof(int)==4 && sizeof(Z)==16);
constexpr Z D=Z(1)<<102;       // recurrence units
constexpr Z P=Z(1)<<76;        // boundary sines over pi
constexpr Z R=Z(1)<<58;        // grouped boundary weights and integrals
constexpr Z S=Z(1)<<50;        // final Fourier coefficient

Z absz(Z q) { return q<0?-q:q; }
Z product(Z x,Z y){
    // Multiply, dropping low by low. The error is below 2 units.
    Z a=x>>51,b=y>>51;
    constexpr Z mask=(Z(1)<<51)-1;
    return a*b+((a*(y&mask)+b*(x&mask))>>51);
}
template<class T> void take(vector<T>& v) {
    static_assert(is_trivially_copyable_v<T>);
    cin.read(reinterpret_cast<char*>(v.data()),sizeof(T)*v.size());
    assert(cin);
}
struct Meridian{
    Z q=0, qnext=0, u=0, unext=0;
    int exponent=0;
};
struct Weight{
    I c,s;
};
int main(){
    cin.tie(nullptr);
    ios::sync_with_stdio(false);
    vector<int> h(5);
    take(h);
    int K=h[0],H=h[1],B=h[2],N=h[3],J=h[4];
    assert(K>=1 && K<=2048 && H>=2 && H<=4096 && has_single_bit(unsigned(H)));
    assert(B>=1 && B<=1024 && N>=8 && N<=4096 && has_single_bit(unsigned(N)));
    assert(J>=1 && 8*(J-1)<=7*H);
    vector<int> heights(B*2*N);
    vector<Z> w(2*N),ratio(J),radius(J);
    take(heights); take(w);take(ratio);take(radius);
    for(int x:heights)assert(abs(I(x))<=4096*(J-1));
    for(Z x:w)assert(absz(x)<=P/2);
    for(Z x:ratio)assert(x>=0 && x<2*D);
    for(Z x:radius)assert(x>=D/3 && x<=D);
    // Above this last height both rows in the pair are identically zero
    // in the grouped sum. The extra cell covers fractional interpolation.
    vector<int> last(B,1);
    for(int i=0;i<B;i++){
        for(int j=0;j<2*N;j++){
            int top=(abs(heights[2*i*N+j])+4095)/4096+1;
            last[i]=max(last[i],top);
        }
        assert(last[i]<=J);
    }
    vector<Meridian> state(K*J);
    vector<Z> diag(3*J);
    for(int i=0;i<K;i++){
        take(diag);
        for(int j=0;j<J;j++){
            auto &t=state[i*J+j];
            t.q=diag[j*3];t.u=diag[j*3+1];
            Z e=diag[j*3+2];
            assert(0<=e && e<=8192 && t.q>=D/2 && t.q<32*D && absz(t.u)<2*D);
            t.exponent=int(e);
        }
    }
    vector<Z> out(2*K*B),tmp(2*J);
    vector<Weight> wt(B*2*J);
    vector<I> U(J);
    for(int m=2*K-1;m>=0;--m){
        if(m%128==0)cerr<<"remaining orders "<<m<<"\n";
        // Integrate each longitude sector by endpoint differences.
        for(int b=0;b<B*2;b++){
            fill(tmp.begin(),tmp.end(),0);
            int j0=0;
            for(int i=0;i<N;i++){
                int z=heights[b*N+i],k=2*(abs(z)/4096),r=abs(z)%4096;
                int j1=(m*(i+1))%(2*N);
                Z x=m?w[j1]-w[j0]:P/N;
                Z y=w[(j0+N/2)%(2*N)]-w[(j1+N/2)%(2*N)];
                if((m&1) && z<0){x=-x;y=-y;}
                Z xx=(x*r)>>12,yy=(y*r)>>12;
                tmp[k]+=x-xx; tmp[k+1]+=y-yy;
                if(r){tmp[k+2]+=xx;tmp[k+3]+=yy;}
                j0=j1;
            }
            Z scale=max(1,m)*(P/R);
            Z cx=0,sy=0;
            for(int j=0;j<J;j++){
                Z x=tmp[2*j]/scale,y=tmp[2*j+1]/scale;
                assert(absz(x)<2*R && absz(y)<2*R);
                cx+=absz(x);sy+=absz(y);
                wt[b*J+j]={I(x),I(y)};
            }
            assert(cx<2*R && sy<2*R);
        }
        // q_{n,m-1} and U_{n,m-1} use only orders m,m+1 at the same degree.
        vector<Z> coefficients(m?2*(K-m/2):0);
        if(m)take(coefficients);
        for(int i=m/2;i<K;i++){
            auto *t=state.data()+i*J;
            for(int j=0;j<J;j++) U[j]=I(t[j].u>>(102-58));
            for(int b=0;b<B;b++){
                Z ac=0,as=0,bc=0,bs=0;
                auto *a=wt.data()+b*2*J,*g=a+J;
                for(int j=0;j<last[b];j++){
                    ac+=Z(U[j])*a[j].c;as+=Z(U[j])*a[j].s;
                    bc+=Z(U[j])*g[j].c;bs+=Z(U[j])*g[j].s;
                }
                ac>>=66;as>>=66;bc>>=66;bs>>=66;
                assert(absz(ac)<4*S && absz(as)<4*S && absz(bc)<4*S && absz(bs)<4*S);
                out[2*(b*K+i)]+=(m?2:1)*(ac*bc+as*bs);
                out[2*(b*K+i)+1]+=(m?2:1)*(ac*ac+as*as+bc*bc+bs*bs);
            }
            if(!m)continue;
            const int n=2*i+1;
            Z a=coefficients[2*(i-m/2)],b=coefficients[2*(i-m/2)+1];
            assert(0<a && a<=96*D && 0<=b && b<=D);
            Z c=a/(m+1),d=(m-1)*b/(m+1);
            assert(0<=c && c<=D && 0<=d && d<=D);
            for(int j=0;j<J;j++){
                auto& row=t[j];
                Z next=product(a,product(ratio[j],row.q))-product(b,row.qnext);
                Z area=product(c,product(radius[j],row.q>>min(row.exponent,126)))+product(d,row.unext);
                row.unext=row.u; row.u=area;
                row.qnext=row.q; row.q=next;
                while(row.exponent && absz(row.q)>16*D){
                    --row.exponent; row.q>>=1; row.qnext>>=1;
                }
                assert(absz(row.u)<2*D && absz(row.q)<=128*D);
                if(I(m)*m*j*j>=I(n+m)*(n-m+1)*(H*H-j*j))assert(row.q>=D/4);
            }
        }
    }
    assert(cin.peek()==EOF);
    cout.write(reinterpret_cast<char*>(out.data()),sizeof(Z)*out.size());
    return cout.good()?0:1;
}
