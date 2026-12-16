// Check signed secants of the mixtures on a twice finer grid.
// This file consumes a list of independent interval comparisons from cones.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using I=int64_t;
using X=__int128_t;
constexpr int D=2048,K=128;
constexpr X W=X(1)<<49, U=X(1)<<44, T=X(1)<<36;
constexpr X denom=(U/T)*W, scale=500*X(D)*D;
static_assert(endian::native==endian::little);
I read_i(){
    I a;
    cin.read(reinterpret_cast<char*>(&a),sizeof(a));
    assert(cin);
    return a;
}
X mag(X a){return a<0?-a:a;}
I save(X x){assert(mag(x)<(X(1)<<61));return I(x);}
struct Item { I f, q; };
struct Test {
    vector<Item> grid;
    I err,err2;
    Test(I target, const vector<I>& table){
        array<I,K> coeff;
        X h=0,k2=0,k4=0;
        for(int j=0;j<K;j++){
            coeff[j]=read_i();
            X x=mag(coeff[j]);
            h+=x;k2+=x*j*j;k4+=x*j*j*j*j;
        }
        assert(h<(X(1)<<54));
        // Include the endpoint floor and the error of tabulated cosines.
        err=save(2+(2*h+K*W)/denom);
        err2=save(3+2*k2/denom+617*k4/((U/T)*scale));
        grid.resize(D+1);
        for(int j=0;j<=D;j++){
            X v=0,z=0;
            for(int u=0;u<K;u++){
                X t=X(coeff[u])*table[(u*j)%(2*D)];
                v+=t;z+=t*u*u;
            }
            grid[j]={save((v>>57)-target),save(z>>57)};
        }
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    I count=read_i(),target=read_i();
    assert(0<count && count<=1024 && 250*target>=173*T && target<T);
    vector<I> table(2*D);
    for(I& v:table){v=read_i();assert(mag(v)<=W+1);}
    vector<Test> data;
    for(int i=0;i<count;i++)for(int r=0;r<3;r++)
        data.emplace_back(r?0:target,table);
    I checks=0,cells=0;
    for(;;){
        I n=read_i();
        if(!n)break;
        assert(n>0 && n<=18);
        array<I,18> ix,price;
        for(int a=0;a<n;a++){
            ix[a]=read_i();price[a]=read_i();
            assert(ix[a]>=0 && ix[a]<count && price[a]>0 && price[a]<=(I(1)<<39));
        }
        for(int task=0;task<5;task++){
            I s=read_i(),lo=read_i(),hi=read_i();
            assert(mag(s)<=3 && mag(s)>0 && lo>=0 && lo<hi && hi<=D);
            I sg=s>0?1:-1;
            // For each row of the mixture, put all rounding losses outside the sum.
            X loss=0,loss2=0;
            array<const Item*,18> rows;
            for(int j=0;j<n;j++){
                auto& q=data[3*ix[j]+abs(s)-1];
                rows[j]=q.grid.data();
                loss+=X(price[j])*q.err;
                loss2+=X(price[j])*q.err2;
            }
            X prev=0,curve=0;
            for(int k=lo;k<=hi;k++){
                X value=-loss,second=loss2;
                for(int j=0;j<n;j++){
                    auto [v,z]=rows[j][k];
                    X cost=sg*price[j];
                    value+=cost*v;second-=cost*z;
                }
                assert(value>0 && value<(X(1)<<94));
                if(k>lo){
                    // Sup of the positive curvature of the combined function.
                    assert(min(value,prev)*scale>617*max(curve,second));
                    cells++;
                }
                prev=value;curve=second;
            }
        }
        checks++;
    }
    assert(cin.peek()==EOF && checks>0);
    cout<<"Verified "<<checks<<" mixtures on "<<cells<<" fine cells.\n";
}
