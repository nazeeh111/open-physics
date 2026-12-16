// Replay a positive mixture on each part of the five-node cover.
// No optimizer or floating point. Angles index sin^2(j*pi/(2D)).
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using Z=__int128_t;
using I=int64_t;
constexpr int D=1024, K=128;
constexpr I T=I(1)<<32, R=I(1)<<42, W=I(1)<<46, unit=(R/T)*W;
constexpr array<int,5> low={0,461,674,863,0},high={269,675,864,D,D};
constexpr array<int,5> lhs={0,65,86,97,0},rhs={40,86,97,100,100};
I abs_i(I a){assert(a!=INT64_MIN);return a<0?-a:a;}
I read_i(){I n;cin.read((char*)&n,sizeof(I));assert(cin);return n;}
I up(Z x,Z d){assert(x>=0 && d>0 && (x+d-1)/d<(Z(1)<<60));return (x+d-1)/d;}
I B,goal;
vector<I> values;
I& at(int i,int code,int j){return values[(code*(D+1)+j)*B+i];}

void build(){
    B=read_i();goal=read_i();
    assert(1<=B && B<=1024 && goal==185757336*16LL);
    values.resize(6*(D+1)*B);
    array<I,2*D> c;
    for(I& x:c){x=read_i();assert(abs_i(x)<=W+1);}
    for(int i=0;i<5;i++){
        // Enclose each of the four anchor intervals, and [0,1] for the extra node.
        if(low[i])assert(Z(W-c[low[i]]+2)*10000<=Z(2*W)*lhs[i]*lhs[i]);
        if(high[i]<D)assert(Z(W-c[high[i]]-2)*10000>=Z(2*W)*rhs[i]*rhs[i]);
    }
    vector<I> tab((D+1)*K);
    for(int j=0;j<=D;j++)for(int k=0;k<K;k++)tab[j*K+k]=c[(j*k)%(2*D)];
    for(int i=0;i<B;i++)for(int r=0;r<3;r++){
        array<I,K> a;
        Z h0=0,h2=0,h4=0;
        for(int k=0;k<K;k++){
            a[k]=read_i();
            Z b=abs_i(a[k]);
            h0+=b;h2+=b*k*k;h4+=b*k*k*k*k;
        }
        assert(h0<(Z(1)<<51));
        const I err=up(Z(K)*W+2*h0,unit);
        const I err2=up(2*h2,unit)+up(5*h4,4*(R/T)*D*D);
        array<Z,D+1> f,f2;
        for(int j=0;j<=D;j++){
            Z v=0,w=0;
            for(int k=0;k<K;k++){
                Z q=Z(a[k])*tab[j*K+k];
                v+=q;w+=q*(k*k);
            }
            f[j]=v;f2[j]=w;
        }
        // If F=sum a_k cos(2k theta)/R, then F''=-4 F_2.
        // Only positive second derivative can make a secant too high.
        for(int sign:{1,-1})for(int j=0;j<=D;j++){
            Z worst=0;
            for(int u=max(0,j-1);u<=min(D,j+1);u++)worst=max(worst,-sign*f2[u]);
            I pad=err+up(5*Z(err2+up(worst,unit)),4*D*D);
            Z value=((sign*f[j])>>56)-pad-(r==0?sign*goal:0);
            assert(-(Z(1)<<56)<value && value<(Z(1)<<56));
            at(i,2*r+(sign<0),j)=I(value);
        }
    }
}
struct Interval {int lo,hi,code=0;};
using Task=array<Interval,5>;
I nodes,mixes,deepest;
void compare(const Task& t){
    mixes++;
    I n=read_i();assert(n>=1 && n<=18);
    array<int,18> ids;
    array<I,18> w;
    for(int j=0;j<n;j++){
        auto k=read_i();assert(0<=k && k<B);ids[j]=int(k);
        w[j]=read_i();assert(0<w[j] && w[j]<=(I(1)<<39));
    }
    for(auto [l,h,code]:t){
        assert(0<=l && l<h && h<=D && 0<=code && code<=4);
        for(int k=l;k<=h;k++){
            Z s=0;
            for(int j=0;j<n;j++)s+=Z(w[j])*at(ids[j],code,k);
            if(s<=0){
                cerr<<"Nonpositive mixture at comparison "<<mixes<<" row "<<code<<" endpoint "<<k<<"\n";
                exit(1);
            }
        }
    }
}
void visit(const array<int,5>& start,int width,bool negative,int depth){
    nodes++;deepest=max(deepest,I(depth));
    Task t;
    for(int j=0;j<5;j++){
        t[j]={max(start[j],low[j]),min(start[j]+width,high[j])};
        assert(t[j].lo<t[j].hi);
    }
    auto mode=read_i();
    if(mode==0){
        assert(width>=2);
        for(int branch=0;branch<32;branch++){
            auto x=start;bool ok=true;
            for(int j=0;j<5;j++){
                if((branch>>j)&1)x[j]+=width/2;
                if(x[j]>=high[j] || x[j]+width/2<=low[j])ok=false;
            }
            if(ok)visit(x,width/2,negative,depth+1);
        }
        return;
    }
    assert(mode==1 || (negative && mode>=2 && mode<=8));
    if(negative)t[4].code=1;
    if(mode==1){compare(t);return;}
    const auto [l,r,c]=t[4];
    if(mode<=5){
        int i=int(mode-2);
        auto [a,h,_]=t[i];
        // Test each possible ordering. In each, split according to the
        // sign of the mass left after cancellation of the two weights.
        for(int k=0;k<2;k++){
            if((k==0 && r<a) || (k==1 && l>h))continue;
            Task x=t;
            x[4]={min(l,a),max(r,h),3-k};
            compare(x);x[i]=t[4];compare(x);
        }
    }else{
        // Taylor expansion about the negative node, with a positive remainder.
        int i=int(mode-6);
        for(int k=0;k<4;k++){
            Task x=t;
            x[4]={min({l,t[i].lo,t[i+1].lo}),max({r,t[i].hi,t[i+1].hi}),4};
            x[i]={l,r,k%2};
            x[i+1]={l,r,2+k/2};
            compare(x);
        }
    }
}
int main(){
    static_assert(endian::native==endian::little);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    build();
    for(int k=0;k<2;k++){
        nodes=mixes=deepest=0;
        visit({0,0,0,0,0},D,k==1,0);
        cout<<(k?"Signed":"Positive")<<" cover, boxes "<<nodes<<", depth "<<deepest<<", mixtures "<<mixes<<"\n";
    }
    assert(cin.peek()==EOF);
}
