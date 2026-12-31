// Integer Gram-majorant test for the inner region. Run via radial.py.
// The last small pivot calculation is an exact lower bound on a dyadic matrix.
// See the proof note for parameters, approximation errors and interpolation.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using I=int64_t;
using Wide=__int128;
constexpr I S=I(1)<<46;
static_assert((-S-1)>>46 == -2,"arithmetic right shift required");
constexpr I F(I a,I b=1){return I((Wide(a)*S)/b);}
static inline I mul(I a,I b){return I((Wide(a)*b)>>46);}
static inline I divq(I a,I b){assert(b>0);return I((Wide(a)*S)/b);}
static inline I sq(I a){return mul(a,a);}
static inline I root(I a){
    assert(0<=a && a<4*S);
    Wide q=Wide(a)*S;
    I x=I(sqrt(double(q)));
    while(Wide(x)*x>q)--x;
    while(Wide(x+1)*(x+1)<=q)++x;
    assert(x>=0 && Wide(x)*x<=q && Wide(x+1)*(x+1)>q);
    return x;
}
constexpr int P=8;
using V=array<I,P>;
using B=array<V,P>;
using M=array<array<I,16>,16>;
constexpr I R=F(14137166941154LL,10000000000000LL);
struct Face {int f,i,j,d[3];};
array<Face,54> faces;
constexpr I area[3]={F(43802,100000),F(30524,100000),F(55261,100000)};
constexpr I slope[3]={F(111,1000),F(176,1000),0};
// The columns are tangent mean, lower and upper projected RMS,
// third and fourth moment bounds, radius, normal mean and height bound.
constexpr int xi[P]={100,300,250,140,50,20,7,2};
array<V,3> constants;
B moment_bound(int f,I z,I d) {
    const auto &m=constants[f];
    I h=mul(m[7],z),a=mul(m[0],d)+mul(m[6],z);
    I b=mul(m[2],d),lo=sq(max(I(0),mul(m[1],d)-h));
    I r=mul(m[5],d)+h;
    I upper=sq(b+h), d2=sq(d),d3=mul(d2,d),h2=sq(h),h3=mul(h2,h);
    I tri=mul(m[3],d3)+3*mul(sq(b),h)+3*mul(b,h2)+h3;
    I quart=mul(m[4],sq(d2))+4*mul(mul(b,mul(d2,h)),root(m[4]))+6*mul(sq(b),h2)+4*mul(b,h3)+sq(h2);
    B U{};U[0][0]=S;
    assert(lo<=upper+100 && r<F(51,100));
    for(int i=0;i<P;i++)for(int j=i;j<P;j++)if(i+j>0){
        int k=i+j;
        I v=k==1?a:(k==2?upper:(k==3?tri:min(quart,mul(upper,sq(r)))));
        for(int e=4;e<k;e++)v=mul(v,r);
        if(f==2 && k%2)v=0;
        if(i==j)U[i][i]+=v;
        else{
            if(k%2==0){
                I w=k==2?lo:(k==4?sq(lo):0);
                U[i][j]=U[j][i]=(v+w)/2;
                v=(v-w)/2;
            }
            U[i][i]+=v*xi[j]/xi[i]; U[j][j]+=v*xi[i]/xi[j];
        }
    }
    // Absorb all errors in the scalar moment coefficients in matrix order.
    I total=0;
    for(int j=0;j<P;j++)U[j][j]+=F(1,100000);
    for(auto row:U)for(auto q:row){assert(-1000<=q&&q<2*S);total+=abs(q);}
    assert(total<8*S);
    return U;
}

struct Phase {V c,s;};
Phase wave(I x,I w){
    assert(abs(x)<F(7,10) && 0<=w && w<=R);
    I z=mul(w,x);
    // Real/imaginary power series of the complex exponential, through order 18.
    I a=S,c0=S,s0=0;
    for(int k=1;k<=18;k++){
        a=mul(a,z)/k;
        ((k&1)?s0:c0)+=(k&2)?-a:a;
    }
    Phase t;t.c[0]=c0;t.s[0]=s0;
    for(int k=1;k<P;k++){
        t.c[k]=-mul(t.s[k-1],w)/k;
        t.s[k]= mul(t.c[k-1],w)/k;
    }
    return t;
}
struct Level{
    I t,u,v,omega,m0,m1,b0,b1,price[2][3];
    Level(int idx,int n,I loss){
        t=F(idx,n);u=F(201,1000)+mul(t,F(1002,1000)-mul(F(203,1000),t));
        if(idx==n)u=S;
        assert(u>=F(2,10)&&u<=S&&u>=t);
        v=divq(t,u);omega=mul(t,R);
        const I j=S-sq(u),k=S-sq(v);
        I ce=F(101,100),co=F(265,100),mu=F(21,100);
        I d=mul(k,mul(co,F(1,100)+mul(F(4,100),sq(omega))));
        b0=max(I(0),mul(sq(R),sq(u)-sq(t)));
        b1=max(I(0),mul(sq(R),sq(v)-sq(t)));
        m0=mul(ce,j)+mul(mu,sq(u))-b0-d-loss;
        m1=mul(co,k)+mul(mu,sq(v))-b1-d-loss;
        assert(m0>F(1,60)&&m1>F(1,60));
        for(int h=0;h<2;h++){
            I p[]={mul(F(55,100),j),mul(F(70,100),k),F(58,100)};
            for(int z=0;z<3;z++){
                price[h][z]=root(p[z]/(1+h));
                assert((idx==n&&z!=2&&price[h][z]==0)||price[h][z]>F(4,100));
            }
        }
    }
};
// Exact floor of S * sqrt(a/b). Squaring the integer result checks the proposal.
I sqrt_ratio(I a,I b) {
    assert(0<=a && a<=b && 0<b && b<1000000);
    Wide z=(Wide(a)*S*S)/b;
    I p=I(sqrt(double(z)));
    while(Wide(p)*p>z)--p;
    while(Wide(p+1)*(p+1)<=z)++p;
    assert(p>=0&&p<=S&&Wide(p)*p<=z&&Wide(p+1)*(p+1)>z);
    return p;
}
struct Geometry {
    I l,r,g;
    B moments;
    Phase hi[2];
    Geometry(const Face &f,const array<I,3> &th,int M,int N,int L) {
        I a=0,y=0;
        for(int k=0;k<3;k++){
            I x=th[k]*f.d[k]/2;
            a+=x;
            if(f.f==0)y+=mul(abs(f.d[k])==1?F(64,1000):F(-16,1000),x);
            if(f.f==1)y+=mul(f.i/2-1==k?F(-32,1000):(f.j/2-1==k?F(32,1000):0),x);
        }
        I z=divq(a,root(f.f==0?F(5,4):f.f==1?F(3,2):S));
        if(f.f==0)y+=mul(F(14,1000),z);
        l=y+a/2;r=y-a/2;
        I projection=M*f.d[0]+N*f.d[1]+L*f.d[2];
        I num=projection*projection;
        I norm=(M*M+N*N+L*L)*(f.f==0?5:(f.f==1?6:4));
        I u=sqrt_ratio(num,norm),v=sqrt_ratio(norm-num,norm);
        assert(abs(abs(z)-u)<64);
        if(num==norm)assert(u==S && v==0);
        if(num==0)assert(u==0 && v==S);
        I h=slope[f.f]+1;
        I m=max(I(0),u-mul(h,v+1)-1);
        g=divq(sq(m),S+sq(h)+1);
        moments=moment_bound(f.f,u,v);
        assert(g>=0&&g<=S);
        hi[0]=wave(l,R);hi[1]=wave(r,R);
    }
};
array<I,3> direction(int m,int i,int j) {
    I q=m*m+i*i+j*j;
    // Square-root proposals are certified before use.
    I a=I(sqrt(double(Wide(q)*S*S)));
    while(Wide(a)*a>Wide(q)*S*S)--a;
    while(Wide(a+1)*(a+1)<=Wide(q)*S*S)++a;
    assert(Wide(a)*a<=Wide(q)*S*S&&Wide(a+1)*(a+1)>Wide(q)*S*S);
    return {divq(m*S,a),divq(i*S,a),divq(j*S,a)};
}
void add(M& W,const Face& f,const Geometry& H,const Level& p) {
    // Two real fields. Each chamber has two even output rows and, for a barrel pair,
    // two odd output rows. For both parities the sign between incidences is opposite.
    B in[2];int id[8],n=0;
    for(int h=0;h<2;h++){
        int i=h?f.j:f.i, b=(i>=2);
        int q=b?i/2+1:i;
        I sign=1-2*h,same=sign*(1-2*(i%2));
        I e=sign*p.price[b][0],o=same*p.price[b][1];
        I x=sign*p.price[b][2],y=same*p.price[b][2];
        const Phase& a=H.hi[h];Phase t=wave(h?H.r:H.l,p.omega);
        id[n]=q;id[n+1]=8+q;
        if(b){id[n+2]=q+3;id[n+3]=8+q+3;}
        for(int k=0;k<P;k++){
            I z=(k?0:S)-t.c[k];
            in[0][n][k]=mul(e,z);
            in[1][n][k]=mul(e,t.s[k]);
            in[0][n+1][k]=mul(x,mul(p.u,a.c[k]-t.c[k]));
            in[1][n+1][k]=mul(x,mul(p.u,t.s[k])-mul(p.v,a.s[k]));
            if(b){
                in[0][n+2][k]=-mul(o,t.s[k]);
                in[1][n+2][k]=mul(o,z);
                in[0][n+3][k]=mul(y,mul(p.u,a.s[k])-mul(p.v,t.s[k]));
                in[1][n+3][k]=mul(y,mul(p.v,a.c[k]-t.c[k]));
            }
        }
        n+=2+2*b;
    }
    for(int s=0;s<2;s++){
        I den=(s?p.m1:p.m0)+mul(s?p.b1:p.b0,H.g)-F(1,10000000);
        assert(den>F(1,32));
        I weight=divq(area[f.f],den);
        const auto& U=H.moments;const auto& Y=in[s];
        for(int a=0;a<n;a++){
            V prod{};
            for(int l=0;l<P;l++){
                assert(abs(Y[a][l])<3*S);
                for(int k=0;k<P;k++)prod[k]+=mul(U[l][k],Y[a][l]);
            }
            for(int b=0;b<n;b++)if(id[a]<=id[b]){
                I val=0;
                for(int k=0;k<P;k++)val+=mul(prod[k],Y[b][k]);
                assert(abs(val)<80*S && abs(weight)<20*S);
                I& target=W[id[a]][id[b]];
                assert(abs(target)<1000*S);
                target+=mul(val,weight);
            }
        }
    }
}
I positive(M &W) {
    // 16 by 16 real positive definiteness, using exact fixed-point lower Schur complements.
    I bound=F(98,100),lo=S;
    for(int i=0;i<16;i++)for(int j=i;j<16;j++){
        assert(abs(W[i][j])<F(4));
        W[i][j]=(i==j?bound:0)-W[i][j];
    }
    for(int i=0;i<16;i++){
        I p=W[i][i];lo=min(lo,p);
        if(p<=0)return p;
        for(int j=i+1;j<16;j++)for(int k=j;k<16;k++){
            assert(abs(W[i][j])<F(2)&&abs(W[i][k])<F(2));
            Wide d=(Wide(W[i][j])*W[i][k])/p;
            assert(-Wide(F(1000))<d && d<Wide(F(1000)));
            W[j][k]-=I(d)+(j==k?16:0);
            if(j==k && W[j][k]<=0)return W[j][k];
        }
    }
    return lo;
}
int main(){
    int m,n;cin>>m>>n;
    assert(cin&&m>=1&&m<=200&&n>=1&&n<=1000);
    vector<Level> levels;
    for(int z=0;z<=n;z++){
        I loss;cin>>loss;assert(cin&&loss>=0&&loss<S/10);
        levels.emplace_back(z,n,loss);
    }
    for(Face& f:faces){
        cin>>f.f>>f.i>>f.j>>f.d[0]>>f.d[1]>>f.d[2];
        assert(cin&&0<=f.f&&f.f<3&&0<=f.i&&f.i<f.j&&f.j<8);
    }
    for(auto& row:constants)for(auto& z:row){
        I p;cin>>p;assert(cin&&0<=p&&p<=1000000);z=F(p,1000000);
    }
    I count=0,lo=S;
    for(int i=0;i<=m;i++)for(int j=0;j<=i;j++){
        vector<Geometry> G;
        auto th=direction(m,i,j);
        for(auto& f:faces)G.emplace_back(f,th,m,i,j);
        for(int z=0;z<=n;z++){
            M W{};
            for(int t=0;t<54;t++)add(W,faces[t],G[t],levels[z]);
            I v=positive(W);
            if(v<=0){cerr<<"failed angular node "<<i<<" "<<j<<" radial "<<z<<" pivot "<<v<<endl;return 1;}
            count++;lo=min(lo,v);
        }
        if(j==i && (i%8==0 || i==m))cout<<"through angular row "<<i<<" of "<<m<<" lower matrices "<<count<<endl;
    }
    assert(count==I(n+1)*(m+1)*(m+2)/2);
    cout<<"all "<<count<<" direction-radius pairs passed, minimum lower pivot "<<lo<<" / "<<S<<endl;
}

