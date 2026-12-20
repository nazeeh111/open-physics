// Whole-number checks for the entropic spectral bounds.
// Compile as C++17 with signed 128-bit integers and trapping signed overflow.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <limits>
#include <string>
#include <vector>
using namespace std;
using Z = __int128;
using I = int64_t;
constexpr int N=30000, n=6;
constexpr I L=1000000000000LL, q=1000023105172LL;
using Spectrum = array<int,n>;
using Triple = array<int,3>;
using Poly = array<Z,n+1>;

void need(bool ok, const char* reason) {
    if (!ok) throw runtime_error(reason);
}
struct Pair { Z a=0,b=0; };  // a + b i sqrt(3)
using Matrix = array<array<Pair,n>,n>;

// The number of eigenvalues strictly above k, via the translated polynomial.
int above(const Poly& c, int k) {
    Poly p=c;
    for (int i=1;i<=n;i++) for (int j=1;j<=n+1-i;j++)
        p[j]+=k*p[j-1];
    bool neg=false;
    int changes=0;
    for (Z a:p) if (a!=0) {
        changes+=neg!=(a<0);
        neg=(a<0);
    }
    return changes;
}
Poly characteristic(const Matrix& a) {
    Matrix b{};
    Poly c{}; c[0]=1;
    for (int j=0;j<n;j++) {
        b[j][j].a=1;
        for (int k=0;k<n;k++) {
            need(a[j][k].a==a[k][j].a && a[j][k].b==-a[k][j].b,
                 "non-Hermitian input");
        }
    }
    // Faddeev-LeVerrier. The accumulator is Hermitian since it is
    // a real polynomial in a. Only its lower triangle is needed.
    for (int t=1;t<=n;t++) {
        Matrix p{};
        for (int j=0;j<n;j++) for (int k=0;k<=j;k++) {
            Pair e;
            for (int m=0;m<n;m++) {
                auto x=a[j][m], y=b[m][k];
                e.a+=x.a*y.a-3*x.b*y.b;
                e.b+=x.b*y.a+x.a*y.b;
            }
            p[j][k]=e; p[k][j]={e.a,-e.b};
            if (j==k) {
                need(!e.b, "non-real trace term");
                c[t]-=e.a;
            }
        }
        need(c[t]%t==0, "nonintegral coefficient");
        c[t]/=t;
        for (int k=0;k<n;k++) p[k][k].a+=c[t];
        b=p;
    }
    for (auto row:b) for (auto x:row) need(!x.a && !x.b,"polynomial residual");
    return c;
}
Spectrum ceiling(const Poly& p, int size=6) {
    int bottom=-25*N, top=25*N;
    need(above(p,bottom)==6 && above(p,top)==0,"spectral range");
    Spectrum eig{};
    for (int i=0;i<size;i++) {
        int l=bottom, r=top;
        while (l+1<r) {
            int m=l+(r-l)/2;
            if (above(p,m)>i) l=m;
            else r=m;
        }
        eig[i]=r;
        top=r;
    }
    return eig;
}
// Lower and upper multiples of 1/L for the powers of two.
// The exponent has denominator N. Each log result is rounded up.
struct Bounds {
    array<I,N> lo{},hi{};
    Bounds() {
        lo[0]=hi[0]=L;
        for (int k=1;k<N;k++) {
            lo[k]=Z(lo[k-1])*q/L;
            hi[k]=(Z(hi[k-1])*(q+1)+L-1)/L;
            need(lo[k]>lo[k-1] && lo[k]<=hi[k] && hi[k]<2*L,"power ladder");
        }
    }
    I pow2(int k, bool upper) const {
        int a=k/N, b=k%N;
        if (b<0) { b+=N; --a; }
        need(a>=-26 && a<=20,"power range");
        I m=upper?hi[b]:lo[b];
        if (a>=0) return m*(I(1)<<a);
        I denom=I(1)<<(-a);
        return (m+(upper?denom-1:0))/denom;
    }
    int log2upper(I x) const {
        int l=-26*N, r=20*N;
        need(x>0 && pow2(r,false)>=x, "log range");
        while (l+1<r) {
            int m=l+(r-l)/2;
            if (pow2(m,false)>=x) r=m;
            else l=m;
        }
        return r;
    }
};
const Bounds B;
struct Knot {int line,offset,priority;};
Knot nodes[5][64]{};
Knot readK(int k) {
    if (k==-1) return {0,5000,0};
    need(k>=0 && k<630,"bad chord index");
    int r=k%10,b=(r<5?4-r:r-5);
    return nodes[b][k/10+1];
}
int m(int k) { return (k%10<5?-1:1)*readK(k).line; }
int c(int k) { return readK(k).offset; }
struct Row { int y,s,limit; };
Row rows[14]{};
Matrix field(Triple v,Triple u,int x,int y,int z) {
    Matrix h{};
    for (int j=0;j<6;j++) for (int k=0;k<6;k++) {
        int a=j/3,b=k/3,i=j%3,l=k%3;
        int re=0,im=0;
        if (i==l) {
            if (a==b) re+=6*(c(v[i])+(1-2*a)*(m(v[i])+z));
            else { re+=6*x; im+=6*(a?y:-y); }
        }
        for (int t=0;t<3;t++) {
            int f=(a==b ? c(u[t]) : m(u[t])), p=((i-l+3)*t)%3;
            re+=(p==0?2:-1)*f;
            im+=(p==0?0:(p==1?1:-1))*f;
        }
        h[j][k]={re,im};
    }
    if (v[0]==-1) { // The (-,0) cell annihilates the state.
        for (int j=0;j<6;j++) { h[3][j]={}; h[j][3]={}; }
        h[3][3]={-16*N,0};
    }
    return h;
}
vector<Triple> reps() {
    vector<Triple> r;
    for(int i=0;i<10;i++) for(int j=i;j<10;j++) for(int k=j;k<10;k++)
        if(Triple{i,j,k} < Triple{9-k,9-j,9-i}) r.push_back({i,j,k});
    need(r.size()==110,"representatives");
    return r;
}
void examples() {
    Matrix a{};
    need(ceiling(characteristic(a))==Spectrum{},"zero case");
    for(int j=0;j<6;j++) a[j][j].a=5;
    a[0][1].b=1; a[1][0].b=-1;
    need(ceiling(characteristic(a))==Spectrum{7,5,5,5,5,4},"shifted test");
    auto b=field({5,5,5},{5,5,5},0,0,0);
    auto s=ceiling(characteristic(b));
    int v=6*1406;
    need(s[0]==s[2] && s[3]==s[5] && s[5]==1-s[0] &&
         2*v*v<=s[0]*s[0] && (s[0]-1)*(s[0]-1)<2*v*v,"constant test");
    need(B.log2upper(B.pow2(0,true)+B.pow2(0,true))==N,"log test");
}
bool record_all=false;
struct Tree {
    I visits=0, splits=0;
    int depth=0, highest=-100000000;
    void inspect(Triple v,Triple u,int x,int y,int z,int limit,int d) {
        bool omit=(v[0]==-1);
        auto e=ceiling(characteristic(field(v,u,x,y,z)),omit?2:6);
        int a=B.log2upper(B.pow2(e[0],true)+B.pow2(e[1],true));
        int f=100*a;
        if (!omit) {
            int b=B.log2upper(B.pow2(e[2],true)+B.pow2(e[3],true)+
                              B.pow2(e[4],true)+B.pow2(e[5],true));
            f=max({100*a,96*a+4*b+342000,93*a+7*b+558000});
        }
        visits++;
        // A reproducible subsample for the independent check in audit.py.
        if (record_all || visits%587==1 || d>depth || (f<=100*limit && f>highest)) {
            cout<<"audit";
            for (int k:v) cout<<" "<<k;
            for (int k:u) cout<<" "<<k;
            cout<<" "<<x<<" "<<y<<" "<<z;
            for (int k:e) cout<<" "<<k;
            cout<<" "<<f<<"\n";
        }
        depth=max(depth,d);
        if (f<=100*limit) {
            highest=max(highest,f);
            return;
        }
        // Split just one interval. Both children must pass.
        int *choice=nullptr, price=0;
        for(int j=0;j<6;j++) {
            int &b=j<3?v[j]:u[j-3];
            if(readK(b).priority>price) { choice=&b; price=readK(b).priority; }
        }
        need(choice && d<30,"failed spectral bound");
        splits++;
        int k=*choice;
        *choice=(2*(k/10)+1)*10+k%10;
        inspect(v,u,x,y,z,limit,d+1);
        *choice+=10;
        inspect(v,u,x,y,z,limit,d+1);
    }
    void report(int i, int count) const {
        need(visits==count+2*splits,"missing tuples");
        cout<<"cover "<<i<<" "<<visits<<" "<<splits<<" "<<depth<<" "<<highest<<endl;
    }
};
vector<int> signs(int a) {
    return a ? vector<int>{-a,a}:vector<int>{0};
}
int main(int argc, char** argv) {
    record_all = argc==2 && string(argv[1])=="--audit-all";
    need(argc==1 || record_all,"unknown argument");
    static_assert(numeric_limits<int>::digits>=31);
    // nodes.py supplies and checks all rows and all 315 chords.
    for(auto &r:rows) {
        cin>>r.y>>r.s>>r.limit;
        need(cin.good() && 0<=r.y && r.y<=4000 && 0<=r.s && r.s<=1300
             && 0<r.limit && r.limit<=90000,"tilt row");
    }
    for(auto &r:nodes) for(int k=1;k<64;k++) {
        auto &a=r[k];
        cin>>a.line>>a.offset>>a.priority;
        need(cin.good() && a.line>0 && a.line<=30000 && a.offset>=-25000
             && a.offset<=5000 && a.priority>=0 && (k<32)==(a.priority>0),"bad chord");
    }
    int extra;
    need(!(cin>>extra) && cin.eof(),"extra input");
    examples();
    auto v=reps();
    for(int r=0;r<13;r++) {
        auto [y,s,limit]=rows[r];
        Tree tr;
        for(size_t i=0;i<v.size();i++) for(size_t j=i;j<v.size();j++)
            for(int x:signs(s)) for(int z:signs(s)) for(int t:signs(y))
                tr.inspect(v[i],v[j],x,t,z,limit,0);
        tr.report(r,6105*(s?4:1)*(y?2:1));
    }
    // One missing cell. Fix its name before using the remaining symmetries.
    auto [y,s,limit]=rows[13];
    need(s==0 && y>0,"zero-cell tilt");
    Tree tr;
    for(int i=0;i<10;i++) for(int j=i;j<10;j++) for(auto u:v)
        for(int t:signs(y)) tr.inspect(Triple{-1,i,j},u,0,t,0,limit,0);
    tr.report(13,12100);
    cout<<"All spectral covers passed."<<endl;
}
