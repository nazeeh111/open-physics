// Bernstein products with integer intervals. The driver supplies the geometry
// and checks the field symmetries, divergences and final rational inequalities.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using Z = __int128;
using I = int64_t;
constexpr int maxd = 52;
constexpr I W = I(1) << 35;
constexpr I report = 1000000000000LL;
Z binom[maxd+1][maxd+1];

struct Interval { I lo = 0, hi = 0; };
struct Slot { int i,j; Z m; };
using Poly = vector<Interval>;
using Vec = array<Poly,3>;
using Exp = array<int,3>;
using Form = array<map<Exp,I>,3>;
vector<Slot> grid[maxd+1];

Z down(Z a,Z b) {
    return a < 0 ? -((-a+b-1)/b) : a/b;
}

Interval bounds(Z lo, Z hi, Z den = 1) {
    assert(lo <= hi && den > 0);
    Z a = down(lo, den), b = -down(-hi, den);
    assert(a >= -(Z(1)<<55) && b <= (Z(1)<<55));
    return {I(a), I(b)};
}

void add(Poly &a,const Poly &b,I num=1,I den=1) {
    assert(a.size() == b.size());
    for (int k=0; k<int(a.size()); ++k) {
        Z s = Z(num)*b[k].lo, t = Z(num)*b[k].hi;
        Interval h = bounds(min(s,t),max(s,t),den);
        a[k] = bounds(Z(a[k].lo)+h.lo,Z(a[k].hi)+h.hi);
    }
}

void init() {
    for (int n=0; n<=maxd; ++n) {
        binom[n][0] = 1;
        for (int k=1; k<=n; ++k)
            binom[n][k] = binom[n-1][k-1]+binom[n-1][k];
        for (int i=0; i<=n; ++i)
            for (int j=0; i+j<=n; ++j) {
                Z m = binom[n][i]*binom[n-i][j];
                assert(m > 0 && m < (Z(1)<<78));
                grid[n].push_back({i,j,m});
            }
    }
}

// Round the control product outwards before averaging. Each product
// has magnitude at most 4096 W after rescaling. At each output index
// the positive weights sum to the multinomial there, below 2^78.
Poly multiply(const Poly &a,int p,const Poly &b,int q) {
    int n = p+q;
    assert(n <= maxd && grid[p].size()==a.size() && grid[q].size()==b.size());
    Poly out(grid[n].size());
    vector<Z> lo(out.size()),hi(out.size());
    for (auto h : b) assert(h.lo >= -64*W && h.hi <= 64*W);
    for (int u=0; u<int(a.size()); ++u) {
        auto x = a[u];
        assert(x.lo >= -64*W && x.hi <= 64*W);
        const auto &s = grid[p][u];
        for (int v=0; v<int(b.size()); ++v) {
            const auto &t = grid[q][v];
            int i=s.i+t.i, j=s.j+t.j, k=i*(2*n+3-i)/2+j;
            Z m = s.m*t.m;
            auto y = b[v];
            Z l = Z(x.lo)*y.lo, r = Z(x.lo)*y.hi;
            Z h = Z(x.hi)*y.lo, w = Z(x.hi)*y.hi;
            lo[k] += m*down(min(min(l,r),min(h,w)),W);
            hi[k] -= m*down(-max(max(l,r),max(h,w)),W);
        }
    }
    for (int k=0; k<int(out.size()); ++k) out[k] = bounds(lo[k],hi[k],grid[n][k].m);
    return out;
}

Poly elevate(const Poly &a,int p,int q) {
    if (p == q) return a;
    return multiply(a,p,Poly(grid[q-p].size(),{W,W}),q-p);
}

int order(Exp a) { return a[0]+a[1]+a[2]; }

struct Substitution {
    const Vec &x;
    map<Exp,Poly> table;
    const Poly &monomial(Exp a) {
        auto it = table.find(a);
        if (it != table.end()) return it->second;
        int d = order(a);
        int j = int(max_element(a.begin(),a.end())-a.begin());
        assert(a[j] > 0);
        Exp b = a;
        --b[j];
        Poly term = d==1 ? x[j] : multiply(x[j],6,monomial(b),6*(d-1));
        return table.emplace(a,std::move(term)).first->second;
    }
};

Z square(Interval a) {
    return max(Z(a.lo)*a.lo,Z(a.hi)*a.hi);
}
Z norm(const Vec &v,int i) {
    return square(v[0][i])+square(v[1][i])+square(v[2][i]);
}

Z radius=0, jump=100*Z(report);
I counts[2]={};
int degree, radial;
I denominator;

Vec field(const Vec &x,const Form &f) {
    Substitution sub{x,{}};
    int n = degree*6;
    vector<Vec> series;
    for (int m=1; m<=degree; m+=2) {
        Vec homogeneous;
        for (int j=0; j<3; ++j) {
            Poly sum(grid[6*m].size());
            for (const auto &[a,val] : f[j])
                if (order(a)==m) add(sum,sub.monomial(a),val,denominator);
            homogeneous[j]=elevate(sum,6*m,n);
        }
        series.push_back(std::move(homogeneous));
    }
    // The coefficient at radial index zero vanishes. At index 'radial'
    // the field is its value on the old face.
    for (int k=1; k<=radial; ++k) {
        Vec v;
        for (int j=0; j<3; ++j) {
            v[j].resize(grid[n].size());
            for (int m=1; m<=min(k,degree); m+=2)
                add(v[j],series[(m-1)/2][j],I(binom[k][m]),I(binom[radial][m]));
        }
        for (int i=0; i<int(grid[n].size()); ++i) radius=max(radius,norm(v,i));
        counts[0]+=I(grid[n].size());
        if (k==radial) return v;
    }
    assert(false);
    return {};
}

void check(Vec u,const Vec &v,const Vec &jac) {
    int d=degree*6;
    Poly h(grid[d+10].size());
    Vec t;
    for (int j=0; j<3; ++j) {
        add(u[j],v[j],-1);
        add(h,multiply(u[j],d,jac[j],10));
        t[j]=elevate(jac[j],10,d+10);
    }
    for (int i=0; i<int(h.size()); ++i) {
        Z low=h[i].lo, sq=norm(t,i);
        assert(low > 0 && low < 64*W && sq>0);
        jump=min(jump,(low*low*report)/sq);
    }
    counts[1]+=I(h.size());
}

Vec read_vec(int d) {
    Vec v;
    for (auto &a:v) {
        a.resize(grid[d].size());
        for (auto &t:a) {
            cin >> t.lo >> t.hi;
            assert(cin && t.lo <= t.hi && t.lo >= -2*W && t.hi <= 2*W);
        }
    }
    return v;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init();
    int patches; I w;
    cin >> w >> degree >> radial >> denominator >> patches;
    assert(w==W && (degree==5 || degree==7) && radial>=degree && radial<=32);
    assert(denominator>0 && patches==288);
    Form forms[8];
    for (auto &f:forms)
        for (auto &row:f) {
            int n;
            cin >> n;
            assert(n>0 && n<=100);
            for (int k=0;k<n;++k) {
                Exp a; I val;
                cin >> a[0] >> a[1] >> a[2] >> val;
                assert(cin && *min_element(a.begin(),a.end())>=0 && order(a)<=degree);
                assert(order(a)%2 && !row.count(a));
                row[a]=val;
            }
        }
    for (int k=0;k<patches;++k) {
        int i,j;
        cin >> i >> j;
        assert(cin && i>=0 && i<8 && j>=0 && j<8);
        Vec a=read_vec(6), b=read_vec(6), jac=read_vec(10);
        check(field(a,forms[i]),field(b,forms[j]),jac);
    }
    cin >> ws;
    assert(cin.eof() && radius < Z(W)*W);
    cout << counts[0] << ' ' << counts[1] << ' '
         << I(-down(-radius*report,Z(W)*W)) << ' ' << I(jump) << '\n';
}
