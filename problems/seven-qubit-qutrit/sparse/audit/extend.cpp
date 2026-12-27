// A second support enumeration. Row prefixes occupy consecutive index
// intervals. The next bit is a suffix on each interval. Columns are
// ordered by weight and then by the sizes of these suffixes.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;

namespace audit {
using I = long long;
#ifdef EIGHTEEN
constexpr int N = 18;
#else
constexpr int N = 17;
#endif
using Mask = unsigned;
int wt(Mask a) { return __builtin_popcount(a); }
Mask bit(int j) { return 1u << j; }
void require(bool ok) { if (!ok) throw runtime_error("array check"); }

// Fast sufficient test of independence over the rationals.
// Represent F_3 by two disjoint sets, one for each nonzero entry.
struct Ternary {
    Mask pos=0, neg=0;
    void minus(Ternary b) {
        Mask x = ~(pos|neg), y = ~(b.pos|b.neg);
        Mask p = (pos&y) | (x&b.neg) | (neg&b.pos);
        Mask n = (neg&y) | (x&b.pos) | (pos&b.neg);
        pos=p; neg=n;
    }
};

bool independent(int d, int m, const Mask* signs) {
    Ternary piv[N]{};
    int rank=0;
    for (int j=0; j<m && m-j+rank>=d; j++) {
        Ternary x{(bit(d)-1)^signs[j], signs[j]};
        while (x.pos|x.neg) {
            int i=__builtin_ctz(x.pos|x.neg);
            if (x.neg&bit(i)) swap(x.pos,x.neg);
            if (!piv[i].pos) {
                piv[i]=x;
                if (++rank==d) return true;
                break;
            }
            x.minus(piv[i]);
        }
    }
    return false;
}

// Fraction-free elimination of sign equations, one coordinate per
// distinct prefix. Any row in their span with a strict sign at one
// coordinate and the same weak sign at every other is an obstruction.
bool masses(int k, int d, const int* words, const int* repeats) {
    Mask col[7]{}, signs[28]{};
    for (int j=0;j<k;j++)
        for (int i=0;i<d;i++) if (words[i]&(1<<j)) col[j]|=bit(i);
    int m=0;
    for (int j=0;j<k;j++) signs[m++]=col[j];
    for (int j=0;j<k;j++)
        for (int i=0;i<j;i++) signs[m++]=col[i]^col[j];
    if (m>=d && independent(d,m,signs)) return false;
    I b[28][N];
    for (int j=0;j<m;j++)
        for (int i=0;i<d;i++) b[j][i]=(signs[j]&bit(i))?-1:1;
    int p=0, label[N]{};
    I denom=1;
    for (int colno=d-1; colno>=0 && p<m; --colno) {
        int u=p;
        while (u<m && !b[u][colno]) ++u;
        if (u==m) continue;
        for (int i=0;i<d;i++) swap(b[u][i],b[p][i]);
        label[p]=colno;
        I pivot=b[p][colno];
        if (colno==0 && p==d-1) return false;
        for (int i=p+1;i<m;i++) {
            I z=b[i][colno];
            for (int j=0;j<colno;j++) {
                __int128 num=__int128(b[i][j])*pivot-__int128(z)*b[p][j];
                require(num%denom==0);
                __int128 x=num/denom;
                require(-(__int128(1)<<44)<x && x<(__int128(1)<<44));
                b[i][j]=I(x);
            }
        }
        denom=pivot;
        ++p;
    }
    if (p>=d) return false;
    // Keep a common denominator by Cramer's rule. Every entry below
    // after division is a signed minor of the original sign matrix.
    bool fixed[N]{};
    for (int i=0;i<p;i++) fixed[label[i]]=true;
    int f[N]{}, n=0;
    for (int i=0;i<d;i++) if (!fixed[i]) f[n++]=i;
    I x[N][N]{};
    for (int j=0;j<n;j++) x[f[j]][j]=denom;
    for (int i=p-1;i>=0;--i) {
        int h=label[i];
        bool ok=false;
        for (int j=0;j<n;j++) {
            __int128 u=0;
            for (int v=0;v<h;v++) u-=__int128(b[i][v])*x[v][j];
            require(u%b[i][h]==0);
            u/=b[i][h];
            require(-(__int128(1)<<44)<u && u<(__int128(1)<<44));
            x[h][j]=I(u);
            if (u*denom>0) ok=true;
        }
        if (!ok) return false;
    }
#ifdef EIGHTEEN
    // The vector x[i]/denom gives the coefficients of the mass of
    // prefix i in the free positive coordinates. Record strict bounds
    // in those coordinates. A constraint with no positive coefficient
    // cannot hold. With two free coordinates intersect the intervals
    // for the ratio of the first to the second. The size test before
    // the optional adjacent pairs reserves room for all remaining
    // single-coordinate inequalities.
    I s[N]{};
    for(int j=0;j<n;j++)for(int i=0;i<d;i++)s[j]+=x[i][j];
    int a=denom>0?1:-1;
    struct Half { I v[N]; };
    Half pos[N*4+1]{};
    int cnt=0;
    auto push=[&](int copies,int i,int h){
        bool any=false,strict=false;
        for(int j=0;j<n;j++){
            I num=(copies>0)? s[j]*copies-8*(x[i][j]+(h<0?0:x[h][j])):x[i][j];
            I c=pos[cnt].v[j]=num*a;
            any|=(c>0);strict|=(c<0);
        }
        if(strict && any)++cnt;
        return any;
    };
    for(int i=0;i<d;i++) {
        if(!push(0,i,-1)||!push(k>=6?1:repeats[i],i,-1))return false;
        if(k==7 && cnt+2*(d-i)+N<4*N)for(int j=0;j<i;j++)if(wt(words[i]^words[j])==1){
            if(cnt>=N*4)break;
            if(!push(1,i,j))return false;
        }
    }
    if(n==2) {
        I lo=0,ld=1,hi=1,hd=0;
        for(int i=0;i<cnt;i++) {
            I u=pos[i].v[0],v=pos[i].v[1];
            if(u<0&&__int128(v)*hd<__int128(-u)*hi){hi=v;hd=-u;}
            if(v<0&&__int128(-v)*ld>__int128(u)*lo){lo=-v;ld=u;}
        }
        if(__int128(lo)*hd>=__int128(hi)*ld)return false;
    }
#else
    if (n==1) {
        I sum=0;
        for (int i=0;i<d;i++) sum+=abs(x[i][0]);
        for (int i=0;i<d;i++) {
            int copies=(k>=6 ? 1 : repeats[i]);
            if (8*abs(x[i][0])>=copies*sum) return false;
        }
    }
#endif
    return true;
}

struct Search {
    int n, select;
    I seen[8]{}, passed[8]{}, leaves=0;
    Mask all, c[7]{};
    int sizes[7]{}, code[N]{};
    Mask block[8][N]{};
    int count[8]{}, mult[8][N]{}, bound[8][N+1]{};
    // A pair of existing columns defines four cells, before and after
    // appending a bit. Triples have equal probabilities within parity.
    struct Pair {
        Mask v[4];
        int total[4];
        bool allowed(Mask b) const {
            int lo[2]={99,99}, hi[2]={0,0};
            for (int i=0;i<4;i++) {
                int x=wt(v[i]&b), y=total[i]-x;
                if (i==1 || i==2) swap(x,y);
                lo[0]=min(lo[0],x); hi[0]=max(hi[0],x);
                lo[1]=min(lo[1],y); hi[1]=max(hi[1],y);
            }
            if (lo[0]<2 && lo[1]<2) return false;
            if ((!lo[0]&&hi[0]) || (!lo[1]&&hi[1])) return false;
            return true;
        }
    } cells[7][7];
    bool canonical(int k, Mask b, int w) const {
        for (int i=k-1;i>=0 && sizes[i]==w;i--) {
            // Greedily minimize the numbers of ones in ordered old cells.
            for (int flip=0;flip<=(2*w==n);flip++) {
                Mask t=flip?(all^b):b;
                for (int j=0;j<count[i];j++) {
                    int a=wt(t&block[i][j]), d=wt(c[i]&block[i][j]);
                    if (a<d) return false;
                    if (a>d) break;
                }
            }
        }
        return true;
    }
    bool transitions() const {
        int a[7]{}, q[7][7][2]{};
        for (int i=0;i<n;i++) for (int j=0;j<i;j++) {
            int w=code[i]^code[j], r=wt(w);
            if (r==1) a[__builtin_ctz(w)]++;
            if (r==2) {
                int h=__builtin_ctz(w), t=__builtin_ctz(w&(w-1));
                ++q[h][t][wt(code[i]&w)%2];
            }
        }
        for (auto r:a) if (r && r<4) return false;
        for (auto& s:q) for (auto& t:s) if (t[0]==1||t[1]==1) return false;
        return true;
    }
    void append(int k, Mask b, int w) {
        for (int j=0;j<k;j++) {
            int both=wt(c[j]&b);
            if (min({both,w-both,sizes[j]-both,n-w-sizes[j]+both})<3) return;
            for (int i=0;i<j;i++) if (!cells[i][j].allowed(b)) return;
        }
        if (!canonical(k,b,w)) return;
        c[k]=b; sizes[k]=w;
        for (int i=0;i<k;i++) {
            auto& t=cells[i][k];
            t.v[0]=all^(c[i]|b); t.v[1]=c[i]&~b;
            t.v[2]=b&~c[i]; t.v[3]=c[i]&b;
            for (int h=0;h<4;h++) t.total[h]=wt(t.v[h]);
        }
        for (int i=0;i<n;i++) if (b&bit(i)) code[i]|=1<<k;
        visit(k+1);
        for (int i=0;i<n;i++) code[i]&=~(1<<k);
    }
    void split(int k, int j, Mask mask, int left, int w) {
        if (j==count[k]) {
            if (!left) append(k,mask,w);
            return;
        }
        int l=mult[k][j], e=bound[k][j+1];
        int low=max(0,left-(n-e)), hi=min(l,left);
        int capacity=1<<(6-k);
        low=max(low,l-capacity); hi=min(hi,capacity);
        for (int t=low;t<=hi;t++)
            split(k,j+1,mask | ((bit(t)-1)<<(e-t)),left-t,w);
    }
    void visit(int k) {
        ++seen[k];
        if (k==3 && select>=0 && seen[k]!=1+select) return;
        int distinct[N], d=0;
        for (int i=0;i<n;) {
            int j=i+1;
            while (j<n && code[i]==code[j]) ++j;
            distinct[d]=code[i]; mult[k][d]=j-i;
            bound[k][d+1]=j;
            block[k][d]=(bit(j)-bit(i));
            ++d; i=j;
        }
        count[k]=d;
        if (k==6 && d<n && n-d<4) return;
        if (k==7 && (d<n || !transitions())) return;
        if (k>=4 && !masses(k,d,distinct,mult[k])) return;
        ++passed[k];
        if (k==7) {
            ++leaves;
            for (int i=0;i<n;i++) cout<<code[i]<<(i+1==n?'\n':' ');
            return;
        }
        int low=(k==0?6:sizes[k-1]);
        for (int w=low;w<=n/2;w++) split(k,0,0,w,w);
    }
    void run(int length, int which) {
        n=length; all=bit(n)-1; select=which;
        visit(0);
        for (auto x:seen) cerr<<x<<" ";
        cerr<<"accepted ";
        for (auto x:passed) cerr<<x<<" ";
        cerr<<"leaves "<<leaves<<endl;
    }
};
}
int main(int argc,char**argv) {
    if (argc!=3) return 1;
    int n=atoi(argv[1]);
#ifdef EIGHTEEN
    if (n!=18) return 1;
#else
    if (n<16 || n>17) return 1;
#endif
    audit::Search a{};
    a.run(n,atoi(argv[2]));
}
