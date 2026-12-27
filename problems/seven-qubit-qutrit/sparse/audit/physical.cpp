// Work out the changes of basis on all 128 entries, with Gaussian integers.
// No list of transformed errors or signs is supplied.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using Frame = array<int,7>;
struct Z {
    long long a,b;
};
Z operator+(Z a,Z b) { return {a.a+b.a,a.b+b.b}; }
Z operator-(Z a) { return {-a.a,-a.b}; }
Z operator*(Z a,Z b) { return {a.a*b.a-a.b*b.b,a.b*b.a+a.a*b.b}; }
bool operator==(Z a,Z b) { return a.a==b.a && a.b==b.b; }
Z bar(Z v) { return {v.a,-v.b}; }
using State = array<Z,128>;
using Basis = array<State,128>;
constexpr Z one{1,0},zero{0,0},imag{0,1};
const Z units[4]={one,imag,-one,-imag};
void test(bool p) { if (!p) throw runtime_error("physical matrix test"); }
int weight(int n) { return __builtin_popcount(unsigned(n)); }
int parity(int n) { return weight(n)&1; }
int bracket(int p,int q) { return parity(((p>>7)&q)^((q>>7)&p)); }
State act(int word,const State& x) {
    int p=word&127,q=word>>7;
    auto c=units[weight(p&q)%4];
    State y{};
    for (int s=0;s<128;s++) y[s^p]=(parity(q&s)?-c:c)*x[s];
    return y;
}
Z inner(const State& x,const State& y) {
    Z z{};
    for (int i=0;i<128;i++) z=z+bar(x[i])*y[i];
    return z;
}

struct Coordinates {
    int g,a,b,t;
    int A[128]{};
    Frame x{},z{};
    State G[4]{};
    Basis C{};
    long long norm=0;

    // Use a different order on the auxiliary checks and on the two
    // transverse logical axes from the symbolic calculation.
    Coordinates(int number,int u,int v,int q,int p,int r,int l,int m):
        g(number),a(u),b(v),t(q) {
        int adj[7]{};
        for (int j=1;j<7;j++) for (int i=0;i<j;i++) if (g>>(j*(j-1)/2+i)&1) {
            adj[i]|=1<<j; adj[j]|=1<<i;
        }
        for (int k=0;k<128;k++) {
            int d=0;
            for (int i=0;i<7;i++) if (k>>i&1) {
                A[k]^=adj[i]; d+=weight(k&adj[i]);
            }
            for (int h=0;h<4;h++) {
                int w=(h&1?a:0)^(h&2?b:0);
                G[h][k]=((d/2+weight(k&w))&1)?-one:one;
            }
        }
        z[0]=logical(p); z[1]=logical(r);
        x[0]=logical(l); x[1]=logical(m);
        vector<int> L{0};
        for (int w=127,k=2;w>=1;w--) if (!parity(a&w) && !parity(b&w)) {
            if (find(L.begin(),L.end(),w)!=L.end()) continue;
            int h=int(L.size());
            for (int j=0;j<h;j++) L.push_back(L[j]^w);
            z.at(k++)=w|(A[w]<<7);
        }
        test(L.size()==32);
        for (int i=2;i<7;i++) {
            // Solve the seven pairing requirements and commute with all
            // previously chosen partners. The target space is tiny.
            for (int h=1;h<16384;h++) {
                bool good=true;
                for (int k=0;k<7;k++)
                    if (bracket(h,z[k])!=(k==i) || (k<i && bracket(h,x[k]))) {
                        good=false; break;
                    }
                if (good) { x[i]=h; break; }
            }
            test(x[i]!=0);
        }
        for (int i=0;i<7;i++) for (int k=0;k<7;k++)
            test(!bracket(x[i],x[k]) && !bracket(z[i],z[k]) && bracket(x[i],z[k])==(i==k));

        // Start in the graph space, choose a joint positive eigenvector
        // for the two marked logical operators and apply actual Paulis.
        for (auto V:G) {
            for (int k=0;k<2;k++) {
                auto H=act(z[k],V);
                for (int i=0;i<128;i++) V[i]=V[i]+H[i];
            }
            Z r0=inner(V,V);
            if (r0.a>0) {
                norm=r0.a;
                C[0]=V;
                break;
            }
        }
        test(norm>0 && norm<=2048);
        for (int i=1;i<128;i++)
            C[i]=act(x[__builtin_ctz(i)],C[i&(i-1)]);
        for (int i=0;i<128;i++) for (int j=0;j<=i;j++)
            test(inner(C[i],C[j])==Z{i==j?norm:0,0});
        for (int i=0;i<7;i++) for (int j=0;j<128;j++) {
            auto V=act(z[i],C[j]);
            bool pos=(inner(C[0],act(z[i],C[0])).a>0);
            if (i<2) test(pos);
            for (int k=0;k<128;k++) test(V[k]==((pos!=bool((j>>i)&1))?C[j][k]:-C[j][k]));
        }
        for (int w:{p,r}) {
            // An actual physical representative supported on at most two sites.
            bool found=false;
            for (int h=0;h<16384;h++) if (weight((h&127)|(h>>7))<=2) {
                int y=h^logical(w), k=y&127;
                if ((y>>7)==A[k] && !parity(k&a) && !parity(k&b)) found=true;
            }
            test(found);
        }
        // The four logical coordinates are in the graph space. Their
        // quadratic form q_t becomes a nonzero multiple of the determinant.
        Z D[4][4]{};
        for (int j=0;j<4;j++) {
            for (int k=0;k<4;k++) D[k][j]=inner(G[k],C[j]);
            for (int i=0;i<128;i++) {
                Z v{};
                for (int k=0;k<4;k++) v=v+D[k][j]*G[k][i];
                test(v==Z{128,0}*C[j][i]);
            }
        }
        Z lambda{};
        for (int i=0;i<4;i++) for (int j=0;j<4;j++) {
            Z v{};
            for (int k=0;k<4;k++) {
                Z h=D[k^(t&3)][i]*D[k][j];
                v=v+(parity(k&(t>>2))?-h:h);
            }
            if (!i && j==3) lambda=v;
            test(v==((i^j)==3?(parity(i)?-lambda:lambda):zero));
        }
        test(!(lambda==zero));
    }
    int logical(int k) const {
        int e=(k&1?a:0)^(k&2?b:0);
        for (int i=0;i<128;i++)
            if (parity(i&a)+2*parity(i&b)==(k>>2)) return i|((A[i]^e)<<7);
        throw runtime_error("no lift");
    }
    // Determine the shift, the character and the square of the phase
    // by comparing every matrix entry of E B and B M. For spin compare
    // J B with conjugate(B) M, which gives the bilinear change of basis.
    void read(int w,bool spin=false) const {
        auto V=act(w,C[0]);
        int f=-1;
        Z y{};
        for (int j=0;j<128;j++) {
            Z v{};
            for (int k=0;k<128;k++)
                v=v+(spin?C[j][k]:bar(C[j][k]))*V[k];
            if (!(v==zero)) { test(f<0); f=j; y=v; }
        }
        test(f>=0);
        Z c{};
        for (auto v:units) if (v*Z{norm,0}==y) c=v;
        test(!(c==zero));
        int t=0;
        for (int j=0;j<128;j++) {
            auto Y=act(w,C[j]);
            if (weight(j)==1) {
                int k=0;
                while (k<128 && Y[k]==zero) k++;
                test(k<128);
                Z h=C[j^f][k];
                if (Y[k]==(-c)*(spin?bar(h):h)) t|=j;
            }
            for (int k=0;k<128;k++) {
                Z h=C[j^f][k];
                test(Y[k]==(parity(t&j)?-c:c)*(spin?bar(h):h));
            }
        }
        if (spin) test(parity(t&f)==1);
        else test(c*c==(parity(t&f)?-one:one));
        cout<<(spin?-1:((w&127)|(w>>7)))<<" "<<f<<" "<<t<<" "<<(c*c).a<<"\n";
    }
    void emit() const {
        cout<<"space "<<g<<" "<<a<<" "<<b<<" "<<t<<"\n";
        read(16383,true);
        for (int w=0;w<16384;w++) if (weight((w&127)|(w>>7))<=2) read(w);
        cout<<flush;
    }
};

int main() {
    // g, labels a and b, index of the vanishing quadratic form,
    // two longitudinal axes and two transverse partners
    Coordinates(104020, 4,80, 8, 2,3, 15,6).emit();
    Coordinates(104020,20,68, 8, 2,3, 15,6).emit();
    Coordinates(104020,20,68, 9, 2,3, 14,7).emit();
    Coordinates(104020,20,69, 6, 1,11,13,8).emit();
    Coordinates(104020,20,71, 1,11,10,15,12).emit();
    Coordinates(104020,20,74,15, 1,10, 5,8).emit();
}
