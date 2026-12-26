// Exhaustive search of supports under necessary diagonal bounds.
// This implementation uses no optimization package or floating point.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

namespace support {
using Z = __int128;
using Word = array<int,10>;
using Map = array<unsigned char,128>;
using Form = int[128][128];
using Matrix = Z[10][10];
using I = long long;
constexpr I unit = 100000000;
void require(bool v) {if (!v) throw runtime_error("failed invariant");}
int bits(int x) {return __builtin_popcount(unsigned(x));}
Form diagonal,weighted;

// Bareiss elimination on a Gram matrix. A zero leading minor implies
// dependence of the columns, so all further leading minors are zero.
Z det(Matrix &a,int n) {
    Z prev=1;
    for (int k=0;k<n-1;k++) {
        Z pivot=a[k][k];
        require(pivot>=0);
        if (!pivot) return 0;
        for (int i=k+1;i<n;i++)
            for (int j=i;j<n;j++) {
                Z v=pivot*a[i][j]-a[k][i]*a[k][j];
                if (k) {
                    require(v%prev==0);
                    v/=prev;
                }
                a[i][j]=v;
            }
        prev=pivot;
    }
    require(a[n-1][n-1]>=0);
    return a[n-1][n-1];
}

// Reciprocal of the minimum on the affine hyperplane of total mass one,
// in units of the reciprocal diagonal. Use a cardinality bound if better.
I cap(const Form &A,const int *x,int n) {
    if (n<=1) return n*unit;
    Matrix a;
    for(int i=0;i<n;i++) for(int j=i;j<n;j++)a[i][j]=A[x[i]][x[j]];
    Z den=det(a,n);
    if (!den) return n*unit;
    const int d=A[0][0];
    const int r=x[n-1];
    for(int i=0;i<n-1;i++)
        for(int j=i;j<n-1;j++)
            a[i][j]=A[x[i]][x[j]]-A[x[i]][r]-A[x[j]][r]+d;
    Z num=d*det(a,n-1);
    require(num>=den);
    return I(min<Z>(unit*n,(num*unit+den-1)/den));
}
// Start with a normalized four-point clique. The new strings are
// ordered first by parity, then by their binary value. The first
// "even" strings include the clique.
struct Search {
    Word x{};
    int n,even;
    vector<int> domain;
    vector<Map> group;
    I nodes=0,pruneC=0,pruneB=0,leaves=0;
    static int ord(int v) {return v+128*(bits(v)%2);}
    Search(int size,int e,int kind):n(size),even(e) {
        x={0,15,51,kind?85:60};
        for(int m=0;m<128;m++)if(!binary_search(x.begin(),x.begin()+4,m))domain.push_back(m);
        sort(domain.begin(),domain.end(),[](int a,int b){return ord(a)<ord(b);});
        array<int,7>p{0,1,2,3,4,5,6};
        do {
            Map P{};
            for(int k=1;k<128;k++)P[k]=P[k&(k-1)]|(1<<p[__builtin_ctz(unsigned(k))]);
            for(int j=0;j<4;j++) {
                bool ok=true;
                for(int u=1;u<4;u++)ok&=binary_search(x.begin(),x.begin()+4,x[j]^P[x[u]]);
                if (!ok)continue;
                Map q{};
                for(int i=0;i<128;i++)q[i]=x[j]^P[i];
                group.push_back(q);
            }
        }while(next_permutation(p.begin(),p.end()));
        require(group.size()==(kind?24:192));
    }
    // Compare the current prefix only with images under genuine
    // translations and permutations preserving the anchor.
    bool least(int k) const {
        int a[6],b[6];
        const int length=k-4;
        require(1<=length&&length<=6);
        for(int i=4;i<k;i++)a[i-4]=ord(x[i]);
        for(const auto &p:group) {
            int m=256;
            for(int i=4;i<k;i++){b[i-4]=ord(p[x[i]]);m=min(m,b[i-4]);}
            if(m<a[0])return false;
            if(m>a[0])continue;
            sort(b,b+length);
            if(lexicographical_compare(b,b+length,a,a+length))return false;
        }
        return true;
    }
    void visit(int k,int start,I left=0) {
        nodes++;
        int r=n-k;
        // Upper bounds for reciprocal minima. Adding r unknown
        // points costs at most r in units of the diagonal.
        if(k<=even)left=cap(diagonal,x.data(),k)+(even-k)*unit;
        I right=k<=even?(n-even)*unit:cap(diagonal,x.data()+even,k-even)+r*unit;
        if(41*Z(unit)*(left+right)-4*Z(left)*right<=288*Z(unit)*unit){pruneC++;return;}
        if(k>=7 && 17*(cap(weighted,x.data(),k)+r*unit)<=120*unit){pruneB++;return;}
        if(!r) {
            Word v=x;
            sort(v.begin(),v.begin()+n);
            cout<<n;
            for(int i=0;i<n;i++)cout<<' '<<v[i];
            cout<<'\n';leaves++;return;
        }
        if(k==even)start=60;
        int stop=k<even?60-(even-k):124-r;
        for(int j=start;j<=stop;j++){
            x[k]=domain[j];require(bits(x[k])%2==int(k>=even));
            if(least(k+1))visit(k+1,j+1,left);
        }
    }
};
void setup() {
    for(int i=0;i<128;i++)for(int j=0;j<128;j++) {
        int h=8-2*bits(i^j);
        diagonal[i][j]=h*h/4;
        weighted[i][j]=(3*h*h+h)/2;
        require(weighted[i][j]>=0&&weighted[i][j]<=100);
    }
}
int run(int argc,char**argv) {
    require(argc==4);
    int n=stoi(argv[1]),e=stoi(argv[2]),t=stoi(argv[3]);
    require(8<=n&&n<=10&&2*e>=n&&e<=n&&(t==0||t==1));
    setup();
    Search s(n,e,t);
    s.visit(4,0);
    cerr<<n<<' '<<e<<' '<<t<<" nodes "<<s.nodes<<" parity "<<s.pruneC<<" weighted "<<s.pruneB<<" retained "<<s.leaves<<'\n';
    return 0;
}
}
int main(int argc,char**argv){return support::run(argc,argv);}
