// Independent support search by ordered histograms. Each distinct
// prefix of length k is stored as one integer and its multiplicity.
// The second comparison in better() also changes earlier columns.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;

namespace support {
using I=long long;
using Wide=__int128;
using Word=unsigned;
constexpr int limit=20;
void require(bool ok){ if(!ok) throw runtime_error("invalid histogram computation"); }
int weight(Word x){return __builtin_popcount(x);}
Word bit(int i){return Word(1)<<i;}
Word low(int n){return bit(n)-1;}
struct Prefix {
    int d=0;
    int point[limit]{}, mult[limit]{};
    int bucket[128]{};
    void insert(int u,int m) {
        if(!m)return;
        require(d<limit && !bucket[u]);
        bucket[u]=m;
        point[d]=u;
        mult[d++]=m;
    }
};

// Reduce integral rows in the rational span of the nonconstant signs.
// For bits b_i and b_j, b_i-b_0 and 2 b_i b_j-b_0 are in that span,
// as is b_i b_j-b_0 b_1. These give a fast rank lower bound modulo 2.
bool rank2(const Prefix& F,int k) {
    int d=F.d;
    if(d>k*(k+1)/2)return false;
    Word c[7]{},basis[limit]{};
    for(int i=0;i<d;i++){
        Word h=F.point[i];
        while(h){int j=__builtin_ctz(h); c[j]|=bit(i);h&=h-1;}
    }
    int r=0;
    auto add=[&](Word u){
        while(u){
            int a=__builtin_ctz(u);
            if(!basis[a]){basis[a]=u;r++;break;}
            u^=basis[a];
        }
    };
    add(low(d));
    for(int i=0;i<k;i++)add(c[i]);
    for(int i=2;i<k;i++)for(int j=0;j<i;j++)
        add((c[i]&c[j])^(c[0]&c[1]));
    return r==d;
}

// Compute an integer row basis using primitive rows throughout. Stop
// using an equality if coefficients would exceed the working bound.
constexpr I bound=I(1)<<28;
struct Cone {
    int n=0;
    I a[limit][limit]{};
    bool fixed[limit]{};
    vector<int> free;
    bool combine(I *u,const I *v,int col) const {
        I z=u[col], h=v[col], g=gcd(z,h), d=0;
        if(!z)return true;
        z/=g;h/=g;
        for(int j=0;j<n;j++){u[j]=u[j]*h-v[j]*z;d=gcd(d,u[j]);}
        if(d){
            for(int j=0;j<n;j++){
                u[j]/=d;
                if(abs(u[j])>bound)return false;
            }
        }
        return true;
    }
    bool feasible(const Prefix& F,int k) {
        n=F.d;
        // Each input equation has sign entries. Pivots use the
        // rightmost available coordinate in increasing mask order.
        for(int m=1;m<(1<<k);m++)if(weight(m)<=2) {
            I w[limit]{};
            for(int i=0;i<n;i++)w[i]=1-2*(weight(m&F.point[i])%2);
            for(int i=n-1;i>=0;i--)if(w[i]){
                if(!fixed[i]){
                    copy(w,w+n,a[i]);
                    fixed[i]=true;
                    break;
                }
                if(!combine(w,a[i],i))return true;
            }
        }
        for(int i=0;i<n;i++){
            if(!fixed[i]){free.push_back(i);continue;}
            for(int j=0;j<i;j++)if(fixed[j] && a[i][j]){
                if(!combine(a[i],a[j],j))return true;
            }
            bool possible=false;
            for(int j:free)if(a[i][j]*a[i][i]<0)possible=true;
            if(!possible)return false;
        }
        if(free.empty())return false;
        I den=1;
        for(int i=0;i<n;i++)if(fixed[i]){
            I x=abs(a[i][i]);
            I q=x/gcd(den,x);
            if(den>bound/q)return true;
            den*=q;
        }
        // All masses and their strict bounds are linear forms in
        // the positive free coordinates. Check signs. In two dimensions
        // also intersect intervals for the ratio of the free variables.
        int d=int(free.size());
        Wide mass[limit][limit]{},sum[limit]{};
        for(int i=0;i<n;i++)for(int j=0;j<d;j++){
            mass[i][j]=fixed[i]? -a[i][free[j]]*(den/a[i][i]):(i==free[j]?den:0);
            if(mass[i][j]<-bound || mass[i][j]>bound)return true;
            sum[j]+=mass[i][j];
        }
        I l=0,L=1,r=1,R=0;
        auto positive=[&](int u,int v,int coeff){
            bool any=false;
            I pair[2]{};
            for(int j=0;j<d;j++){
                Wide x=coeff ? coeff*sum[j]-8*(mass[u][j]+(v>=0?mass[v][j]:0)) : mass[u][j];
                require(-(Wide(1)<<41)<x && x<(Wide(1)<<41));
                if(x>0)any=true;
                if(j<2)pair[j]=I(x);
            }
            if(!any)return false;
            if(d==2){
                // pair[0]+pair[1] t > 0
                I x=pair[0],y=pair[1];
                if(x<0 && Wide(-x)*L>Wide(y)*l){l=-x;L=y;}
                if(y<0 && Wide(x)*R<Wide(-y)*r){r=x;R=-y;}
                if(Wide(l)*R>=Wide(r)*L)return false;
            }
            return true;
        };
        for(int i=0;i<n;i++){
            if(!positive(i,-1,0) || !positive(i,-1,k>=6?1:F.mult[i]))return false;
            if(k==7)for(int j=0;j<i;j++)if(weight(F.point[i]^F.point[j])==1)
                if(!positive(i,j,1))return false;
        }
        return true;
    }
};

struct Enumeration {
    int n=0,select=-1;
    Prefix F[8]{};
    I visit[8]{},reduced[8]{};
    int count[7]{}, choices[7][limit]{};
    int target[7][128]{};
    Word cols[7]{};
    // Descriptions are compared in the order of the columns.
    // Each is the weight followed by counts of ones in old cells.
    // Compare every feasible change of order up to depth k.
    bool better(int k,int at,Word used,const int *code) const {
        if(at==k)return false;
        for(int i=0;i<k;i++)if(!(used&bit(i)) && count[i]==count[at]){
            for(int f=0;f<=(2*count[i]==n);f++){
                int s[128]{}, z[limit]{};
                for(int j=0;j<F[k].d;j++){
                    int x=(F[k].point[j]>>i&1)^f;
                    s[code[j]]+=F[k].mult[j]*x;
                    z[j]=2*code[j]+x;
                }
                int j=0;
                while(j<(1<<at) && s[j]==target[at][j])j++;
                if(j<(1<<at)){
                    if(s[j]<target[at][j])return true;
                }else if(better(k,at+1,used|bit(i),z))return true;
            }
        }
        return false;
    }
    // Signs in an unmixed parity have constant masses in a triple.
    struct Four {
        Word cells[4]{};
        int size[4]{};
        bool allowed(Word ones) const {
            int mn0=99,mn1=99,mx0=0,mx1=0;
            for(int j=0;j<4;j++){
                int u=weight(cells[j]&ones),v=size[j]-u;
                if(j==0 || j==3)swap(u,v);
                mn0=min(mn0,u);mn1=min(mn1,v);
                mx0=max(mx0,u);mx1=max(mx1,v);
            }
            return !(mn0<2 && mn1<2) && (mn0 || !mx0) && (mn1 || !mx1);
        }
    } C[7][7]{};
    bool valid(int k,Word v,int w) const {
        for(int j=0;j<k;j++){
            int a=weight(cols[j]&v);
            if(a<3 || w-a<3 || count[j]-a<3 || n-count[j]-w+a<3)return false;
            for(int i=0;i<j;i++)if(!C[i][j].allowed(v))return false;
        }
        return true;
    }
    bool transitions(const Prefix& p) const {
        for(int h=1;h<128;h++){
            int d=weight(h);
            if(d>2)continue;
            int s[2]{};
            for(int j=0;j<p.d;j++){
                int a=p.point[j];
                if(!(a&(h&-h)) && p.bucket[a^h])s[(a&h)!=0]++;
            }
            if(d==1){if(s[0] && s[0]<4)return false;}
            else if(s[0]==1||s[1]==1)return false;
        }
        return true;
    }
    void child(int k,Word v){
        const auto &P=F[k];
        auto &U=F[k+1];U=Prefix{};
        fill(target[k],target[k]+128,0);
        for(int i=0;i<P.d;i++){
            int z=choices[k][i],b=P.point[i];
            U.insert(b,P.mult[i]-z);
            U.insert(b|bit(k),z);
            // Reverse the bits of the current prefix to index cells in
            // lexicographic order of the chosen coordinates.
            int t=0;
            for(int j=0;j<k;j++)t=2*t+(b>>j&1);
            target[k][t]=z;
        }
        I &hits=visit[k+1];hits++;
        if(k==5 && U.d<n && n-U.d<4)return;
        if(k==6 && (U.d!=n || !transitions(U)))return;
        if(k>=3 && (rank2(U,k+1) || !Cone{}.feasible(U,k+1)))return;
        int code[limit]{};
        if(better(k+1,0,0,code))return;
        ++reduced[k+1];
        if(k==2 && select>=0 && reduced[k+1]!=1+select)return;
        if(k==6){
            for(int i=0;i<n;i++)cout<<U.point[i]<<(i+1==n?'\n':' ');
            return;
        }
        // The child blocks occupy consecutive slots. Build its seven
        // indicator sets independently of the order used in enumeration.
        cols[k]=v;
        for(int j=0;j<k;j++){
            auto &R=C[j][k];
            R.cells[0]=low(n)&~(v|cols[j]);R.cells[1]=cols[j]&~v;
            R.cells[2]=v&~cols[j];R.cells[3]=cols[j]&v;
            for(int h=0;h<4;h++)R.size[h]=weight(R.cells[h]);
        }
        generate(k+1);
    }
    void split(int k,int i,int base,int free,Word w){
        const auto &P=F[k];
        if(i==P.d){
            if(!free && valid(k,w,count[k]))child(k,w);
            return;
        }
        int l=P.mult[i];
        int cap=bit(6-k);
        int lo=max({0,free-(n-base-l),l-cap}),hi=min({l,free,cap});
        for(int j=lo;j<=hi;j++){
            choices[k][i]=j;
            split(k,i+1,base+l,free-j,w|(low(j)<<(base+l-j)));
        }
    }
    void generate(int k){
        for(int w=k?count[k-1]:6;w<=n/2;w++){
            count[k]=w;
            split(k,0,0,w,0);
        }
    }
    void run(){
        F[0].insert(0,n);generate(0);
        for(int j=1;j<=7;j++)cerr<<visit[j]<<" ";
        cerr<<"reduced ";
        for(int j=1;j<=7;j++)cerr<<reduced[j]<<" ";
        cerr<<endl;
    }
};
}
int main(int argc,char**argv) {
    if(argc<2 || argc>3)return 1;
    support::Enumeration E;
    E.n=atoi(argv[1]);
    if(E.n<16 || E.n>20)return 1;
    if(argc>2)E.select=atoi(argv[2]);
    E.run();
}
