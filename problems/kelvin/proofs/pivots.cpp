// Exact lower inertia test. The first k slots must be retained as a Schur complement.
// Compile with assertions enabled. Input is symmetric, upper triangle, scaled integers.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using i64 = std::int64_t;
using big = __int128;
using namespace std;
constexpr i64 cap=i64(1)<<60;
static i64 mag(i64 a){assert(-cap<a && a<cap);return a<0?-a:a;}
// The quotient is only a proposal. Integer arithmetic checks the error is below one.
static inline i64 rounded(i64 a,i64 b,i64 p){
    big prod=big(a)*b;
    double proposal=double(a)*double(b)/double(p);
    assert(isfinite(proposal) && abs(proposal)<double(cap));
    i64 q=i64(proposal);
    big rem=prod-big(q)*p;
    if(rem<=-mag(p)||rem>=mag(p)){q=i64(prod/p);rem=prod-big(q)*p;}
    assert(-mag(p)<rem && rem<mag(p));
    return q;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int n,k,m;
    while(cin>>n>>k>>m){
        assert(n>=1 && n<5000 && k>=0 && k<n && m>=0);
        vector<vector<i64>> a(n,vector<i64>(n,0));
        vector<int> active;vector<int> size(n,0);
        for(int t=0;t<m;t++){
            int i,j; i64 v;
            cin>>i>>j>>v;
            assert(cin && i>=0 && i<=j && j<n && a[i][j]==0 && mag(v)>0);
            a[i][j]=a[j][i]=v;
            if(i!=j){size[i]++;size[j]++;}
        }
        for(int i=k;i<n;++i)active.push_back(i);
        int neg=0; i64 low=cap,updates=0;
        while(!active.empty()){
            // Prefer sparsity. Skip tiny diagonals when a well-sized pivot remains.
            int t=-1,best=3*n;
            for(int j=0;j<int(active.size());j++){
                int i=active[j];
                if(a[i][i]==0)continue;
                int score=size[i]+(mag(a[i][i])<1000000?n:0);
                if(score<best){best=score;t=j;}
            }
            assert(t>=0);
            int i=active[t];active[t]=active.back();active.pop_back();
            i64 p=a[i][i];neg+=p<0;low=min(low,mag(p));
            vector<int> nb;
            for(int j=0;j<n;j++)if(j!=i && a[i][j])nb.push_back(j);
            const int d=int(nb.size());assert(d==size[i]);updates+=i64(d)*(d+1)/2;
            for(int u=0;u<d;u++){
                int j=nb[u];
                for(int v=0;v<=u;v++){
                    int r=nb[v];i64 old=a[j][r];
                    i64 val=old-rounded(a[i][j],a[i][r],p)-(j==r?d:0);
                    assert(mag(val)<cap);
                    if(j!=r && (!old)!=(!val)){
                        int inc=val?1:-1;size[j]+=inc;size[r]+=inc;
                    }
                    a[j][r]=a[r][j]=val;
                }
            }
            for(int j:nb){a[j][i]=a[i][j]=0;size[j]--;}
        }
        cout<<neg<<' '<<low<<' '<<updates<<' '<<k<<'\n';
        for(int i=0;i<k;i++){
            for(int j=0;j<k;j++)cout<<a[i][j]<<' ';
            cout<<'\n';
        }
        cout.flush();
    }
    assert(cin.eof());
}
