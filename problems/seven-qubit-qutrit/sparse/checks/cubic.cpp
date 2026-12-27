// A holomorphic linear system on the minors of the complementary plane.
// All eliminations are integral. A discarded equation merely weakens
// the system. Every asserted zero needs a surviving one-term row.
// The input scale and row lengths are checked before expansion.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <tuple>
#include <unordered_set>
#include <unordered_map>
#include <vector>
#include <map>
using namespace std;
namespace lift {
using I=long long;using B=__int128;
constexpr int CAP=11,ALL=127;
using Power=array<int,CAP>;
using Key=pair<int,Power>;
using Pair=pair<int,I>;
using Row=vector<Pair>;
int sign(int n){return __builtin_parity(n)?-1:1;}
void ck(bool ok){if(!ok)throw runtime_error("failed check");}
B mag(B a){return a<0?-a:a;}
B gcd128(B a,B b){while(b){B k=a%b;a=b;b=k;}return a;}
struct Hash {
 size_t operator()(const Key& p)const{
    uint64_t r=uint64_t(p.first)+19;
    for(auto u:p.second)r=(r*1000003)^(6883+u);
    return (r*0x9e3779b97f4a7c15ull)^(r>>21);
 }
};
struct Term{int j=0;I d=0;Power e{};};
struct Char{int i=0;Power q{};int rhs=0;};
constexpr I CUT=I(1)<<59;
// Exact Gaussian operations. Over-budget rows can be dropped at any stage.
bool merge_rows(Row&x,const Row&y,int j,I a,I b){
 I g=gcd(a,b);a/=g;b/=g;
 vector<pair<int,B>> z;z.reserve(x.size()+y.size());
 auto i=x.cbegin();auto k=y.cbegin();B hi=0;
 while(i!=x.end()||k!=y.end()){
    int r;B c;
    if(k==y.end()||(i!=x.end()&&i->first<k->first)){
        r=i->first;c=B(i->second)*a;++i;
    }else if(i==x.end()||k->first<i->first){
        r=k->first;c=-B(k->second)*b;++k;
    }else{
        r=k->first;c=B(i->second)*a-B(k->second)*b;++i;++k;
    }
    if(c){ck(r!=j);z.emplace_back(r,c);hi=max(hi,mag(c));}
 }
 B scale=0;
 for(auto&kv:z){scale=gcd128(scale,mag(kv.second));if(scale==1)break;}
 if(hi!=0&&hi/scale>=CUT)return false;
 x.clear();x.reserve(z.size());
 for(auto&kv:z)x.emplace_back(kv.first,I(kv.second/scale));
 return true;
}
struct Base{
 // n free rows, m linear equations, p monomial variables
 int n=0,m=0,p=0;
 vector<Char> H;
 vector<vector<Term>> M;
 vector<Term> X;
 array<vector<Term>,128>Z;
 unordered_map<Key,int,Hash> index;
 vector<Key> keys;
 vector<Row> R;
 int col(int j,const Power&e){
    Key x{j,e};
    auto it=index.emplace(x,int(keys.size()));
    if(it.second)keys.push_back(x);
    return it.first->second;
 }
 int wedge(int a,int b){ck(a<b&&b<n);return b*(b-1)/2+a;}
 int npair(){return n*(n-1)/2;}
 void input(istream&f){
    int h=0;f>>n>>m>>p>>h;ck(f&&n>1&&p<CAP&&m>=0&&h>=0&&h<=p&&n<=16 && m<=300);
    for(int i=0;i<h;i++){
        Char a{};f>>a.i;for(int j=0;j<p;j++)f>>a.q[j];f>>a.rhs;
        for(auto u:a.q)ck(mag(u)<=100);
        ck(f&&a.q.at(a.i)>0&&(a.rhs==0||a.rhs==1));H.push_back(a);
    }
    auto read=[&](vector<Term>&r,int l,int lim){
        ck(0<=l && l<=512);
        for(int k=0;k<l;k++){
            Term t;f>>t.j>>t.d;for(int j=0;j<p;j++)f>>t.e[j];
            for(auto u:t.e)ck(mag(u)<=100);
            ck(f&&t.d&&mag(t.d)<(B(1)<<28)&&t.j>=0&&t.j<lim);r.push_back(t);
        }
    };
    read(X,16,128);for(auto&t:X)ck(mag(t.d)==1);
    M.resize(m);
    for(auto&r:M){int l=0;f>>l;read(r,l,n);}
    for(auto&r:Z){int l=0;f>>l;read(r,l,n);}
    string w;ck(!(f>>w));
 }
 // Return the reduced signed representative of a nonzero character.
 int canon(Power&e)const{
    int s=1;
    for(const auto&h:H){
        int i=h.i,u=h.q[i],k=e[i]/u;
        if(e[i]%u<0)--k;
        if(k==0)continue;
        for(int j=i;j<p;j++){
            I y=I(e[j])-I(k)*h.q[j];
            ck(mag(y)<1000000);
            e[j]=int(y);
        }
        if(h.rhs&&k%2)s=-s;
        ck(e[i]>=0&&e[i]<u);
    }return s;
 }
 bool add(unordered_map<int,B>&a){
    B g=0;for(auto const&[j,d]:a)g=gcd128(g,mag(d));
    if(!g)return false;
    Row z;
    for(auto const&[j,d]:a)if(d){
        ck(mag(d/g)<(B(1)<<60));
        z.emplace_back(j,I(d/g));
    }
    R.push_back(std::move(z));return true;
 }
 void auxiliary(){
    for(auto&r:M)for(int j=0;j<n;j++){
        unordered_map<int,B>a;
        for(auto&t:r)if(j!=t.j){
            Power e=t.e;
            I d=t.d*canon(e);
            a[col(wedge(min(j,t.j),max(j,t.j)),e)]+=(t.j<j?d:-d);
        }
        add(a);
    }
    unordered_map<int,B>a;
    for(int t=0;t<128;t++)for(auto&u:Z[t])for(auto&v:Z[t^ALL])if(u.j<v.j){
        Power e{};
        for(int i=0;i<p;i++)e[i]=u.e[i]+v.e[i];
        a[col(wedge(u.j,v.j),e)]+=B(u.d)*v.d*sign(t)*canon(e);
    }
    add(a);
 }
 // The minority set of the first slot must lie inside the marked pair.
 // Factor (-1)^wt(t) common to the output row can be discarded.
 static int term(int a,int b,int c,int h){
    return (a&~h)?0:((1<<__builtin_popcount(a))*sign(b)*sign(c&h));
 }
 void cubic(){
    vector<pair<int,int>>edge;
    for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)edge.emplace_back(i,j);
    vector<pair<int,int>> cf[128][128];
    for(int a=0;a<128;a++)for(int b=0;b<128;b++)if(!(a&b)){
        int c=127^a^b,s[7]{},u[21]{};
        for(int l=0;l<21;l++){
            auto[i,j]=edge[l];int h=(1<<i)|(1<<j);
            int d=term(a,b,c,h)+term(b,c,a,h)+term(c,a,b,h);
            u[l]=d;s[i]+=d;s[j]+=d;
        }
        for(int l=0;l<21;l++){
            auto[i,j]=edge[l];int d=5*u[l]-s[i]-s[j];
            if(d)cf[a][b].emplace_back(l,d);
        }
    }
    for(int t=0;t<128;t++){
        array<unordered_map<int,B>,21>rows;
        for(auto&x:X){
            int a=x.j^t;
            for(int b=127^a;;b=(b-1)&(127^a)){
                int u=b^t,v=127^x.j^b;
                if(u<v&&!cf[a][b].empty())for(auto&y:Z[u])for(auto&z:Z[v]){
                    if(y.j==z.j)continue;
                    Power e{};
                    for(int k=0;k<p;k++)e[k]=x.e[k]+y.e[k]+z.e[k];
                    B d=B(x.d)*y.d*z.d*canon(e)*(y.j<z.j?1:-1);
                    int j=col(wedge(min(y.j,z.j),max(y.j,z.j)),e);
                    for(auto[l,r]:cf[a][b])rows[l][j]+=r*d;
                }
                if(!b)break;
            }
        }
        for(auto&r:rows)add(r);
    }
 }
 void load(istream&f){
    input(f);cubic();
    int count=int(R.size());long long nnz=0;
    for(auto&r:R)nnz+=r.size();
    auxiliary();
    unordered_set<int> seen;
    for(auto&r:R)for(auto[i,d]:r)seen.insert(i);
    cout<<"pairs "<<npair()<<" phi "<<p<<" extra "<<R.size()-count<<" cubic "<<count<<' '<<nnz<<" unknown "<<seen.size()<<endl;
 }

 set<int> eliminate(const vector<Row>&A, const set<int>&old,int perm=0){
    int ncol=int(keys.size());
    vector<int> ix(ncol),cnt(ncol);iota(ix.begin(),ix.end(),0);
    for(auto&r:A)for(auto[j,d]:r)cnt[j]++;
    if(perm==0)sort(ix.begin(),ix.end(),[&](int i,int j){return keys[i]<keys[j];});
    if(perm==1)sort(ix.begin(),ix.end(),[&](int i,int j){return tie(cnt[i],keys[i])<tie(cnt[j],keys[j]);});
    vector<int> inv(ncol);
    for(int i=0;i<ncol;i++)inv[ix[i]]=i;
    vector<Row> pivot(ncol);
    vector<int> order(A.size());iota(order.begin(),order.end(),0);
    stable_sort(order.begin(),order.end(),[&](int i,int j){return A[i].size()<A[j].size();});
    int alive=0,over=0;set<int>done=old;
    for(int i:order){
        Row x;for(auto[j,d]:A[i])if(!old.count(keys[j].first))x.emplace_back(inv[j],d);
        sort(x.begin(),x.end());
        while(!x.empty()){
            int j=x[0].first;Row&y=pivot[j];
            if(y.empty()){y.swap(x);++alive;break;}
            if(y.size()>x.size())y.swap(x);
            if(!merge_rows(x,y,j,y[0].second,x[0].second)){over++;break;}
        }
    }
    for(int j=ncol-1;j>=0;j--){
        auto&x=pivot[j];if(x.empty())continue;
        int l=1;
        while(l<int(x.size())){
            auto[k,d]=x[l];Row&y=pivot[k];
            if(y.empty()){++l;continue;}
            if(!merge_rows(x,y,k,y[0].second,d)){over++;break;}
        }
        if(x.size()==1)done.insert(keys[ix[j]].first);
    }
    cout<<"pivots "<<alive<<" skipped "<<over<<" killed "<<done.size()<<" remain "<<npair()-done.size()<<endl;
    return done;
 }

 int finish(){
    set<int> removed;
    for(int i=0;i<3;i++){
        auto next=eliminate(R,removed,i%2);
        if(int(next.size())==npair())return 0;
        if(i&&next==removed)break;
        removed.swap(next);
    }
    // Four rows. Only two disjoint minors can survive. Their product
    // must vanish by the Plucker relation. Neither can survive alone.
    ck(n==4 && removed.size()==4);
    int used=0;
    for(int j=0;j<4;j++)for(int i=0;i<j;i++){
        int d=wedge(i,j);
        if(removed.count(d))continue;
        int mask=(1<<i)|(1<<j);
        ck(!(used&mask));
        used|=mask;
        bool found=false;
        for(auto& row:R){
            int terms=0;
            for(auto [u,f]:row)if(keys[u].first==d && f)terms++;
            if(terms==1){found=true;break;}
        }
        ck(found);
    }
    ck(used==15);
    return 1;
 }
};
}
int main(){
    lift::Base a;
    a.load(cin);
    int plucker=a.finish();
    cout<<"verified "<<a.n<<" "<<a.npair()<<" "<<plucker<<endl;
}
