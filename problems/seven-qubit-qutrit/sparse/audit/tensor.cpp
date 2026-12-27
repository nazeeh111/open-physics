// Independent lift of the determinant equations by contracting three
// local letters, followed by subtraction of the fitted vertex values.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;

namespace tensor {
using Big = __int128;
using Num = long long;
using Exp = array<int,11>;
using Label = pair<int,Exp>;
using Row = vector<pair<int,Num>>;
void require(bool p) { if(!p) throw runtime_error("tensor audit"); }
Big magnitude(Big x) {return x<0 ? -x : x;}
Big common(Big x,Big y) {
    while(y) {Big t=x%y; x=y; y=t;}
    return x;
}
constexpr Big bound=Big(1)<<59;
using Seven = array<int,7>;
using Sites = array<int,21>;
using Three = array<int,3>;
int edge[7][7];
map<Three,Sites> tensors;

// p(x,y,z)=x epsilon(y,z), q(x,y,z)=2p(z,y,x)-p(x,y,z).
// Compute at output zero. Simultaneous complementation on a site
// negates both local tensors. Thus the sign for another output is common.
void product_row(int l,int a,int b,int k,Three word,int coeff) {
    if(k==7) {
        if(word[0]==word[1]||word[0]==word[2]||word[1]==word[2])return;
        for(int s=0;s<3;s++)for(int t=s+1;t<3;t++)
            if(word[s]>word[t]){swap(word[s],word[t]);coeff=-coeff;}
        tensors[word][l]+=coeff;
        return;
    }
    for(int x=0;x<2;x++)for(int y=0;y<2;y++)for(int z=0;z<2;z++) {
        int u=(1-x)*(z-y);
        if(k==a||k==b)u=2*(1-z)*(x-y)-u;
        if(u)product_row(l,a,b,k+1,{word[0]+(x<<k),word[1]+(y<<k),word[2]+(z<<k)},u*coeff);
    }
}
void init() {
    int r=0;
    for(int j=1;j<7;j++)for(int i=0;i<j;i++) {
        edge[i][j]=edge[j][i]=r;
        product_row(r++,i,j,0,{},1);
    }
}

struct Term {int j; Num a; Exp power;};
using Poly=vector<Term>;
struct Input {
    int d,m,k,h;
    vector<pair<int,Exp>> eq;
    array<Poly,128> x,z;
    vector<Poly> rows;
    map<Label,int> columns;
    vector<Label> tags;
    vector<Row> basis;

    int label(int i,int j,const Exp& e) {
        require(0<=i&&i<j&&j<d);
        Label l={j*(j-1)/2+i,e};
        auto it=columns.find(l);
        if(it!=columns.end())return it->second;
        int u=int(columns.size());
        columns.emplace(l,u); tags.push_back(l);
        return u;
    }
    Term term(int size) {
        Term t{};
        cin>>t.j>>t.a;
        for(int a=0;a<k;a++)cin>>t.power[a];
        require(cin && t.j>=0 && t.j<size && magnitude(t.a)<(Big(1)<<28) && t.a);
        for(int a:t.power)require(abs(a)<=100);
        return t;
    }
    void row(Poly& a) {
        int n=0;cin>>n;
        require(cin && n>=0 && n<=512);
        for(int j=0;j<n;j++) a.push_back(term(d));
    }
    void read() {
        cin>>d>>m>>k>>h;
        require(cin && d>1 && d<=16 && m>=0 && m<=300 && k>=0 && k<=10 && h>=0 && h<=k);
        for(int i=0;i<h;i++) {
            int s=0; Exp r{}; cin>>s;
            for(int j=0;j<=k;j++)cin>>r[j];
            require(cin && s>=0 && s<k && r[s]>0 && (r[k]==0 || r[k]==1));
            for(int a:r)require(abs(a)<=100);
            eq.push_back({s,r});
        }
        for(int i=0;i<16;i++) {
            Term t=term(128);
            require(magnitude(t.a)==1 && x[t.j].empty());
            x[t.j].push_back(t);
        }
        rows.resize(m);
        for(auto& r:rows)row(r);
        for(auto& r:z)row(r);
    }
    int reduce(Exp& v) const {
        int s=1;
        for(const auto& [j,w]:eq) {
            int q=v[j]>=0 ? v[j]/w[j] : -((-v[j]+w[j]-1)/w[j]);
            for(int i=j;i<k;i++) {
                Num a=Num(v[i])-Num(q)*w[i];
                require(abs(a)<1000000);v[i]=int(a);
            }
            if(w[k]&&q%2)s=-s;
        }
        return s;
    }
    void put(const map<int,Big>& w) {
        Big g=0;
        for(const auto& [j,a]:w)g=common(g,magnitude(a));
        if(!g)return;
        Row y;
        for(const auto& [j,a]:w)if(a) {
            require(magnitude(a/g)<bound);
            y.emplace_back(j,Num(a/g));
        }
        basis.push_back(y);
    }
    // The determinant expansion supplies the three cyclic choices of x.
    void generate() {
        for(int t=0;t<128;t++) {
            map<int,array<Big,21>> v;
            for(auto& [u,f]:tensors) for(int j=0;j<3;j++) {
                int a=t^u[j],b=t^u[(j+1)%3],c=t^u[(j+2)%3];
                if(x[a].empty()||z[b].empty()||z[c].empty())continue;
                const Term& r=x[a][0];
                for(auto& y:z[b]) for(auto& w:z[c]) {
                    if(y.j==w.j)continue;
                    Exp e{};
                    for(int l=0;l<k;l++) e[l]=r.power[l]+y.power[l]+w.power[l];
                    int s=reduce(e);
                    int l=label(min(y.j,w.j),max(y.j,w.j),e);
                    Big g=Big(r.a)*y.a*w.a*s*(y.j<w.j?1:-1);
                    auto& a0=v[l];
                    for(int l0=0;l0<21;l0++) a0[l0]+=g*f[l0];
                }
            }
            // Write W_ij=w_i+w_j. Fit w_0 on the first triangle,
            // reconstruct the seven doubled w_i, then test every edge.
            array<map<int,Big>,22> tests;
            for(auto& [q,a]:v) {
                Big w[7]{};
                w[0]=a[edge[0][1]]+a[edge[0][2]]-a[edge[1][2]];
                for(int i=1;i<7;i++) w[i]=2*a[edge[0][i]]-w[0];
                Big b=0;
                for(int i=0;i<7;i++) {
                    b+=w[i];
                    for(int j=0;j<i;j++) {
                        int h=edge[i][j];
                        Big r=2*a[h]-w[i]-w[j];
                        if(r)tests[h][q]=r;
                    }
                }
                if(b)tests[21][q]=b;
            }
            for(auto& r:tests) put(r);
        }
        for(int j=0;j<d;j++)for(auto& y:rows) {
            map<int,Big> w;
            for(auto& u:y)if(u.j!=j) {
                Exp e=u.power;int s=reduce(e);
                w[label(min(u.j,j),max(u.j,j),e)]+=u.a*(u.j<j?1:-1)*s;
            }
            put(w);
        }
        map<int,Big> w;
        for(int t=0;t<64;t++)for(auto& a:z[t])for(auto& b:z[127-t]) {
            if(a.j==b.j)continue;
            Exp e{};
            for(int l=0;l<k;l++)e[l]=a.power[l]+b.power[l];
            int s=reduce(e)*(__builtin_parity(t)?-1:1)*(a.j<b.j?1:-1);
            w[label(min(a.j,b.j),max(a.j,b.j),e)]+=Big(a.a)*b.a*s;
        }
        put(w);
    }
    // Eliminate, one exact sparse row at a time. Reverse the pivot
    // preference on a later pass. Large rows may be left unused.
    set<int> killed;
    int unused=0;
    void pass(int mode);
    bool plucker() const {
        if(d!=4||killed.size()!=4)return false;
        int used=0;
        for(int i=0;i<4;i++)for(int j=0;j<i;j++) {
            int p=i*(i-1)/2+j;
            if(killed.count(p))continue;
            int bits=(1<<i)|(1<<j);
            if(used&bits)return false;
            used|=bits;
            bool forced=false;
            for(auto& w:basis) {
                int n=0;
                for(auto [id,a]:w)n+=(tags[id].first==p);
                if(n==1) {forced=true;break;}
            }
            if(!forced)return false;
        }
        return used==15;
    }
};
// Combine two rows using a dense scratch vector and the exact
// greatest common divisor. Entries are kept strictly below 2^59.
struct Work {
    vector<Big> a;
    vector<int> indices;
    explicit Work(int n):a(n){}
    bool substitute(Row& w, int j, const Row& u) {
        Num c=w[j].second,b=u[0].second;
        if(c==0 || b==0 || w[j].first!=u[0].first)throw runtime_error("pivot");
        indices.clear();
        for(auto [k,x]:w) {indices.push_back(k);a[k]=Big(x)*b;}
        for(auto [k,y]:u) {
            if(!a[k])indices.push_back(k);
            a[k]-=Big(y)*c;
        }
        Big g=0;
        for(int k:indices) {
            g=common(g,magnitude(a[k]));
            if(g==1)break;
        }
        Row q;
        bool small=true;
        for(int k:indices)if(a[k]) {
            Big x=a[k]/g;
            a[k]=0;
            if(magnitude(x)>=bound)small=false;
            else q.emplace_back(k,Num(x));
        }
        if(small) {
            sort(q.begin(),q.end());
            w.swap(q);
        }
        return small;
    }
};

void Input::pass(int mode) {
    int n=int(tags.size());
    vector<int> position(n),order(n),times(n);
    for(const auto& w:basis)for(auto [i,c]:w)times[i]++;
    iota(order.begin(),order.end(),0);
    sort(order.begin(),order.end(),[&](int i,int j){
        if(mode==0)return tags[j]<tags[i];
        if(mode==1)return make_pair(times[i],tags[i])<make_pair(times[j],tags[j]);
        return tags[i]<tags[j];
    });
    for(int i=0;i<n;i++) position[order[i]]=i;
    vector<Row> piv(n);
    Work update(n);
    vector<Row> equations;
    for(const Row& w:basis) {
        Row r;
        for(auto [i,c]:w)if(!killed.count(tags[i].first))
            r.emplace_back(position[i],c);
        sort(r.begin(),r.end());
        if(r.size())equations.push_back(std::move(r));
    }
    sort(equations.begin(),equations.end(),[](const Row& a,const Row& b){
        return a.size()!=b.size()?a.size()<b.size():a<b;
    });
    for(Row& w:equations) {
        while(!w.empty()) {
            auto& r=piv[w[0].first];
            if(r.empty()) {r.swap(w);break;}
            if(r.size()>w.size()) r.swap(w);
            if(!update.substitute(w,0,r)){unused++;break;}
        }
    }
    for(int i=n-1;i>=0;i--) {
        Row& w=piv[i];
        if(w.empty())continue;
        while(w.size()>1) {
            auto& other=piv[w[1].first];
            if(other.empty())break;
            if(!update.substitute(w,1,other)){unused++;break;}
        }
        if(w.size()==1)killed.insert(tags[order[i]].first);
    }
}
} // namespace tensor

int main() {
    using namespace tensor;
    init();
    Input a{};
    a.read();
    cin>>ws;
    require(cin.eof());
    a.generate();
    int pairs=a.d*(a.d-1)/2;
    for(int r=0;r<5 && int(a.killed.size())<pairs;r++)
        a.pass(r%3);
    cout<<a.basis.size()<<" "<<a.tags.size()<<" "<<a.unused<<" "
        <<a.killed.size()<<" "<<pairs<<" "<<a.plucker()<<endl;
    return int(a.killed.size())==pairs||a.plucker()?0:1;
}
