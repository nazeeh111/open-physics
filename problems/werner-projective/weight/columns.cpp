// Exact sign tests and symmetrized sums of squares for eight columns.
// The Python driver converts the two JSON inputs to decimal integers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled.
#endif

using namespace std;
using Wide = __int128_t;
using Row = array<int,8>;
using Mono = array<int,4>;
constexpr int64_t D = 100000000000000LL;
constexpr int64_t R = 100000000000LL;
constexpr Wide increase = Wide(R)*R/D;
static_assert(increase*D == Wide(R)*R);
Wide mag(Wide x) { return x<0 ? -x : x; }

int64_t take(int64_t lo, int64_t hi) {
    int64_t x;
    assert(cin >> x);
    assert(lo<=x && x<=hi);
    return x;
}

// Test the rank of the incident sign hyperplanes. Every seven-row
// minor has magnitude below 1009, so reduction modulo 1009 is exact.
bool ray(const Row& a) {
    constexpr int p=1009;
    array<int,128> dots{};
    dots[0]=accumulate(a.begin(),a.end(),0);
    if(dots[0]%2 || 2*a[0]>dots[0]) return false;
    int common=0;
    for(int x:a) common=gcd(common,x);
    if(common!=1) return false;
    int count=0;
    for(int j=0;j<7;++j)
        for(int k=0;k<(1<<j);++k) {
            dots[k+(1<<j)]=dots[k]-2*a[j+1];
            count+=dots[k+(1<<j)]==0;
        }
    if(count<7) return false;
    array<Row,8> basis{};
    int rank=0;
    for(int k=0;k<128;++k) if(!dots[k]) {
        Row b{};
        b[0]=1;
        for(int j=1;j<8;++j) b[j]=(k&(1<<(j-1))) ? p-1 : 1;
        for(int j=0;j<8;++j) if(b[j]) {
            if(!basis[j][j]) {
                basis[j]=b;
                if(++rank==7) return true;
                break;
            }
            int v=b[j],w=basis[j][j];
            for(int i=j;i<8;++i) {
                int x=(b[i]*w-v*basis[j][i])%p;
                b[i]=x<0 ? x+p : x;
            }
        }
    }
    return false;
}
void enumerate(Row& a, int pos, int limit, set<string>& found) {
    if(pos==8) {
        if(!ray(a)) return;
        string key;
        for(int x:a) if(x) {
            assert(x<=9);
            key+=char('0'+x);
        }
        assert(found.insert(key).second);
        return;
    }
    for(int x=0;x<=limit;++x) {
        a[pos]=x;
        enumerate(a,pos+1,x,found);
    }
}

struct LawTerm {
    int64_t value;
    vector<int> edges;
};
struct Tables {
    int n,m,degree;
    int edge[9][9]{};
    vector<pair<int,int>> ends{{0,0}};
    vector<Mono> terms;
    vector<int> index;
    vector<int> parity;
    vector<vector<int>> moves;

    int code(const Mono& a) const {
        int h=0;
        for(int j=0;j<degree;++j) h=h*m+a[j];
        return h;
    }
    void add(Mono& a, int j, int first) {
        if(j<degree) {
            for(int x=first;x<m;++x) {
                a[j]=x;
                add(a,j+1,x);
            }
            return;
        }
        int odd=0;
        for(int e:a) if(e) odd^=(1<<ends[e].first)^(1<<ends[e].second);
        parity.push_back(odd);
        Mono t=a;
        do {
            index[code(t)]=int(terms.size());
        } while(next_permutation(t.begin(),t.begin()+degree));
        terms.push_back(a);
    }
    Tables(int dim,int d):n(dim),degree(d) {
        for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
            edge[i][j]=edge[j][i]=int(ends.size());
            ends.emplace_back(i,j);
        }
        m=int(ends.size());
        int size=1;
        for(int i=0;i<degree;++i) size*=m;
        index.assign(size,-1);
        Mono a{};
        add(a,0,0);
        assert(find(index.begin(),index.end(),-1)==index.end());
        for(int k=0;k<7;++k) {
            auto perm=[k](int t){return t==k ? k+1 : t==k+1 ? k : t;};
            vector<int> v;
            for(Mono t:terms) {
                for(int& x:t) if(x)
                    x=edge[perm(ends[x].first)][perm(ends[x].second)];
                v.push_back(index[code(t)]);
            }
            moves.push_back(std::move(v));
        }
    }
};

struct Orbits {
    const Tables& T;
    vector<int> group;
    int root(int i) {
        while(group[i]!=i) {
            group[i]=group[group[i]];
            i=group[i];
        }
        return i;
    }
    Orbits(const Tables& t,const Row& a,bool law):T(t),group(t.terms.size()) {
        iota(group.begin(),group.end(),0);
        int zeros=0;
        for(int i=0;i<8;++i) {
            if(!law && a[i]==0) zeros|=1<<i;
            if(i==7 || (!law && a[i]!=a[i+1])) continue;
            for(int j=0;j<int(group.size());++j) {
                int u=root(j),v=root(T.moves[i][j]);
                group[max(u,v)]=min(u,v);
            }
        }
        for(int j=0;j<int(group.size());++j) group[j]=root(j);
        for(int j=0;j<int(group.size());++j)
            if(T.parity[j]&zeros) group[j]=-1;
        assert(group[0]==0);
    }
    int at(const Mono& a) const { return group[T.index[T.code(a)]]; }
};

struct Term {
    Mono edges;
    int odd;
    int64_t value;
};
vector<Term> expand(const Tables& t,const vector<LawTerm>& law) {
    vector<Term> terms;
    vector<int> used(t.terms.size());
    for(const auto& v:law) {
        Mono key{};
        copy(v.edges.begin(),v.edges.end(),key.begin());
        int j=t.index[t.code(key)];
        assert(!used[j]);
        vector<int> todo{j};
        used[j]=1;
        while(!todo.empty()) {
            int k=todo.back();
            todo.pop_back();
            assert(t.parity[k] && !(t.parity[k]&256));
            terms.push_back({t.terms[k],t.parity[k],v.value});
            for(auto& moves:t.moves) if(!used[moves[k]]) {
                used[moves[k]]=1;
                todo.push_back(moves[k]);
            }
        }
    }
    return terms;
}

// Each label consists of a tensor word and a scalar monomial.
struct Label {
    int first=0,second=0,x=0,y=0;
};
vector<Label> labels(const Tables& t,int k,int d) {
    vector<Label> b;
    if(k==0) {
        assert(d==2);
        for(int x=0;x<t.m;++x)
            for(int y=x;y<t.m;++y) b.push_back({0,0,x,y});
    } else {
        assert((k==1 || k==2) && d==1);
        for(int a=0;a<t.n;++a)
            for(int c=0;c<(k==2?t.n:1);++c)
                for(int x=0;x<t.m;++x) b.push_back({a,c,x,0});
    }
    return b;
}

void squares(const Orbits& o,vector<Wide>& residual,Wide factor) {
    const Tables& t=o.T;
    int blocks=int(take(1,3));
    for(int b=0;b<blocks;++b) {
        int k=int(take(0,2)),d=int(take(1,2));
        assert(k+2*d<=t.degree);
        int rank=int(take(1,200));
        auto v=labels(t,k,d);
        size_t n=v.size();
        assert(n<=3000);
        vector<int> ix(n*n);
        for(size_t i=0;i<n;++i) for(size_t j=0;j<=i;++j) {
            Mono u{v[i].x,v[j].x,0,0};
            if(!k) {
                u[2]=v[i].y;
                u[3]=v[j].y;
            } else {
                u[2]=t.edge[v[i].first][v[j].first];
                if(k==2) u[3]=t.edge[v[i].second][v[j].second];
            }
            ix[i*n+j]=o.at(u);
        }
        for(int l=0;l<rank;++l) {
            vector<pair<size_t,int64_t>> row;
            for(size_t i=0;i<n;++i) {
                int64_t z=take(-R,R);
                if(z) row.emplace_back(i,z);
            }
            for(auto [i,a]:row) for(auto [j,c]:row) {
                if(j>i) break;
                int index=ix[i*n+j];
                if(index>=0) residual[index]-=Wide(a)*c*factor*(i==j ? 1 : 2);
            }
        }
    }
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Row q{};
    set<string> expected{"0"};
    enumerate(q,0,14,expected);
    assert(expected.size()==144);
    vector<LawTerm> law;
    for(int j=0;j<10;++j) {
        int degree=int(take(1,3));
        vector<int> ee;
        for(int k=0;k<degree;++k) ee.push_back(1+int(take(0,27)));
        law.push_back({take(-D,D),ee});
    }
    array<int64_t,4> h{};
    Wide hsum=0;
    for(auto& x:h) { x=take(-D,D); hsum+=mag(x); }
    assert(hsum*1000000<Wide(D)*999994);
    Tables positive(8,4),common(9,3),equal(9,4);
    // The first eight vertices have the same end points in all tables.
    auto terms0=expand(positive,law);
    for(auto& u:law) for(int& x:u.edges) {
        auto [i,j]=positive.ends[x];
        x=common.edge[i][j];
    }
    auto terms1=expand(common,law),terms2=expand(equal,law);
    assert(terms0.size()==4410 && terms1.size()==4410 && terms2.size()==4410);
    int64_t smallest=INT64_MAX;
    string weakest;
    for(int i=0;i<144;++i) {
        string name;
        assert(cin>>name);
        assert(expected.erase(name)==1);
        Row a{};
        for(int j=0;j<int(name.size());++j) a[j]=name[j]-'0';
        const bool prob=name=="0";
        const bool eight=name=="11111111";
        auto& t=prob ? positive : eight ? equal : common;
        auto& terms=prob ? terms0 : eight ? terms2 : terms1;
        Orbits o(t,a,prob);
        vector<Wide> residual(t.terms.size());
        array<int,256> walsh{};
        if(prob) {
            walsh.fill(1);
        } else {
            for(int b=0;b<256;++b) {
                int sum=0;
                for(int j=0;j<8;++j) sum+=a[j]*((b>>j)&1 ? -1 : 1);
                walsh[b]=abs(sum);
            }
            for(int v=1;v<256;v*=2) for(int j=0;j<256;++j) if(!(j&v)) {
                int y=walsh[j]-walsh[j+v];
                walsh[j]+=walsh[j+v];
                walsh[j+v]=y;
            }
        }
        residual[0]=Wide(walsh[0])*D*increase;
        for(auto& u:terms) {
            int k=o.at(u.edges);
            if(k>=0) residual[k]+=Wide(walsh[u.odd])*u.value*increase;
            else assert(!walsh[u.odd]);
        }
        int L=accumulate(a.begin(),a.end(),0);
        if(!prob) {
            for(int j=0;j<8;++j) {
                Mono mono{};
                for(int r=0;r<4;++r) {
                    int k=o.at(mono);
                    if(a[j]) {
                        assert(k>=0);
                        residual[k]-=Wide(256)*a[j]*h[r]*increase;
                    }
                    mono[r]=t.edge[j][8];
                }
            }
        }
        int factor=prob ? 1 : 256*L;
        squares(o,residual,factor);
        Wide margin=residual[0];
        for(size_t j=1;j<residual.size();++j) margin-=mag(residual[j]);
        if(margin<=0) cerr<<"Failed comparison "<<name<<"\n";
        assert(margin>0);
        Wide units=margin/(Wide(factor)*10000000000LL);
        assert(units>=6000000 && units<INT64_MAX);
        if(prob) assert(units==488497155);
        if(eight) assert(units==18381727);
        if(units<smallest) {smallest=int64_t(units);weakest=name;}
        if(prob || eight) cout<<"Comparison "<<name<<" floor "<<int64_t(units)<<"\n";
    }
    string tail;
    assert(!(cin>>tail) && cin.eof() && expected.empty());
    assert(smallest==6009955 && weakest=="33322111");
    cout<<"Verified 143 row types, the coordinate case and positivity. "
        <<"Least margin floor in 10^-12 units "<<smallest<<" at "<<weakest<<"\n";
}
