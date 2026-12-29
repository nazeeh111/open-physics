// Direct expansion of the actual tensor vectors. No minor formulas, numerical
// libraries or optimizer. Each output term describes a pair of bit triples at
// each site, before any right action, transpose, or reduction of unused sites.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

using Wide = __int128;
using Bits = array<unsigned char,7>;
using Word = vector<int>;
using Terms = vector<pair<Word, long long>>;
using Counts = unordered_map<uint64_t,Wide>;

static void require(bool b, const char* what) {
    if (!b) throw runtime_error(what);
}
static Wide add(Wide a, Wide b) {
    Wide c;
    require(!__builtin_add_overflow(a,b,&c), "addition overflow");
    return c;
}
static Wide mul(Wide a, Wide b) {
    Wide c;
    require(!__builtin_mul_overflow(a,b,&c), "product overflow");
    return c;
}
static string decimal(Wide n) {
    if (n<0) return "-" + decimal(mul(n,-1));
    string s;
    do { s += char('0'+int(n%10)); n/=10; } while (n);
    reverse(s.begin(),s.end());
    return s;
}
static int factorial(int n) {
    require(0<=n && n<=7, "factorial");
    return n ? n*factorial(n-1) : 1;
}
static long long power(int base, int n) {
    long long z=1;
    while (n-- > 0) z*=base;
    return z;
}

static Terms cross(const Terms& a, const Terms& b) {
    Terms total;
    for (auto& [x,v]: a) for (auto& [y,w]: b) {
        auto z=x;
        z.insert(z.end(),y.begin(),y.end());
        total.emplace_back(z, v*w);
    }
    return total;
}
static vector<Word> nondecreasing(int n, int symbols, int lo=0) {
    if (n==0) return {Word{}};
    vector<Word> r;
    for (int a=lo; a<symbols; ++a) for (auto v:nondecreasing(n-1,symbols,a)) {
        v.insert(v.begin(),a);
        r.push_back(v);
    }
    return r;
}

// Symmetrize positions, including multiplicities of repeated indices.
static Terms symmetric(Word v, const vector<Terms>& letters) {
    long long m=1;
    for (int i=0; i<int(letters.size()); ++i)
        m*=factorial(int(count(v.begin(),v.end(),i)));
    Terms ans;
    do {
        Terms term={{Word{},m}};
        for (int i:v) term=cross(term,letters.at(i));
        ans.insert(ans.end(),term.begin(),term.end());
    } while (next_permutation(v.begin(),v.end()));
    return ans;
}
struct Diagram {
    vector<Terms> vectors;
    int divisor;
};
static Diagram active(int a, int b, int c, bool holes) {
    require(0<=c && c<=b && b<=a, "shape");
    vector<Terms> single, wedge;
    for (int i=0; i<3; ++i) {
        single.push_back({{{i},1}});
        int j=(i+1)%3,k=(i+2)%3;
        wedge.push_back({{{j,k},1}, {{k,j},-1}});
    }
    Terms det;
    Word d={0,1,2};
    do {
        int s=1;
        for (int i=0;i<3;++i) for(int j=0;j<i;++j) if(d[i]<d[j]) s=-s;
        det.emplace_back(d,s);
    } while (next_permutation(d.begin(),d.end()));
    Diagram result;
    result.divisor=int(factorial(a-b)*factorial(b-c)*power(2,b-c)*power(6,c));
    for (auto v:nondecreasing(a-b,3)) for (auto w:nondecreasing(b-c,3)) {
        Terms t=cross(symmetric(v,single),symmetric(w,wedge));
        for (int i=0;i<c;++i) t=cross(t,det);
        for (auto& e:t) for (int& r:e.first) r=(1<<r)^(holes ? 7 : 0);
        result.vectors.push_back(t);
    }
    return result;
}
static Diagram unused(int u, int h, int t) {
    require(0<=t && 2*t<=h && h<=u, "unused shape");
    const Terms D0={{{1},1},{{2},-1}};
    const Terms D1={{{1},1},{{2},1},{{4},-2}};
    Terms wedge=cross(D0,D1);
    for(auto p:cross(D1,D0)) wedge.emplace_back(p.first,-p.second);
    Diagram r;
    r.divisor=int(factorial(h-2*t)*power(2,t));
    for (auto v:nondecreasing(h-2*t,2)) {
        Terms P=cross({{Word(u-h,0),1}},symmetric(v,{D0,D1}));
        for (int i=0;i<t;++i) P=cross(P,wedge);
        r.vectors.push_back(P);
    }
    return r;
}
static bool allowed(const Word& v, int m, int op) {
    require(int(v.size())==m, "measured length");
    for (int j=0;j<3;++j) {
        int weight=0;
        for (int x:v) weight+=int(bool(x&(1<<j)))^(j==0 && op!=0);
        if (weight!=(m-1)/2 && weight!=(m-1)/2+1) return false;
    }
    return true;
}

static unsigned char digit[8][8];
static void init() {
    for (auto& v:digit) for(auto& e:v) e=255;
    digit[0][0]=0;
    digit[7][7]=19;
    for (int i=0;i<3;++i) for (int j=0;j<3;++j) {
        digit[1<<i][1<<j]=1+3*i+j;
        digit[7^(1<<i)][7^(1<<j)]=10+3*i+j;
    }
}
// Sorted base-20 words are sufficient because the test matrix is separately
// invariant under permutations of the measured and unmeasured sites.
static uint64_t label(Bits a, const Bits& b, int m) {
    for (int i=0;i<7;++i) {
        a[i]=digit[a[i]][b[i]];
        require(a[i]<20,"site charge");
        for (int j=i; j>(i<m ? 0 : m) && a[j]<a[j-1]; --j) swap(a[j],a[j-1]);
    }
    uint64_t out=0;
    for (auto v:a) out=20*out+v;
    return out;
}

static void block(istream& in, int m, array<Counts,3>& all) {
    string name;
    int op,h,t,r,n;
    in>>op>>name>>h>>t>>r>>n;
    require(in.good() && name.size()==8 && 0<=op && op<=2 && r>0 && n>0,"block header");
    Word shape;
    int sum=0;
    for (char c:name) {
        require(c>='0' && c<='7',"digit");
        shape.push_back(c-'0');
        sum+=c-'0';
    }
    require(sum==m,"size");
    auto X=active(shape[1],shape[2],shape[3],false);
    auto Y=active(shape[4],shape[5],shape[6],true);
    auto U=unused(7-m,h,t);
    vector<Terms> polys;
    for (const auto& a:X.vectors) for (const auto& b:Y.vectors) {
        auto P=cross(cross({{Word(shape[0],0),1}},a),cross(b,{{Word(shape[7],7),1}}));
        bool ok=allowed(P.front().first,m,op);
        for (auto& v:P) require(allowed(v.first,m,op)==ok, "weight drift");
        if (ok) for (const auto& u:U.vectors) polys.push_back(cross(P,u));
    }
    require(int(polys.size())==n,"column count");
    map<Bits,int> ix;
    vector<Bits> words;
    vector<vector<pair<int,long long>>> vectors;
    for (const auto& P:polys) {
        map<int,long long> q;
        for (auto& [p,a]:P) {
            require(p.size()==7,"vector length");
            Bits d{};
            copy(p.begin(),p.end(),d.begin());
            auto entry=ix.emplace(d,int(words.size()));
            if (entry.second) words.push_back(d);
            q[entry.first->second]+=a;
        }
        vectors.emplace_back(q.begin(),q.end());
    }
    vector<vector<Wide>> V(words.size(),vector<Wide>(r,0));
    for (int j=0;j<r;++j) for (int i=0;i<n;++i) {
        long long x=0;
        in>>x;
        require(bool(in),"missing vector coordinate");
        for (auto [p,c]:vectors[i]) V[p][j]=add(V[p][j],mul(x,c));
    }
    Counts cells;
    for (size_t i=0;i<words.size();++i) for(size_t j=0;j<words.size();++j) {
        Wide v=0;
        for(int k=0;k<r;++k) v=add(v,mul(V[i][k],V[j][k]));
        if(v) {
            auto& z=cells[label(words[i],words[j],m)];
            z=add(z,v);
        }
    }
    Wide divisor=Wide(X.divisor)*Y.divisor*U.divisor;
    for(auto& p:cells) {
        require(p.second%divisor==0,"normalization");
        auto& v=all[op][p.first];
        v=add(v,p.second/divisor);
    }
}

static void flush(int m, const array<Counts,3>& all) {
    if (!m) return;
    for (int j=0;j<3;++j) for(auto& p:all[j]) if(p.second)
        cout<<m<<' '<<j<<' '<<p.first<<' '<<decimal(p.second)<<'\n';
    cout<<"done "<<m<<'\n'<<std::flush;
}
int main(int argc,char** argv) {
    try {
        require(argc==2,"usage: cells layers.txt");
        ifstream in(argv[1]);
        require(in.good(),"cannot open layer file");
        init();
        array<Counts,3> all;
        int m=0;
        string tag,line;
        while (in>>tag) {
            if(tag=="M") {
                flush(m,all);
                for(auto& q:all) q.clear();
                long long n;
                in>>m>>n;
                require(3<=m && m<=7 && n>0,"section header");
            } else if(tag=="B") block(in,m,all);
            else if(tag=="E") getline(in,line);
            else throw runtime_error("bad record");
        }
        flush(m,all);
        return 0;
    } catch(const exception& e) {
        cerr<<e.what()<<'\n';
        return 1;
    }
}
