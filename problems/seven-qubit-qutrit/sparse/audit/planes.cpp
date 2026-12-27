// Direct check of the five-generator case. All 32 Pauli words of each
// check space are kept. Equivalence is checked by a binary linear map
// preserving every physical support after a single permutation of sites.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
using Set = unsigned;
using Axis = array<int,3>;
using Tag = array<int,3>;
using Quad = array<int,4>;
using Sites = array<int,7>;
using Profile = array<int,32>;
using Poly = map<int,int>;

void insist(bool b) { if (!b) throw runtime_error("space verification failed"); }
int card(int m) { return __builtin_popcount(unsigned(m)); }
int odd(int m) { return card(m) % 2; }
int sign(int m) { return 1-2*odd(m); }
int wt(int x) { return card((x & 127) | (x>>7)); }
Set bit(int i) { return Set(1)<<i; }
bool commute(int i, int j) { return odd((i>>2)&j) == odd((j>>2)&i); }
int transpose(int k) { return sign((k>>2)&k); }

const array<Tag,6> types = {{{104020,4,80}, {104020,20,68}, {104020,20,69},
                             {104020,20,71}, {104020,20,74}, {104096,1,104}}};
vector<int> symmetric;
array<array<Set,2>,16> singles{};
vector<Set> lines;
vector<int> members(Set v) {
    vector<int> a;
    for (;v;v&=v-1) a.push_back(__builtin_ctz(v));
    return a;
}
void small() {
    for (int i=1;i<16;i++) for (int j=i+1;j<16;j++)
        if ((i^j)>j && commute(i,j)) lines.push_back(bit(i)|bit(j)|bit(i^j));
    insist(lines.size()==15);
    for (int t=0;t<16;t++) if (transpose(t)==1) {
        symmetric.push_back(t);
        Set opposite=0;
        for (int a=1;a<16;a++)
            if (transpose(a)*(commute(a,t)?1:-1)<0) opposite |= bit(a);
        insist(card(opposite)==6);
        int x=__builtin_ctz(opposite);
        Set p=bit(x);
        for (int i:members(opposite)) if (!commute(x,i)) p|=bit(i);
        singles[t]={p, opposite^p};
        for (Set s: singles[t]) {
            auto A=members(s);
            insist(A.size()==3 && (A[0]^A[1])==A[2]);
            for (int a:A) for (int b:members(opposite))
                if (a!=b) insist(commute(a,b)==!(s&bit(b)));
        }
        Set other=bit(t);
        for (int a:members(p)) for (int b:members(opposite^p)) {
            insist(transpose(t^a^b)==1);
            other|=bit(t^a^b);
        }
        insist(card(other)==10);
    }
    insist(symmetric.size()==10);
}

// Exponent vectors use base five. Coefficients are sums over at most 24
// signed terms. Degree is at most four so there is no carry.
Poly normalized(Poly a) {
    Poly b;
    int d=0;
    for (auto [j,v]:a) d=gcd(d,v);
    for (auto [j,v]:a) if (v) {
        if (b.empty() && v<0) d=-d;
        b[j]=v/d;
    }
    return b;
}
int slot(int i) { return array<int,4>{1,5,25,125}.at(i); }
Poly q(int t) {
    Poly p;
    for (int i=0;i<4;i++) p[slot(i)+slot(i^(t&3))]+=sign(i&(t>>2));
    return p;
}
Poly exterior(Quad Q) {
    // Wedge successive columns of the monomial matrix.
    map<Set,Poly> P;
    P[0][0]=1;
    for (int k:Q) {
        map<Set,Poly> R;
        for (auto& [m,p]:P) for (int a=0;a<4;a++) {
            int i=a^(k&3);
            if (m&bit(i)) continue;
            int e=sign(m>>(i+1))*sign(a&(k>>2));
            for (auto [l,v]:p) R[m|bit(i)][l+slot(a)]+=e*v;
        }
        P.swap(R);
    }
    return normalized(P[15]);
}

struct Class { Set first=0, second=0; bool plane=false; };
array<Class,65536> minors{};
void init() {
    map<Poly,Set> T;
    for (int a:symmetric) for (int b:symmetric) if (a<=b) {
        Poly d;
        for (auto [i,u]:q(a)) for (auto [j,v]:q(b)) d[i+j]+=u*v;
        T[normalized(d)] = bit(a)|bit(b);
    }
    insist(T.size()==55);
    int num[3]{};
    for (Set mask=0;mask<65536;mask++) if (card(mask)==4) {
        auto v=members(mask);
        Quad A{v[3],v[2],v[1],v[0]};
        auto p=exterior(A);
        if (p.empty()) { num[0]++; continue; }
        if (T.count(p)) { num[1]++; minors[mask].first=T[p]; continue; }
        num[2]++;
        Set plane=0;
        for (int i=0;i<3;i++) plane|=bit(A[i]^A[3]);
        insist(find(lines.begin(),lines.end(),plane)!=lines.end());
        minors[mask]={0,plane,true};
    }
    insist(num[0]==240 && num[1]==1520 && num[2]==60);
}
bool full(Set allowed, Set Z, int t) {
    if (card(allowed)<4) return false;
    Set forbid=t<0?0:bit(t);
    Set local=t<0?0:singles[t][0]|singles[t][1];
    for (Set m=allowed;m;m=(m-1)&allowed) if (card(m)==4) {
        auto C=minors[m];
        if (C.first && !(C.first&forbid)) return true;
        if (C.plane && (card(C.second&Z)>=2 || (C.second&local))) return true;
    }
    return false;
}

struct Graph {
    Tag key;
    int g,a,b;
    array<int,128> nb{};
    array<int,32> S{};
    Graph(Tag id) : key(id),g(id[0]),a(id[1]),b(id[2]) {
        int move[7]{}, k=0;
        for (int j=1;j<7;j++) for (int i=0;i<j;i++,k++) if (g&bit(k)) {
            move[i]|=bit(j); move[j]|=bit(i);
        }
        for (int j=1;j<128;j++) nb[j]=nb[j&(j-1)]^move[__builtin_ctz(j)];
        int n=0;
        for (int j=0;j<128;j++) if (!odd(a&j) && !odd(b&j))
            S.at(n++)=j+(nb[j]<<7);
        insist(n==32);
    }
    int lift(int p) const {
        int f=(p&1?a:0)^(p&2?b:0);
        for (int v=0;v<128;v++) if (odd(v&a)+2*odd(v&b)==(p>>2))
            return v|((nb[v]^f)<<7);
        throw runtime_error("missing logical Pauli");
    }
    static bool aligned(int p, int q) {
        return (((p&(q>>7))^(q&(p>>7))) & 127)==0;
    }
    bool diagonal() const {
        for (int i=1;i<32;i++) for (int j=1;j<i;j++) if (aligned(S[i],S[j]))
            for (int k=1;k<j;k++) if ((S[i]^S[j])!=S[k] &&
                  aligned(S[i],S[k]) && aligned(S[j],S[k])) return true;
        return false;
    }
    // Read the input, output and sign on each of the four graph labels.
    pair<int,int> action(int w) const {
        int v=w&127, t=(w>>7)^nb[v];
        int f=min({t,t^a,t^b,t^a^b});
        int p=0;
        int L[4]={0,a,b,a^b};
        while (p<4 && (f^L[p])!=t) ++p;
        insist(p<4);
        if (odd(v&a)) p|=4;
        if (odd(v&b)) p|=8;
        for (int j=0;j<4;j++)
            insist((L[j]^t)==(f^L[(j^p)&3]) && odd(v&L[j])==odd((p>>2)&j));
        return {f,p};
    }
    Profile basis() const {
        Profile T{}; int n=1;
        for (int w:S) if (find(T.begin(),T.begin()+n,w)==T.begin()+n) {
            for (int j=0;j<n;j++) T.at(n+j)=T[j]^w;
            n*=2;
        }
        insist(n==32);
        for (auto& x:T) x=(x&127)|(x>>7);
        return T;
    }
};
vector<int> paulis;
struct Checks {
    Graph H;
    Set X[128]{}, single=0;
    vector<int> F;
    Checks(Tag t) : H(t) {
        for (int u=0;u<128;u++) if (min({u,u^H.a,u^H.b,u^H.a^H.b})==u)
            F.push_back(u);
        for (int w:paulis) {
            auto [f,p]=H.action(w);
            X[f]|=bit(p);
            if (!f && wt(w)==1) single|=bit(p);
        }
        insist(F.size()==32 && !(single&1));
    }
    bool possible(int t, bool spin) const {
        Set Z=X[0];
        if (t>=0) {
            auto [p,q]=singles[t];
            // Try every nonzero support on both unit Bloch spheres.
            bool ok=false;
            for (Set A=p;A;A=(A-1)&p) if (card(A)>1)
                for (Set B=q;B;B=(B-1)&q) if (card(B)>1) {
                    if ((A|B)&Z) continue;
                    Set U=0;
                    for (int i:members(A)) for (int j:members(B)) U|=bit(i^j);
                    if (!(U&Z)) ok=true;
                }
            if (!ok) return false;
        }
        if (full(Z&~1u,Z,t)) return false;
        int spinF=-1;
        Set spinV=0;
        if (spin) {
            int v=12;
            insist((Z&singles[v][0])==singles[v][0]);
            auto [f,p]=H.action(16383);
            spinF=f; spinV=bit(v^p);
        }
        vector<int> keep;
        for (int f:F) if (!full(X[f]|(f==spinF?spinV:0),Z,t)) keep.push_back(f);
        for (int h:H.S) if (h) {
            bool pos=false,neg=false;
            for (int f:keep) {
                if (odd(f&h)) neg=true; else pos=true;
            }
            if (!neg || (wt(h)==3 && !pos)) return false;
        }
        return true;
    }
    vector<int> pass(bool spin=false) const {
        Set Z=X[0], U=0;
        for (Set L:lines) if (!(Z&L)) U|=L;
        for (int v=1;v<16;v++) {
            bool yes=true;
            for (int j:members(U)) if (!commute(v,j)) yes=false;
            if (yes) return {};
        }
        for (int i:members(single)) for (int j:members(single))
            if (!commute(i,j)) return {};
        vector<int> R;
        if (possible(-1,spin)) R.push_back(-1);
        if (!single) for (int t:symmetric) if (possible(t,spin)) R.push_back(t);
        return R;
    }
};

// Compare the supports of the 31 nonidentity words under a site permutation.
// Extend a linear isomorphism one basis image at a time.
bool extend(const Profile& B, const Profile& A, Profile& H, int n) {
    if (n==32) return true;
    for (int v=1;v<32;v++) if (B[v]==A[n] &&
            find(H.begin(),H.begin()+n,v)==H.begin()+n) {
        bool ok=true;
        for (int i=0;i<n;i++) {
            H[n+i]=v^H[i];
            if (A[n+i]!=B[H[n+i]]) ok=false;
        }
        if (ok && extend(B,A,H,2*n)) return true;
    }
    return false;
}
struct Id {
    Profile B{};
    array<int,128> freq{};
    array<array<int,8>,7> counts{};
    explicit Id(Profile A):B(A) {
        for (int v:B) {
            freq[v]++;
            for (int i=0;i<7;i++) if (v&bit(i)) counts[i][card(v)]++;
        }
    }
    bool accepts(const Id& left) const {
        Sites p{0,1,2,3,4,5,6};
        do {
            bool ok=true;
            for (int j=0;j<7;j++) if (counts[p[j]]!=left.counts[j]) { ok=false; break; }
            if (!ok) continue;
            Profile A{};
            array<int,128> f{};
            for (int k=1;k<32;k++) {
                int m=0;
                for (int j=0;j<7;j++) if (left.B[k]&bit(j)) m|=bit(p[j]);
                if (++f[m]>freq[m]) { ok=false; break; }
                A[k]=m;
            }
            Profile H{};
            if (ok && extend(B,A,H,1)) return true;
        } while (next_permutation(p.begin(),p.end()));
        return false;
    }
};
void classify() {
    vector<Id> targets;
    for (auto id:types) targets.emplace_back(Graph(id).basis());
    const int expected[4][8]={
        {497,2170,0,0,0,0,0,0}, {403,2096,24,24,48,24,48,0},
        {273,2370,0,0,0,0,24,0}, {392,2093,7,7,84,28,14,42}};
    int z=0;
    for (int g:{103864,104020,104052,104096}) {
        int tally[8]{};
        set<Axis> seen;
        for (int s=1;s<128;s++) for (int t=1;t<s;t++) {
            Axis v{t,s,t^s};
            sort(v.begin(),v.end());
            if (!seen.insert(v).second) continue;
            Tag id{g,v[0],v[1]};
            if (Graph(id).diagonal()) { tally[0]++; continue; }
            if (Checks(id).pass().empty()) { tally[1]++; continue; }
            Id A(Graph(id).basis());
            int k=0;
            while (k<6 && !targets[k].accepts(A)) k++;
            insist(k<6);
            tally[2+k]++;
        }
        insist(seen.size()==2667);
        cout << "Independent planes " << g;
        for (int j=0;j<8;j++) { insist(tally[j]==expected[z][j]); cout<<" "<<tally[j]; }
        cout<<endl;
        z++;
    }
    const vector<vector<int>> left={{-1},{8,9},{6},{1},{15},{}};
    for (int k=0;k<6;k++) insist(Checks(types[k]).pass(k==5)==left[k]);
    auto C=Checks(types[0]);
    insist((C.single&bit(1)) && (C.X[0]&15u)==15u);
}
int main() {
    for (int a=0;a<(1<<14);a++) if (wt(a)<=2) paulis.push_back(a);
    insist(paulis.size()==211);
    small(); init(); classify();
    cout << "Independent check-space tests passed." << endl;
}
