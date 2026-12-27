// Send each survivor of the second enumeration to an explicit listed
// array, not just to another array with the same distance distribution.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
using namespace std;

using Set = array<int,16>;
using Hist = array<int,8>;
void require(bool ok) { if (!ok) throw runtime_error("invalid cover"); }
Hist histogram(const Set& S, int t) {
    Hist h{};
    for (int x:S) h.at(__builtin_popcount(x^t))++;
    return h;
}

struct Target {
    Set a{};
    Hist h{};
    int counts[8][128]{};
    void prepare() {
        h=histogram(a,0);
        for (int x:a) for (int i=1;i<=7;i++)
            counts[i][x&((1<<i)-1)]++;
    }
    bool search(const Set& S, Set z, int d, int used) const {
        if (d==7) {
            sort(z.begin(),z.end());
            return z==a;
        }
        for (int mask=1; mask<128; mask<<=1) if ((mask&used)==0) {
            Set T=z;
            int seen[128]{};
            bool ok=true;
            for (int i=0;i<16;i++) {
                if (S[i]&mask) T[i]|=1<<d;
                if (++seen[T[i]]>counts[d+1][T[i]]) { ok=false; break; }
            }
            if (ok && search(S,T,d+1,used|mask)) return true;
        }
        return false;
    }
};

int main() {
    Target t[31]{};
    for (auto& g:t) {
        for (auto& v:g.a) require(bool(cin>>v) && v>=0 && v<128);
        require(g.a[0]==0 && is_sorted(g.a.begin(),g.a.end()));
        g.prepare();
    }
    int total=0, hits[31]{};
    Set x;
    while (cin>>x[0]) {
        for (int i=1;i<16;i++) require(bool(cin>>x[i]));
        for (int v:x) require(v>=0 && v<128);
        bool covered=false;
        for (int s:x) {
            auto h=histogram(x,s);
            Set a=x;
            for (int& v:a) v^=s;
            for (int j=0;j<31;j++) if (t[j].h==h && t[j].search(a,Set{},0,0)) {
                covered=true;
                hits[j]++;
                break;
            }
            if (covered) break;
        }
        require(covered);
        total++;
    }
    require(cin.eof());
    cout<<total;
    for (int u:hits) cout<<" "<<u;
    cout<<endl;
}
