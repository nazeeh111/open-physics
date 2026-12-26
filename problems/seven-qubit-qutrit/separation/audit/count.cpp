// Count all separated sets containing zero by a clique recursion.
// Separately compare sizes of disjoint orbits supplied on standard input.
// No symmetry reductions are used in the count on the left.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Count = int64_t;
using Set = vector<int>;
using Bits = unsigned __int128;
array<Bits,128> after{};
array<Count,18> counted{}, inferred{}, classes{};
set<Set> used;

void demand(bool condition) {
    if (!condition) throw runtime_error("invalid orbit comparison");
}

int first(Bits w) {
    demand(w != 0);
    auto low = static_cast<unsigned long long>(w);
    return low ? __builtin_ctzll(low) :
           64 + __builtin_ctzll(static_cast<unsigned long long>(w >> 64));
}

void extend(Bits w, int n) {
    demand(n >= 1 && n <= 16);
    ++counted[n];
    while (w) {
        int i = first(w);
        w &= w - 1;
        extend(w & after[i], n + 1);
    }
}

void orbit(const Set& S) {
    const int n = int(S.size());
    demand(1 <= n && n <= 16 && S.front()==0);
    for(int j=0;j<n;++j) {
        demand(S[j] >= 0 && S[j] < 128);
        for (int k=0;k<j;++k)
            demand(S[k] < S[j] && __builtin_popcount(S[k]^S[j]) >= 3);
    }
    // A coordinate permutation of a translated set is determined
    // by ordering its seven columns. First minimize the sorted
    // column sums, then the sorted string list. Count all the ties.
    array<int,7> least;
    least.fill(17);
    Set best;
    Count multiplicity=0;
    for(int a:S) {
        array<int,7> size{}, p{0,1,2,3,4,5,6};
        for(int u:S)for(int j=0;j<7;j++) size[j]+=((u^a)>>j)&1;
        auto w=size;
        sort(w.begin(),w.end());
        if(w>least)continue;
        if(w<least) {
            least=w;
            best.clear();
            multiplicity=0;
        }
        // Try all site permutations consistent with the sorted sizes.
        do {
            bool good=true;
            for(int j=0;j<7;j++)if(size[p[j]]!=least[j]){good=false;break;}
            if(!good)continue;
            Set image;
            for(int x:S){
                int b=0;
                for(int j:p)b=2*b+(((x^a)>>j)&1);
                image.push_back(b);
            }
            sort(image.begin(),image.end());
            if(best.empty() || image<best) {
                best=image;
                multiplicity=0;
            }
            if(image==best) ++multiplicity;
        } while(next_permutation(p.begin(),p.end()));
    }
    demand(multiplicity>0 && 5040*n % multiplicity==0);
    demand(used.insert(best).second);
    inferred[n]+=5040*n/multiplicity;
    ++classes[n];
}

int main() try {
    for(int i=0;i<128;i++)for(int j=i+1;j<128;j++)
        if(__builtin_popcount(i^j)>=3) after[i]|=Bits(1)<<j;
    extend(after[0],1);
    string line;
    while(getline(cin,line)){
        istringstream r(line);
        int a;
        Set L;
        while(r>>a)L.push_back(a);
        demand(r.eof());
        orbit(L);
    }
    demand(cin.eof());
    for (int n=1;n<=16;n++){
        cout<<n<<' '<<classes[n]<<' '<<counted[n]<<' '<<inferred[n]<<endl;
        demand(counted[n]==inferred[n] && counted[n]>0);
    }
    return 0;
} catch(const runtime_error& e) {
    cerr<<e.what()<<endl;
    return 2;
}
