// Independent expansion, one vector polynomial at a time.
// Encode monomials as products of primes and accumulate coefficient sums.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>

#ifdef NDEBUG
#error Enable assertions
#endif

using Big = __int128_t;
using Num = std::int64_t;
using Table = std::vector<std::vector<int>>;

static void emit(Big x) {
    if (x < 0) { std::cout << '-'; emit(-x); return; }
    if (x >= 10) emit(x/10);
    std::cout << int(x%10);
}

// Pair labels supplied separately as a monomial and tensor indices.
struct Label {
    unsigned mono;
    std::vector<int> coords;
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int width;
    std::cin >> width;
    assert(5 <= width && width <= 6);
    unsigned primes[6][6];
    for (int i=0; i<width; ++i) for (int j=0; j<width; ++j) {
        auto &p = primes[i][j];
        std::cin >> p;
        assert(p>=1 && p<=47);
    }
    int classes;
    std::cin >> classes;
    assert(classes>0 && classes<=6);
    std::map<unsigned,int> order;
    std::vector<Big> sums;
    std::vector<Table> addr;
    for (int c=0; c<classes; ++c) {
        int k,n;
        std::cin >> k >> n;
        assert(k >= 0 && k <= 4 && n>0 && n<=4096);
        std::vector<Label> labels(n);
        for (auto &v : labels) {
            std::cin >> v.mono;
            v.coords.resize(k);
            for (auto &i : v.coords) {
                std::cin >> i;
                assert(i>=0 && i<width);
            }
        }
        Table t(n);
        for (int i=0; i<n; ++i) {
            t[i].resize(i+1);
            for (int j=0; j<=i; ++j) {
                std::uint64_t prod=std::uint64_t(labels[i].mono)*labels[j].mono;
                for (int m=0; m<k; ++m)
                    prod*=primes[labels[i].coords[m]][labels[j].coords[m]];
                assert(prod>0 && prod<=418195493);
                auto entry=order.emplace(unsigned(prod), int(order.size()));
                if (entry.second) sums.push_back(0);
                t[i][j]=entry.first->second;
            }
        }
        addr.push_back(std::move(t));
    }
    unsigned total;
    std::cin >> total;
    assert(total>0 && total<=240*1024);
    for (unsigned col=0; col<total; ++col) {
        int group, entries;
        std::cin >> group >> entries;
        assert(0<=group && group<classes);
        const auto &where=addr[group];
        assert(entries>=0 && entries<=int(where.size()));
        std::vector<std::pair<int,Num>> terms;
        for (int j=0; j<entries; ++j) {
            int pos;
            Num v;
            std::cin >> pos >> v;
            assert(pos>=0 && pos<int(where.size()));
            assert(terms.empty() || terms.back().first < pos);
            assert(v>=-(Num(1)<<41) && v<=(Num(1)<<41));
            const auto &target=where[pos];
            sums[target[pos]]+=Big(v)*v;
            for (auto [q,w]: terms) sums[target[q]]+=2*Big(v)*w;
            terms.emplace_back(pos,v);
        }
    }
    assert(!std::cin.fail());
    std::cin >> std::ws;
    assert(std::cin.eof());
    for (auto [key,i]:order) if (sums[i]) {
        std::cout << key << ' ';
        emit(sums[i]);
        std::cout << '\n';
    }
}
