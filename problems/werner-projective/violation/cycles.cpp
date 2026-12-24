// Independent enumeration using antipodal cyclic Hamming distances.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
using Int = std::int64_t;
static void check(bool q) {
    if (!q)
        throw std::runtime_error("bad input to the cyclic enumeration");
}

int main() {
    int r, d;
    while (std::cin >> r >> d) {
        check(3 <= r && r <= (d < 0 ? 22 : 13) && -1 <= d && d <= 1);
        const int n = (r - 1) / 2;
        const int m = d < 0 ? 0 : (r + 1 - d) / 2;
        const Word count = Word(1) << r, mask = count - 1;
        std::vector<Int> w(n + m);
        for (auto &a : w) {
            check(bool(std::cin >> a));
            check(-100000000 <= a && a <= 100000000);
        }
        auto full = [&](Word a) { return a | ((mask - a) << r); };
        auto at = [&](Word a, Word b, int k) {
            return r - 2 * std::popcount((a ^ (full(b) >> k)) & mask);
        };
        Int best = -(Int(1) << 55);
        std::vector<Int> self(count);
        for (Word a = 0; a < count; ++a) {
            for (int i = 0; i < n; ++i)
                self[a] += w[i] * at(a, a, i + 1);
            if (!m)
                best = std::max(best, self[a]);
        }
        if (m) {
            for (Word a = 0; a < count; ++a) {
                bool canonical = true;
                Word b = a;
                for (int t = 0; t < 2 * r; ++t) {
                    if (b < a)
                        canonical = false;
                    b = (b >> 1) | ((1 - (b & 1)) << (r - 1));
                }
                if (!canonical)
                    continue;
                for (Word z = 0; z < count; ++z) {
                    Int s = self[a] + self[z];
                    for (int j = 0; j < m; ++j)
                        s += w[n + j] * (at(a, z, j) + at(z, a, j + d));
                    best = std::max(best, s);
                }
            }
        }
        std::cout << best << '\n';
    }
    check(std::cin.eof());
}
