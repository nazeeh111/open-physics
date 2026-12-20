// Price the reweighted regular polygons by exact enumeration.
// First word up to negation, second word in Gray order with no omissions.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using I = std::int64_t;

static void require(bool ok) {
    if (!ok)
        throw std::runtime_error("invalid polygon");
}

static int sign(unsigned a, int j, int r) {
    if (j < 0)
        return -sign(a, j + r, r);
    if (j >= r)
        return -sign(a, j - r, r);
    return (a >> j) & 1U ? -1 : 1;
}

int main() {
    int r, shift, length;
    while (std::cin >> r >> shift >> length) {
        require(r >= 3 && r <= 22 && shift >= -1 && shift <= 1);
        const bool paired = shift >= 0;
        const int q = (r - 1) / 2;
        require(length == (paired ? q + (r + 1 - shift) / 2 : q));
        require(!paired || r <= 13);
        std::vector<I> w(length);
        for (I &c : w) {
            std::cin >> c;
            require(std::cin.good() && c >= -100000000 && c <= 100000000);
        }
        const unsigned count = 1U << r, mask = count - 1;
        const unsigned n = paired ? count : count / 2;
        std::vector<I> self(n);
        for (unsigned a = 0; a < n; ++a) {
            for (int k = 1; k <= q; ++k) {
                const unsigned b = (a >> k) | ((mask ^ a) << (r - k));
                const int distance = std::popcount((a ^ b) & mask);
                self[a] += w[k - 1] * (r - 2 * distance);
            }
        }
        if (!paired) {
            std::cout << *std::max_element(self.begin(), self.end()) << '\n';
            continue;
        }
        I top = std::numeric_limits<I>::min();
        for (unsigned a = 0; a < count / 2; ++a) {
            std::vector<I> h(r);
            I value = self[a];
            for (int j = 0; j < r; ++j) {
                for (int k = 0; k < length - q; ++k)
                    h[j] += w[q + k] * (sign(a, j - k, r) + sign(a, j + k + shift, r));
                value += h[j];
            }
            top = std::max(top, value + self[0]);
            for (unsigned z = 1; z < count; ++z) {
                const int k = std::countr_zero(z);
                const unsigned b = z ^ (z >> 1);
                value += 2 * h[k] * sign(b, k, r);
                top = std::max(top, value + self[b]);
            }
        }
        std::cout << top << '\n';
    }
    require(std::cin.eof());
}
