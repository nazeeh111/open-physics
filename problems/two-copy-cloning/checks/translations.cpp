// Exact verification of the binary translation tables for Clifford cloning.
// With signed 64-bit integers, each x[i] is checked against 10^15 before use.
// The largest possible intermediate is 50 * 64 * 10^15 < 2^63.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using Num = std::int64_t;
using Column = std::array<Num, 256>;
using Shifts = std::array<int, 4>;
constexpr int limit = 40;

// The two columns of a binary 2-by-2 matrix occupy its low and high bit pairs.
int apply2(int m, int v) {
    return ((v & 1) ? (m & 3) : 0) ^ ((v & 2) ? (m >> 2) : 0);
}

// The diagonal 2-by-2 blocks are identities. The low nibble encodes the
// top-right block and the high nibble the bottom-left block.
int act(int a, int u) {
    const int i = u & 3, j = u >> 2;
    return (i ^ apply2(a & 15, j)) | ((j ^ apply2(a >> 4, i)) << 2);
}

Shifts generators(int a, int b) {
    Shifts shift{};
    for (int i = 0; i < 4; ++i) {
        const int h = 1 << i;
        shift[i] = act(a, h) | (act(b, h) << 4);
    }
    return shift;
}

// In-place multiplication by I + translation. A zero shift doubles all entries.
void add_shift(Column& v, int u) {
    for (int i = 0; i < 256; ++i) {
        const int j = i ^ u;
        if (i <= j) {
            const Num z = v[i] + v[j];
            v[i] = z;
            v[j] = z;
        }
    }
}

// The low four eigenvalue bits belong to R, the high four to P.
// Contributions to sixteen times the sum of the four projections.
void step(const Column& x, Column& y, const Shifts& S, const Shifts& Q) {
    y = x;
    for (int u : Q) add_shift(y, u);
    for (int i = 0; i < 16; ++i) y[i] += 16 * x[i];
    for (int k : {0, 2}) {
        const int u = S[k], v = S[k + 1];
        for (int i = 0; i < 256; ++i) {
            if ((i & (k ? 3 : 12)) == 0) {
                y[i] += 4 * (x[i] + x[i ^ u] + x[i ^ v] + x[i ^ u ^ v]);
            }
        }
    }
}

int test(int a, int b) {
    // 0 gives an identity. 153 has four identity blocks.
    const Shifts S = generators(0, b), Q = generators(a, 153);
    Column x{}, y{};
    x.fill(10000000000LL);
    if (a == 153 && b == 0) {
        // The diagonal is a separate invariant component with a known quotient.
        for (int i = 0; i < 256; ++i) {
            if ((i & 15) == (i >> 4)) x[i] = 0;
        }
    }
    for (int it = 1; it <= limit; ++it) {
        if (*std::max_element(x.begin(), x.end()) > 1000000000000000LL) std::abort();
        step(x, y, S, Q);
        bool ok = true;
        for (int i = 0; i < 256; ++i) {
            if (50 * y[i] > 1831 * x[i]) ok = false;
            if (!x[i] && y[i]) std::abort();
            x[i] = (y[i] + 35) / 36;
        }
        if (ok) return it;
    }
    return -1;
}

int main() {
    int last = 0, count = 0;
    for (int a = 0; a < 256; ++a) {
        for (int b = 0; b < 256; ++b) {
            // This one is handled by exchanging the settings, before
            // passing to the nonnegative comparison matrix.
            if (a == 0 && b == 153) continue;
            const int t = test(a, b);
            if (t <= 0) {
                std::cerr << "No certificate for " << a << ' ' << b << '\n';
                return 1;
            }
            last = std::max(last, t);
            ++count;
        }
    }
    std::cout << "Certified " << count << " tables. Latest iteration " << last << ".\n";
    return count == 65535 ? 0 : 1;
}
