// Exact lower bounds for the ordinary block matrices.
// The driver sends little-endian int64_t words. Compile with GCC or Clang.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using i64 = std::int64_t;
using wide = __int128;
using std::size_t;
using std::vector;
static constexpr i64 limit = i64(1) << 61;

static void ensure(bool ok, const std::string& why) {
    if (!ok) throw std::runtime_error(why);
}

static i64 read64() {
    unsigned char b[8];
    ensure(bool(std::cin.read(reinterpret_cast<char*>(b), 8)), "short word");
    wide x = 0;
    for (int i = 7; i >= 0; --i) x = 256*x + b[i];
    if (b[7] >= 128) x -= wide(1) << 64;
    return static_cast<i64>(x);
}

static int size_field() {
    const auto n = read64();
    ensure(n > 0 && n <= 4096, "matrix size");
    return static_cast<int>(n);
}

static void verify(int block, bool reverse) {
    const int n = size_field(), m = size_field();
    vector<wide> diag(n);
    vector<i64> F(size_t(n)*m);
    for (auto& d : diag) {
        const i64 z = read64(), s = read64();
        ensure(s >= 1 && s <= 65536, "scale");
        d = wide(z)*s;
    }
    for (auto& a : F) {
        a = read64();
        ensure(-(i64(1)<<44) < a && a < (i64(1)<<44), "factor range");
    }
    // Exact Gram. At most 4096 products of two numbers below 2^44.
    // Every diagonal adjustment has magnitude at most 2^79.
    vector<wide> H(size_t(n)*n);
    int shift = 0;
    for (int i = 0; i < n; ++i) {
        const int r = reverse ? n-1-i : i;
        const auto a = F.data()+size_t(r)*m;
        for (int j = 0; j <= i; ++j) {
            const int s = reverse ? n-1-j : j;
            const auto b = F.data()+size_t(s)*m;
            wide h = 0;
            for (int k = 0; k < m; ++k) h += wide(a[k])*b[k];
            if (i == j) {
                h -= diag[r];
                ensure(h > 0, "nonpositive diagonal");
                while ((h >> shift) >= (limit >> 1)) ++shift;
            }
            H[size_t(i)*n+j] = h;
        }
    }
    // Truncate towards zero. Subtract n times the identity to cover
    // the entrywise error in operator norm, also for negative entries.
    vector<i64> Q(size_t(n)*n);
    const wide unit = wide(1)<<shift;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            const size_t r = size_t(i)*n+j;
            const wide h = H[r]/unit - (i == j ? n : 0);
            ensure(-limit < h && h < limit, "initial range");
            Q[r] = static_cast<i64>(h);
        }
    }
    i64 smallest = limit;
    vector<i64> v(n);
    for (int k = 0; k < n; ++k) {
        const i64 d = Q[size_t(k)*n+k];
        ensure(d > 0, "nonpositive pivot " + std::to_string(k));
        smallest = std::min(smallest, d);
        const int count = n-k-1;
        for (int i = k+1; i < n; ++i) v[i] = Q[size_t(i)*n+k];
        // Before truncation every product is below 2^122 in magnitude.
        // One subtraction and the debit still fit in signed 128 bits.
        for (int i = k+1; i < n; ++i) {
            i64* row = Q.data()+size_t(i)*n;
            for (int j = k+1; j <= i; ++j) {
                const wide h = wide(row[j]) - wide(v[i])*v[j]/d
                             - (i == j ? count : 0);
                if (h <= -limit || h >= limit)
                    throw std::runtime_error("Schur range");
                row[j] = static_cast<i64>(h);
            }
        }
    }
    std::cout << "block " << block << " order " << n << " rank columns " << m
              << " shift " << shift << " minimum pivot " << smallest << std::endl;
}

int main(int argc, char** argv) {
    try {
        std::ios::sync_with_stdio(false);
        std::cin.tie(nullptr);
        const bool rev = argc == 2 && std::string(argv[1]) == "--reverse";
        ensure(argc == 1 || rev, "usage: diagonal [--reverse]");
        const int count = size_field();
        for (int i = 0; i < count; ++i) verify(i, rev);
        ensure(std::cin.peek() == std::char_traits<char>::eof(), "trailing bytes");
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "Failed: " << e.what() << std::endl;
        return 1;
    }
}
