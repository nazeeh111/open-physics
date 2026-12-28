#pragma once
#include <array>
#include <cstdint>
#include <stdexcept>
#include <vector>

// The verifier receives the original equations and proposed kernel vectors.
// It never uses pivot choices or elimination entries from the rational solver.
namespace exact {
inline uint64_t verification_count = 0;
namespace second {
constexpr int p = 65521;
constexpr bool prime() {
    for (int i = 2; i*i <= p; ++i) if (p % i == 0) return false;
    return true;
}
static_assert(prime(), "prime required");
using TestRow = std::array<int64_t,35>;

// Use the last nonzero position, with no division or back substitution.
// All entries are reduced modulo p after every operation. A nonzero
// minor in this field gives a lower bound for the rational rank.
inline int lower_rank(const std::vector<TestRow>& input) {
    std::array<TestRow,35> pivots{};
    int rank = 0;
    for (auto row : input) {
        for (auto& x : row) x %= p;
        for (int j = 34; j >= 0; --j) {
            const int64_t a = row[j];
            if (!a) continue;
            auto& b = pivots[j];
            if (!b[j]) {
                b = row;
                ++rank;
                break;
            }
            for (int k = 0; k < j; ++k) row[k] = (b[j]*row[k] - a*b[k]) % p;
        }
    }
    return rank;
}
} // namespace second

inline void verify_kernel(const std::vector<second::TestRow>& equations,
                          const std::vector<second::TestRow>& kernel) {
    const int size = int(kernel.size());
    if (second::lower_rank(kernel) != size || second::lower_rank(equations) != 35-size)
        throw std::runtime_error("independent dimension check");
    for (const auto& v : kernel) for (const auto& e : equations) {
        __int128 dot = 0;
        for (int j = 0; j < 35; ++j) dot += __int128(v[j]) * e[j];
        if (dot != 0) throw std::runtime_error("candidate outside rational kernel");
    }
    ++verification_count;
}
} // namespace exact
