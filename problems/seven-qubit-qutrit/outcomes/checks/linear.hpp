#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace exact {
using namespace std;
using Int = int64_t;
using Row = array<Int, 4>;

inline void require(bool ok, const char* message) {
    if (!ok) throw runtime_error(message);
}

template<size_t N> using Vector = array<Int, N>;

inline int bits(unsigned x) { return __builtin_popcount(x); }
inline int parity(unsigned x) { return __builtin_parity(x); }
inline int sign(unsigned x) { return 1 - 2 * parity(x); }

template<size_t N> int first(const Vector<N>& a) {
    for (int i = 0; i < int(N); ++i) if (a[i]) return i;
    return int(N);
}

inline Int checked(Int a) {
    constexpr Int limit = Int(1) << 28;
    require(-limit <= a && a <= limit, "integer too large");
    return a;
}

template<size_t N> void primitive(Vector<N>& a) {
    int i = first(a);
    if (i == int(N)) return;
    Int d = 0;
    for (int j = i; j < int(N) && d != 1; ++j) d = gcd(d, a[j]);
    if (a[i] < 0) d = -d;
    for (int j = i; j < int(N); ++j) a[j] = checked(a[j] / d);
}

// Both rows have entries at most 2^28 in magnitude. The difference
// before reduction is bounded by 2^57. No discarded rows or tolerances.
template<size_t N> void cancel(Vector<N>& a, const Vector<N>& b, int k) {
    Int x = a[k], y = b[k];
    require(x && y, "empty pivot");
    for (int j = 0; j < int(N); ++j) a[j] = y * a[j] - x * b[j];
    primitive(a);
    require(!a[k], "failed cancellation");
}

template<size_t N> struct Basis {
    array<Vector<N>, N> rows{};
    int rank = 0;

    void add(Vector<N> v) {
        primitive(v);
        for (int j = 0; j < int(N); ++j)
            if (v[j] && rows[j][j]) cancel(v, rows[j], j);
        int p = first(v);
        if (p == int(N)) return;
        require(!rows[p][p], "repeated pivot");
        for (auto& a : rows) if (a[p]) cancel(a, v, p);
        rows[p] = v;
        ++rank;
    }

    bool operator==(const Basis& b) const { return rows == b.rows; }
    bool operator<(const Basis& b) const { return rows < b.rows; }

    Vector<N> solution(int j) const {
        require(!rows[j][j], "not a free column");
        Int d = 1;
        for (int i = 0; i < int(N); ++i)
            if (rows[i][j]) d = checked(lcm(d, rows[i][i]));
        Vector<N> x{};
        x[j] = d;
        for (int i = 0; i < int(N); ++i)
            if (rows[i][j]) x[i] = -(d / rows[i][i]) * rows[i][j];
        primitive(x);
        return x;
    }

    Basis orthogonal() const {
        Basis b;
        for (int j = 0; j < int(N); ++j) if (!rows[j][j]) b.add(solution(j));
        require(rank + b.rank == int(N), "dimension");
        return b;
    }

    bool contains(Vector<N> v) const {
        primitive(v);
        for (int j = 0; j < int(N); ++j)
            if (v[j] && rows[j][j]) cancel(v, rows[j], j);
        return first(v) == int(N);
    }

    void join(const Basis& b) {
        for (int j = 0; j < int(N); ++j) if (b.rows[j][j]) add(b.rows[j]);
    }

    // A coordinate vanishes on the nullspace iff its unit vector
    // belongs to the row space. Read this directly from reduced rows.
    bool forces_zero(int j) const {
        if (!rows[j][j]) return false;
        for (int i = 0; i < int(N); ++i) if (i != j && rows[j][i]) return false;
        return true;
    }

    bool all_nonzero_possible() const {
        for (int j = 0; j < int(N); ++j) if (forces_zero(j)) return false;
        return true;
    }
};

using Space = Basis<4>;

inline Row unit(int i) {
    Row v{};
    v[i] = 1;
    return v;
}

inline void write(const Space& B) {
    cout << ' ' << B.rank;
    for (int i = 0; i < 4; ++i)
        if (B.rows[i][i]) for (auto x : B.rows[i]) cout << ' ' << x;
}

// Intersect the nonnegative orthant with the nullspace. Intersecting
// further with sum_i p_i=1 makes a bounded polytope. Each vertex is
// found by adding 3-rank independent coordinate equations.
inline bool positive(const Space& B, vector<Row>* rays = nullptr) {
    if (!B.all_nonzero_possible()) return false;
    if (B.rank == 0 && !rays) return true;
    int support = 0;
    for (int subset = 0; subset < 16; ++subset) {
        if (bits(subset) + B.rank != 3) continue;
        Space span = B;
        for (int i = 0; i < 4; ++i) if (subset >> i & 1) span.add(unit(i));
        if (span.rank != 3) continue;
        for (int j = 0; j < 4; ++j) if (!span.rows[j][j]) {
            auto x = span.solution(j);
            if (*min_element(x.begin(), x.end()) < 0) continue;
            for (int i = 0; i < 4; ++i) if (x[i]) support |= 1 << i;
            if (rays) rays->push_back(x);
        }
    }
    return support == 15;
}
} // namespace exact
