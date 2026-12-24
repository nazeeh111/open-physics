// Independent dyadic interval arithmetic. Only integer comparisons accept data.
#pragma once
#include <algorithm>
#include <utility>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>
namespace audit {
using namespace std;
using L = long long;
using Wide = __int128;
constexpr int SHIFT = 52;
constexpr L ONE = 1LL << SHIFT;
constexpr L TURN = 1LL << 60;
static_assert(sizeof(L) == 8 && (-3LL >> 1) == -2);
inline void demand(bool q, const char *why) {
    if (!q)
        throw runtime_error(why);
}
inline L fit(Wide n) {
    demand(n >= -Wide(0x7fffffffffffffffLL) && n <= 0x7fffffffffffffffLL, "dyadic range");
    return L(n);
}
inline Wide floorby(Wide n, Wide d) {
    demand(d > 0, "division sign");
    return (n < 0) ? -((-n + d - 1) / d) : n / d;
}
inline L rounded(Wide n, Wide d) { return fit(floorby(n + d / 2, d)); }
inline L add(L a, L b) {
    L c;
    demand(!__builtin_add_overflow(a, b, &c) && c != numeric_limits<L>::min(), "sum range");
    return c;
}
inline L isqrt0(Wide x) {
    demand(x >= 0, "negative square");
    if (!x)
        return 0;
    demand(x < (Wide(1) << 125), "root range");
    L k = L(sqrt(double(x)));
    while (Wide(k) * k > x)
        --k;
    while (Wide(k + 1) * (k + 1) <= x)
        ++k;
    return k;
}
inline L isqrt1(Wide x) {
    L k = isqrt0(x);
    return k + (Wide(k) * k < x);
}
struct I {
    L lo = 0, hi = 0;
    I() = default;
    I(L a, L b) : lo(a), hi(b) {}
    explicit I(int n) : lo(fit(Wide(n) * ONE)), hi(lo) {}
    static I from(L x) { return {x, x}; }
    static I within(L x, L r) { return {add(x, -r), add(x, r)}; }
    L absmax() const { return max(-lo, hi); }
    bool zero() const { return !lo && !hi; }
    double mid() const { return .5 * (double(lo) + double(hi)) / ONE; }
    I opposite() const { return {-hi, -lo}; }
};
inline I quotient(Wide a, Wide b) { return {fit(floorby(a, b)), fit(-floorby(-a, b))}; }
inline I rat(L a, L b) { return quotient(Wide(a) * ONE, b); }
inline I operator+(I a, I b) { return {add(a.lo, b.lo), add(a.hi, b.hi)}; }
inline I operator-(I a) { return a.opposite(); }
inline I operator-(I a, I b) { return a + (-b); }
inline I operator*(I a, I b) {
    Wide s = Wide(a.lo) * b.lo, t = Wide(a.lo) * b.hi, u = Wide(a.hi) * b.lo,
         v = Wide(a.hi) * b.hi;
    return {fit(min(min(s, t), min(u, v)) >> SHIFT),
            fit((max(max(s, t), max(u, v)) + ONE - 1) >> SHIFT)};
}
inline I operator*(I a, int n) {
    if (n < 0)
        return (-a) * (-n);
    return {fit(Wide(a.lo) * n), fit(Wide(a.hi) * n)};
}
inline I over(I a, int m) { return {fit(floorby(a.lo, m)), fit(-floorby(-Wide(a.hi), m))}; }
inline I reciprocal(I t) {
    demand(t.lo > 0, "positive scalar required");
    return {fit(Wide(ONE) * ONE / t.hi), fit((Wide(ONE) * ONE + t.lo - 1) / t.lo)};
}
inline I root(I t) {
    demand(t.lo >= 0, "positive sqrt");
    return {isqrt0(Wide(t.lo) * ONE), isqrt1(Wide(t.hi) * ONE)};
}
inline I &operator+=(I &a, I b) { return a = a + b; }
inline I &operator-=(I &a, I b) { return a = a - b; }
inline I &operator*=(I &a, I b) { return a = a * b; }
inline L mul_up(L a, L b) { return fit((Wide(a) * b + ONE - 1) >> SHIFT); }
inline I abs0(I a) { return I::from(a.absmax()); }
struct Z {
    I a, b;
    Z() = default;
    explicit Z(I x) : a(x) {}
    Z(I x, I y) : a(x), b(y) {}
    Z bar() const { return {a, -b}; }
    Z phase(int p) const {
        p = (p % 4 + 4) % 4;
        return p == 0 ? *this : p == 1 ? Z(-b, a) : p == 2 ? Z(-a, -b) : Z(b, -a);
    }
    L absup() const {
        return isqrt1(Wide(a.absmax()) * a.absmax() + Wide(b.absmax()) * b.absmax());
    }
    L l1() const { return add(a.absmax(), b.absmax()); }
    bool empty() const { return a.zero() && b.zero(); }
};
inline Z operator+(Z a, Z b) { return {a.a + b.a, a.b + b.b}; }
inline Z operator-(Z a) { return {-a.a, -a.b}; }
inline Z operator-(Z a, Z b) { return a + (-b); }
inline Z operator*(Z a, Z b) { return {a.a * b.a - a.b * b.b, a.a * b.b + a.b * b.a}; }
inline Z operator*(Z a, I b) { return {a.a * b, a.b * b}; }
inline Z operator*(Z a, int b) { return {a.a * b, a.b * b}; }
inline Z over(Z a, int k) { return {over(a.a, k), over(a.b, k)}; }
inline Z &operator+=(Z &a, Z b) { return a = a + b; }
inline Z &operator-=(Z &a, Z b) { return a = a - b; }
template <class T> struct Array {
    int m = 0, n = 0;
    vector<T> v;
    Array() = default;
    Array(int h, int w) : m(h), n(w), v(size_t(h) * w) {}
    T *operator[](int i) { return v.data() + i * n; }
    const T *operator[](int i) const { return v.data() + i * n; }
};
using Table = Array<I>;
using Spectrum = Array<Z>;
struct Pair {
    L r = 0, t = 0;
    Pair bar() const { return {r, -t}; }
    Z enclose(L tol) const {
        I a = quotient(r, TURN / ONE), b = quotient(t, TURN / ONE);
        I w(-tol, tol);
        return {a + w, b + w};
    }
};
inline Pair times(Pair a, Pair b) {
    Wide x = Wide(a.r) * b.r - Wide(a.t) * b.t;
    Wide y = Wide(a.r) * b.t + Wide(a.t) * b.r;
    return {fit((x + TURN / 2) >> 60), fit((y + TURN / 2) >> 60)};
}
inline Pair exp0(L a) {
    demand(abs(a) <= TURN / 2 * 3, "argument");
    Pair t{TURN, 0};
    // Integer Horner evaluation of exp(i a/2^60). The proof gives
    // less than five units of absolute error for |a/2^60| <= 3/2.
    for (int h = 29; h >= 1; --h) {
        t = {add(TURN, rounded(-Wide(a) * t.t, Wide(h) * TURN)),
             rounded(Wide(a) * t.r, Wide(h) * TURN)};
    }
    return t;
}
inline Pair omega(int k, int n) {
    // floor(pi*2^60), also checked by verify.py.
    constexpr L PI = 3622009729038561421LL;
    k = (k % n + n) % n;
    int q = (8 * k + n) / (2 * n);
    Pair w = exp0(rounded(Wide(PI) * (4 * k - q * n), 2 * n));
    for (int i = 0; i < q; i++)
        w = {-w.t, w.r};
    return w;
}
inline Z root_of_unity(int k, int n) { return omega(k, n).enclose(1); }
} // namespace audit
