// Rigorous balls, finite series and fixed point enclosures.
#pragma once
#include <algorithm>
#include <array>
#include <climits>
#include <cfloat>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <utility>
#include <vector>
#ifdef __FAST_MATH__
#error strict IEEE arithmetic is required
#endif
namespace iris {
using namespace std;
using Z = int64_t;
using Big = __int128_t;
inline void insist(bool v, const char *s) {
    if (!v)
        throw runtime_error(s);
}
inline void ieee() {
    static_assert(numeric_limits<double>::is_iec559 && DBL_MANT_DIG == 53 && FLT_RADIX == 2 &&
                  FLT_EVAL_METHOD == 0);
    insist(fegetround() == FE_TONEAREST, "rounding mode");
}
// Intervals have a binary64 midpoint and a nonnegative absolute radius.
// This factor covers short positive expressions for the radius, including
// final outward rounding. The absolute term covers subnormal arithmetic.
constexpr double pad = 0x1p-48, tiny = 0x1p-960, ulp = 0x1p-52;
inline double up(double a) { return a + abs(a) * pad + tiny; }
inline double down(double a) { return a - abs(a) * pad - tiny; }
// |x-x0|<=e. Radii are evaluated as sums of nonnegative terms.
struct I {
    double x, e;
    I() : x(0), e(0) {}
    I(double t) : x(t), e(0) {}
    I(double t, double r) : x(t), e(r) {}
    double hi() const { return up(x + e); }
    double lo() const { return down(x - e); }
    double mag() const { return up(abs(x) + e); }
    bool zero() const { return x == 0 && e == 0; }
};
inline I operator-(I a) { return {-a.x, a.e}; }
inline I operator+(I a, I b) {
    double v = a.x + b.x;
    return {v, up(a.e + b.e + ulp * abs(v))};
}
inline I operator-(I a, I b) { return a + (-b); }
inline I operator*(I a, I b) {
    double v = a.x * b.x;
    return {v, up((abs(a.x) + a.e) * b.e + a.e * abs(b.x) + ulp * abs(v))};
}
inline I operator/(I a, I b) {
    double d = down(abs(b.x) - b.e);
    insist(d > 0, "division");
    double v = a.x / b.x;
    return {v, up((a.e + abs(v) * b.e + tiny) / d + ulp * abs(v))};
}
inline I &operator+=(I &a, I b) { return a = a + b; }
inline I &operator-=(I &a, I b) { return a = a - b; }
inline I &operator*=(I &a, I b) { return a = a * b; }
inline double root_up(double a) {
    insist(isfinite(a), "bad square");
    if (a <= 0)
        return 0.;
    if (a < 1.e-260)
        return 1.1e-130;
    double x = up(sqrt(a));
    insist(x * x > up(a), "sqrt check");
    return x;
}
inline I root(I a) {
    insist(a.lo() > 0, "root interval");
    double x = sqrt(a.x);
    insist(x > 0 && isfinite(x), "root estimate");
    return {x, up((a - I(x) * x).mag() / x)};
}
inline I exact(Z a, Z b = 1) {
    insist(-Z(1LL << 53) < a && a < Z(1LL << 53) && b > 0 && b < Z(1LL << 53),
           "rational input");
    return I(double(a)) / double(b);
}
struct C {
    I r, i;
    C() = default;
    explicit C(I a) : r(a), i() {}
    C(I a, I b) : r(a), i(b) {}
    double mag() const { return up(r.mag() + i.mag()); }
    double eu() const { return root_up((r * r + i * i).hi()); }
    C star() const { return {r, -i}; }
    C times_i() const { return {-i, r}; }
    bool zero() const { return r.zero() && i.zero(); }
};
inline C operator+(C a, C b) { return {a.r + b.r, a.i + b.i}; }
inline C operator-(C a, C b) { return {a.r - b.r, a.i - b.i}; }
inline C operator-(C a) { return {-a.r, -a.i}; }
inline C operator*(C a, C b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
inline C operator*(C a, I b) { return {a.r * b, a.i * b}; }
inline C operator*(I b, C a) { return a * b; }
inline C &operator+=(C &a, C b) { return a = a + b; }
inline C &operator-=(C &a, C b) { return a = a - b; }
inline C &operator*=(C &a, C b) { return a = a * b; }
inline C unit(I x) {
    insist(x.mag() <= 7, "angle range");
    // exp(ix) via degree 52 Taylor. 7^53/53! < 2^-78.
    C a(I(1));
    for (int j = 52; j >= 1; --j)
        a = C(I(1)) + a.times_i() * (x / I(j));
    a.r.e = up(a.r.e + 0x1p-78);
    a.i.e = up(a.i.e + 0x1p-78);
    return a;
}
inline I pi0() {
    // Machin, 36-term alternating series.
    I t;
    for (int k : {5, 239}) {
        I x = I(1) / k, y = x * x, h;
        for (int j = 35; j >= 0; --j)
            h = I(1) / (2 * j + 1) - h * y;
        I a = x * h;
        a.e = up(a.e + 0x1p-154);
        t += I(k == 5 ? 16 : -4) * a;
    }
    return t;
}
template <class T> struct Series {
    int d;
    vector<T> a;
    explicit Series(int deg = 0) : d(deg), a(2 * d + 1) {}
    T &operator[](int j) { return a[j + d]; }
    const T &operator[](int j) const { return a[j + d]; }
    T at(int j) const { return abs(j) <= d ? a[j + d] : T{}; }
};
using Poly = Series<C>;
inline Poly product(const Poly &a, const Poly &b, int cut = 10000) {
    Poly y(min(cut, a.d + b.d));
    for (int i = -a.d; i <= a.d; i++) {
        if (a[i].zero())
            continue;
        int k = max(-b.d, -y.d - i), l = min(b.d, y.d - i);
        for (int j = k; j <= l; j++)
            if (!b[j].zero())
                y[i + j] += a[i] * b[j];
    }
    return y;
}
inline I l1(const Poly &a, int omit = -1) {
    I out;
    for (int j = -a.d; j <= a.d; j++)
        if (abs(j) > omit)
            out += a[j].mag();
    return out;
}
struct Pair {
    Z x = 0, y = 0;
};
struct Pair2 {
    Big x = 0, y = 0;
};
constexpr Z H = Z(1) << 55;
struct Laurent {
    Series<Pair> p;
    double residual;
    explicit Laurent(int d = 0) : p(d), residual(0.) {}
    I size() const {
        Big a = 0;
        for (auto t : p.a)
            a += abs(t.x) + abs(t.y);
        return I(up(double(a) / double(H)));
    }
    C center(int k) const {
        Pair a = p.at(k);
        insist(abs(a.x) <= 3 * H && abs(a.y) <= 3 * H, "wave centre");
        return {I(double(a.x) / H, 4 * ulp), I(double(a.y) / H, 4 * ulp)};
    }
    Poly mid() const {
        Poly t(p.d);
        for (int j = -p.d; j <= p.d; j++)
            t[j] = center(j);
        return t;
    }
};
inline Laurent multiply(const Laurent &a, const Laurent &b, int d, int divisor = 1,
                        bool tail = true) {
    // The inputs have exact l1 <= 16 each, so every dot product fits (<2^119).
    insist(a.size().hi() <= 16 && b.size().hi() <= 16 && divisor >= 1 && divisor <= 30,
           "series range");
    Series<Pair2> c(a.p.d + b.p.d);
    for (int i = -a.p.d; i <= a.p.d; i++) {
        auto u = a.p[i];
        if (!(u.x || u.y))
            continue;
        for (int j = -b.p.d; j <= b.p.d; j++) {
            auto v = b.p[j];
            auto &z = c[i + j];
            z.x += Big(u.x) * v.x - Big(u.y) * v.y;
            z.y += Big(u.x) * v.y + Big(u.y) * v.x;
        }
    }
    Big den = Big(H) * divisor;
    Laurent f(min(d, c.d));
    Big lost = 0;
    for (int i = -c.d; i <= c.d; i++) {
        auto u = c[i];
        if (abs(i) <= d) {
            auto rnd = [&](Big v) {
                Big k = (v + (v < 0 ? -den / 2 : den / 2)) / den;
                insist(k < 32 * Big(H) && k > -32 * Big(H), "coefficient size");
                return Z(k);
            };
            f.p[i] = {rnd(u.x), rnd(u.y)};
        } else
            lost += (u.x < 0 ? -u.x : u.x) + (u.y < 0 ? -u.y : u.y);
    }
    f.residual = up(
        up((tail ? double(lost) : 0.) / (double(H) * double(divisor)) + double(f.p.a.size())) /
        double(H));
    return f;
}
struct Powers {
    Laurent alpha;
    vector<Laurent> P;
    double bound = 0;
    Powers() = default;
    void build(const Laurent &a, int cut) {
        alpha = a;
        bound = a.size().hi();
        insist(bound < 1.5, "tilt norm");
        P.reserve(23);
        P.emplace_back(0);
        P[0].p[0].x = H;
        Laurent e = P[0];
        for (int j = 27; j >= 1; j--) {
            auto z = multiply(a, e, cut, j);
            z.residual = up(z.residual + bound * e.residual / j);
            for (auto &v : z.p.a)
                v = {-v.y, v.x};
            z.p[0].x += H;
            e = std::move(z);
        }
        // Taylor remainder <= 1.5^28/28! < 2^-80.
        e.residual = up(e.residual + 0x1p-80);
        P.push_back(std::move(e));
        for (int m = 2; m <= 22; m++) {
            // For m>12 only individual coefficients in the retained band
            // enter the Gram matrix. Both factors still have uniform errors.
            int j = m <= 12 ? 1 : m - 11;
            auto z = multiply(P[j], P[m - j], cut, 1, m <= 12);
            double f = P[j].residual, g = P[m - j].residual;
            z.residual = up(z.residual + f + g + f * g);
            P.push_back(std::move(z));
        }
        for (int j = 1; j <= 22; j++) {
            if (j < 12)
                insist(P[j].size().hi() < 16, "phase size");
            insist(P[j].residual < .0001, "phase truncation");
        }
    }
    C operator()(int j, int k, bool tail = true) const {
        if (abs(j) > 22)
            throw runtime_error("phase index");
        const auto &a = P[abs(j)];
        if (abs(j) > 12)
            insist(abs(k) <= a.p.d, "Gram truncation");
        C q = a.center(j < 0 ? -k : k);
        if (tail) {
            q.r.e = up(q.r.e + a.residual);
            q.i.e = up(q.i.e + a.residual);
        }
        return j < 0 ? q.star() : q;
    }
    C prim(int j, int k) const {
        if (!j)
            return alpha.center(k);
        C t = (*this)(j, k) - C(I(k == 0 ? 1 : 0));
        return t.times_i() * (I(-1) / j);
    }
};
} // namespace iris
