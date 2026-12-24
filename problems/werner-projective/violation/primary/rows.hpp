// Integer verification of directed charges for each pair of grid points.
// A proposed split may depend on floating arithmetic. Its two parts must
// sum *exactly* to the certified upper bound, including the rounding error.
#pragma once
#include "bounds.hpp"
namespace iris {
using J32 = int32_t;
using Code = uint32_t;
constexpr Z FIX = Z(1) << 21, CAP = Z(1) << 34, BILL = Z(1) << 19, DEN = Z(1) << 23;
static_assert(FIX * FIX / BILL == DEN && (-Z(3) >> 1) == -2);
// Code zero is zero. Remaining codes have a six-bit exponent.
inline double decode(unsigned b) {
    return b ? ldexp(1024. + (b & 1023), int(b >> 10) - 58) : 0.;
}
struct Rounding {
    Matrix<J32> Y{0, 0}, G{0, 0};
    Z amount = 0;
    void build(const Chart &a) {
        int n = 2 * a.size;
        Y = Matrix<J32>(n, A);
        G = Matrix<J32>(n, 2 * A);
        double my = 0, mg = 0;
        for (int i = 0; i < n; i++) {
            I y;
            for (int k = 0; k < A; k++) {
                auto x = a.Y[i][k];
                Y[i][k] = J32(round(x * FIX));
                y += abs(x);
            }
            my = max(my, y.hi());
            for (int side = 0; side < 2; side++) {
                I g;
                for (int k = 0; k < A; k++) {
                    auto x = a.G[i][index(side, k)];
                    G[i][A * side + k] = J32(round(x * FIX));
                    g += abs(x);
                }
                mg = max(mg, g.hi());
            }
        }
        I r = I(.5) / FIX;
        I tol = (r + dot_error) * my + r * (I(mg) + r * A);
        amount = Z(ceil((tol * BILL).hi()));
        insist(amount < 1000000 && amount >= 0, "integer lift");
    }
};
struct Price {
    Z e, tau, b, m;
    double u;
    Big cost;
};
inline vector<Price> prices(const Chart &a, const vector<Code> &codes) {
    int n = a.size * 2;
    vector<Price> w(n);
    insist(int(codes.size()) == n, "number of prices");
    for (int i = 0; i < n; i++) {
        Code t = codes[i];
        double u = decode(t & 65535);
        Z k = Z(round(BILL * decode(t >> 16)));
        I h = I(double(k) / BILL);
        insist(u > 0 && k >= 0 && k <= BILL * 512, "row weight");
        auto *r = a.data[i];
        double cost = a.cost(i, h);
        double b = (I(r[2]) - a.penalty * h * .5).lo();
        insist(isfinite(cost) && abs(cost) < 1.e5 && abs(b) < 64. && r[0] >= 0. && r[0] < 1. &&
                   r[3] >= 0.,
               "row range");
        w[i] = {Z(ceil(r[3] * BILL)), k, Z(floor(b * DEN)),
                Z(ceil(r[0] * CAP)),  u, Big(floor(cost * (CAP * BILL)))};
    }
    return w;
}
inline Z upper_product(const J32 *t, const J32 *u, Z raise) {
    // The 84 products are bounded by 2^54 in modulus.
    // Accumulate modulo 2^64 to allow vectorization. The signed sum
    // has modulus below 2^61, so the C++20 conversion recovers it.
    uint64_t word = 0;
    for (int k = 0; k < A; k++)
        word += static_cast<uint64_t>(Z(t[k]) * u[k]);
    const Z d = static_cast<Z>(word);
    return ((d + DEN - 1) >> 23) + raise;
}
inline Z charge(const Price &i, const Price &j, Z v) {
    return max<Z>(0, v + i.e - ((i.tau * j.b) >> 23));
}
struct Result {
    double slack;
    int worst;
    double deficit;
};
inline Result control(const Chart &a, const vector<Code> &codes) {
    int n = 2 * a.size;
    Rounding m;
    m.build(a);
    vector<Price> z = prices(a, codes);
    Z mass = 0;
    for (auto &p : z)
        mass += p.m;
    insist(mass <= 8 * CAP, "cap mass");
    for (int i = 0; i < n; i++) {
        auto &p = z[i];
        Z d = upper_product(m.G[i] + (i >= a.size ? A : 0), m.Y[i], m.amount);
        p.cost -= Big(p.m) * charge(p, p, (d + 1) >> 1);
        Big sum = 0;
        for (int t = 0; t < 2; t++) {
            const J32 *v = m.G[i] + A * t;
            for (int j = max(i + 1, a.size * t); j < a.size * (t + 1); j++) {
                auto &q = z[j];
                Z total = upper_product(v, m.Y[j], m.amount);
                // Split into two exact integers. Their sum is independent of rounding.
                Z x = Z(double(total) * q.u / (p.u + q.u));
                insist(abs(x) <= abs(total) + 1, "integer share");
                sum += Big(q.m) * charge(p, q, x);
                q.cost -= Big(p.m) * charge(q, p, total - x);
            }
        }
        p.cost -= sum;
    }
    int w = 0;
    for (int i = 1; i < n; i++)
        if (z[i].cost < z[w].cost)
            w = i;
    Big penalty = 0;
    for (auto &p : z)
        if (p.cost < 0)
            penalty -= p.cost * p.m;
    return {double(z[w].cost) / double(CAP * BILL), w,
            penalty ? up(double(penalty) / double(CAP * BILL) / double(CAP)) : 0.};
}
} // namespace iris
