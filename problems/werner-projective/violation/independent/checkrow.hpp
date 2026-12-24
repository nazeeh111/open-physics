// Independent assembly and verification of the two-point bounds.
#pragma once
#include "evaluation.hpp"
namespace audit {
inline int direct(int s, int i) { return i < B ? i + s * B : B + i; }
inline Matrix unfold(const Inversion &h) {
    Matrix e(D, D);
    for (int i = 0; i < D; i++)
        for (int j = 0; j < D; j++) {
            if (i >= 2 * B && j >= 2 * B)
                e[i][j] = h.inv[i][j];
            else if (i >= 2 * B)
                e[i][j] =
                    add(h.inv[i][j % B], j < B ? h.inv[i][j % B + B] : -h.inv[i][j % B + B]);
            else if (j >= 2 * B)
                e[i][j] =
                    add(h.inv[i % B][j], i < B ? h.inv[i % B + B][j] : -h.inv[i % B + B][j]);
            else {
                L v = 0;
                for (int r = 0; r < 2; r++)
                    for (int t = 0; t < 2; t++) {
                        int s = (r * i / B + t * j / B) % 2 ? -1 : 1;
                        v = add(v, h.inv[i % B + B * r][j % B + B * t] * s);
                    }
                e[i][j] = v;
            }
        }
    for (L x : e.v)
        demand(abs(x) <= 64 * ONE, "metric");
    return e;
}
constexpr int BILL = 22, UNIT = 36;
struct Row {
    L weight = 0, t = 0, b = 0, mass = 0, corr = 0;
    Wide left = 0;
    void load(uint32_t v) {
        uint32_t a = v & 65535, b = v >> 16;
        demand(a > 0 && (a >> 10) <= 49, "price split");
        weight = L(1024 + (a & 1023)) << (a >> 10);
        // Exact multiple of 2^-19 after rounding.
        Wide z = b ? (Wide(1024 + (b & 1023)) << (b >> 10)) : 0;
        t = fit((z + (Wide(1) << 38)) >> 39);
        demand(0 <= t && t <= (512LL << 19), "multiplier");
    }
};
struct Majorant {
    I coeff[4]{}, mass_bound, extra, reserved, price, energy;
    array<I, D> v{};
    L e0 = 0, eq = 0, eb = 0;
    array<array<L, D>, 2> f{};
    int j;
    I zbase;
    void build(const Moment &m, const Matrix &h, const Local &u, const Local &v0, L curve) {
        j = m.first;
        zbase = root(rat(1, 3));
        const auto &t = m.opt;
        I r = rat(t.r, 1000000), b = rat(t.blend, 1000000), q = rat(t.tau, 1000000000),
          s = rat(t.excess, 1000000);
        reserved = rat(t.eps, 1000000000);
        I w2 = r * r;
        for (auto x : t.center)
            w2 += x * x;
        I limit = (b * s + (I(1) - b) * rat(1, 10) - m.s0) * 2 + over(b * w2, 2);
        price = q;
        I base = m.energy + I::from(u.shift) + I::from(v0.shift) + q * limit - over(q * q, 3);
        for (int l = 0; l < 6; l++)
            base += m.offset[l] * t.slope[l];
        for (int i = 0; i < D; i++) {
            I p = I::from(add(h[i][j], h[i][j + B])) * zbase * q;
            for (int l = 0; l < 6; l++)
                p += I::from(h[i][2 * B + l]) * m.offset[l];
            v[i] = p;
        }
        I g = (v[j] + v[j + B]) * zbase;
        I a = g * q;
        for (int k = 0; k < 6; k++)
            a += m.offset[k] * v[2 * B + k];
        I n;
        for (int k = 0; k < 4; k++) {
            I v0k = t.slope[k + 2] + v[D - 4 + k] + b * q * t.center[k + 2];
            n += v0k * v0k;
            coeff[k] = I::from(add(h[j][D - 4 + k], h[j + B][D - 4 + k])) * zbase +
                       b * t.center[k + 2];
        }
        energy = base + over(a, 2) + root(I::from(n.hi)) * r + over(r * r * I::from(curve), 2);
        mass_bound = limit + g - over(q * 2, 3);
        extra = over(I::from(add(add(h[j][j], h[j + B][j + B]), 2 * h[j][j + B])) - I(2), 3);
        for (int i = 0; i < C; i++) {
            f[0][direct(0, i)] = u.tail[i];
            f[1][direct(1, i)] = v0.tail[i];
        }
        for (auto &x : f) {
            I bias, linear, tilt;
            array<I, D> q{};
            for (int i = 0; i < D; i++) {
                I m;
                for (int k = 0; k < D; k++)
                    m += I::from(abs(h[i][k])) * I::from(x[k]);
                if (i == j || i == j + B)
                    tilt += m * zbase;
                if (i >= D - 4)
                    linear += m * m;
                bias += abs0(v[i]) * I::from(x[i]);
                q[i] = m;
            }
            eb = max(eb, tilt.hi);
            e0 = max(e0, (bias + root(I::from(linear.hi)) * r).hi);
            for (auto &y : f) {
                I e;
                for (int k = 0; k < D; k++)
                    e += q[k] * I::from(y[k]);
                eq = max(eq, over(e, 2).hi);
            }
        }
    }
    void control(const Local &u, Row &o, const L *t, int i, I rad) const {
        auto get = [&](int k) { return I::within(t[k], 1); };
        I tau = I::from(o.t << (SHIFT - 19));
        I b = (get(j) + get(j + B)) * zbase;
        // The linear term uses the six original moment offsets.
        I q;
        for (int k = 0; k < 4; k++) {
            I a = get(D - 4 + k) - tau * coeff[k];
            q += a * a;
        }
        I spare = I::from(add(u.cost[i], -u.miss)) - reserved - I::from(e0) + b * price -
                  root(I::from(q.hi)) * rad - tau * mass_bound;
        for (int k = 0; k < 6; k++)
            spare += get(2 * B + k) * off[k];
        I beta = b - I::from(eb) - over(extra * tau, 2);
        demand(beta.absmax() <= 64 * ONE, "price slope");
        o.b = beta.lo >> (SHIFT - 24);
        o.mass = (u.area[i] + (1LL << (SHIFT - UNIT)) - 1) >> (SHIFT - UNIT);
        o.left = Wide(spare.lo) * (1LL << (UNIT + BILL - SHIFT));
        L err = 0;
        for (auto &w : f) {
            Wide e = 0;
            for (int j = 0; j < D; j++) {
                demand(w[j] >= 0 && w[j] < 32 * ONE, "spectral remainder");
                e += Wide(w[j]) * (abs(t[j]) + 1);
            }
            err = max(err, fit((e + ONE - 1) >> SHIFT));
        }
        o.corr = (add(add(err, eq), (1LL << (SHIFT - BILL)) - 1)) >> (SHIFT - BILL);
    }
    array<I, 6> off{};
};
struct Panel {
    int n;
    Array<int> y, g;
    L y1 = 0, g1 = 0;
    explicit Panel(int m) : n(m), y(2 * n, C), g(2 * n, 2 * C) {}
    void load(const Matrix &h, const Majorant &z, const Local &u, int side, Row *row, I rad) {
        for (int i = 0; i < n; i++) {
            int ix = i + n * side;
            // Each sum has modulus <= 84 * 2^116 < 2^123.
            array<__uint128_t, D> p{};
            array<L, D> t{};
            L s = 0;
            for (int k = 0; k < C; k++) {
                L a = u.Y[i][k];
                if (side == 1 && (k == B + 2 || k == B + 3))
                    a = -a;
                demand(abs(a) <= 64 * ONE, "control height");
                y[ix][k] = int((a + (1LL << (SHIFT - 22))) >> (SHIFT - 21));
                s = add(s, abs(a));
                const auto *w = h[direct(side, k)];
                for (int j = 0; j < D; j++)
                    p[j] += static_cast<__uint128_t>(Wide(a) * w[j]);
            }
            y1 = max(y1, s);
            for (int j = 0; j < D; j++) {
                t[j] = fit(static_cast<Wide>(p[j]) >> SHIFT);
                demand(abs(t[j]) <= 64 * ONE, "metric product");
            }
            for (int j = 0; j < 2; j++) {
                L sum = 0;
                for (int k = 0; k < C; k++) {
                    L a = t[direct(j, k)];
                    g[ix][j * C + k] = int((a + (1LL << (SHIFT - 23))) >> (SHIFT - 22));
                    sum = add(sum, abs(a));
                }
                g1 = max(g1, sum);
            }
            z.control(u, row[ix], t.data(), i, rad);
        }
    }
    L tolerance() const {
        I a = I::from(1LL << (SHIFT - 22)), b = I::from(1LL << (SHIFT - 23)), e = I::from(1);
        I w = I::from(y1) * (b + e) + a * (I::from(g1) + b * C);
        return add(w.hi, (1LL << (SHIFT - BILL)) - 1) >> (SHIFT - BILL);
    }
    void pairs(vector<Row> &w) const {
        L delta = tolerance();
        L mass = 0;
        for (auto &r : w)
            mass = add(mass, r.mass);
        demand(mass <= 8 * (1LL << UNIT), "aggregate mass");
        for (int i = 0; i < 2 * n; i++) {
            Row &a = w[i];
            for (int side = 0; side < 2; side++) {
                // The coordinates use scales 2^22 and 2^21. Bounds of 64
                // on their magnitudes give a signed dot product below 2^62.
                const int *x = g[i] + side * C;
                for (int j = side * n; j < (side + 1) * n && j <= i; j++) {
                    Row &b = w[j];
                    auto *v = y[j];
                    uint64_t bits = 0;
                    for (int k = 0; k < C; k++)
                        bits += static_cast<uint64_t>(L(x[k]) * v[k]);
                    L d = static_cast<L>(bits); // C++20, |d| < 2^62
                    L high = ((d + (1LL << 21) - 1) >> 21) + delta;
                    L m = a.weight + b.weight;
                    auto bill = [&](Row &u, Row &v) {
                        L debit = u.corr - ((v.b * u.t) >> (19 + 24 - BILL));
                        Wide q = Wide(high) * v.weight + Wide(debit) * m;
                        if (q > 0)
                            u.left -= Wide(v.mass) * ((q + m - 1) / m);
                    };
                    bill(a, b);
                    if (i != j)
                        bill(b, a);
                }
            }
        }
    }
};
inline pair<L, double> check(istream &in) {
    Moment m;
    m.read(in);
    const auto &o = m.opt;
    int n = o.p * o.n;
    vector<Row> w(2 * n);
    for (auto &z : w) {
        uint32_t v;
        demand(bool(in >> v), "price vector");
        z.load(v);
    }
    in >> ws;
    demand(in.eof(), "extra input");
    Inversion h;
    h.run(m);
    Matrix e = unfold(h);
    Arc a(o.k);
    Lattice g(o);
    Local u(n), v(n);
    u.apply(m, 0, g, a);
    v.apply(m, 1, g, a);
    Majorant z;
    for (int k = 0; k < 6; k++)
        z.off[k] = m.offset[k];
    z.build(m, e, u, v, h.curvature);
    Panel p(n);
    I r = rat(o.r, 1000000);
    p.load(e, z, u, 0, w.data(), r);
    p.load(e, z, v, 1, w.data(), r);
    p.pairs(w);
    // Sum any row excess with the full possible mass of its vertex.
    Wide def = 0, least = w[0].left;
    for (auto &x : w)
        if (x.left < 0)
            def -= x.left * x.mass;
    for (auto &x : w)
        least = min(least, x.left);
    int b = 2 * UNIT + BILL - SHIFT;
    L val = add(z.energy.hi, fit((def + (Wide(1) << b) - 1) >> b));
    return {val, ldexp(double(least), -UNIT - BILL)};
}
} // namespace audit
