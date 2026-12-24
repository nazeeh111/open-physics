// A positive product partition and rigorous bounds for harmonics between anchors.
#pragma once
#include "inverse.hpp"
namespace iris {
struct Filter {
    int n, l, K;
    vector<I> weight;
    Matrix<C> z;
    Filter(int n, int l, bool midpoint) : n(n), l(l), K(n - l), weight(K), z(K, n) {
        vector<Z> a(K);
        vector<C> table(2 * n);
        const I pi = pi0();
        for (int j = 0; j < K; j++) {
            double u = sin(pi.x * (j + 1) / (K + 1));
            insist(u >= 0. && u <= 1., "filter seed");
            a[j] = Z(u * 1000000 + .5);
        }
        Z norm = inner_product(a.begin(), a.end(), a.begin(), Z(0));
        for (int i = 0; i < K; i++)
            weight[i] = exact(inner_product(a.begin() + i, a.end(), a.begin(), Z(0)), norm);
        for (int j = 0; j < 2 * n; j++) {
            int u = j > n ? j - 2 * n : j;
            table[j] = unit((pi * u) / n);
        }
        for (int l = 0; l < K; l++)
            for (int j = 0; j < n; j++)
                z[l][j] = table[(l * (2 * j + midpoint)) % (2 * n)];
    }
};
struct Grid {
    const Config &c;
    Filter a, b;
    Matrix<C> x, t;
    explicit Grid(const Config &cfg)
        : c(cfg), a(2 * cfg.p, cfg.L, false), b(cfg.n, cfg.J, true), x(c.L + 1, c.p),
          t(c.J + 1, c.n) {
        for (int k = 0; k <= c.L; k++)
            for (int j = 0; j < c.p; j++)
                x[k][j] = a.z[k][j] * (I(k ? 2 : 1) / a.weight[k]);
        for (int k = 0; k <= c.J; k++)
            for (int j = 0; j < c.n; j++)
                t[k][j] = b.z[k][j] * (I(k ? 2 : 1) / b.weight[k]);
    }
    void caps(const Party &q, double *out) const {
        vector<C> mean(c.p), sw(c.n), rot(c.n);
        for (int i = 0; i < c.p; i++) {
            C y;
            for (int k = 1 - a.K; k < a.K; k++) {
                C v = (k < 0 ? a.z[-k][i].star() : a.z[k][i]);
                y += q.a(2, k) * v * a.weight[abs(k)];
            }
            mean[i] = y;
        }
        for (int j = 0; j < c.n; j++)
            for (int k = 1 - b.K; k < b.K; k++) {
                C w = (k < 0 ? b.z[-k][j].star() : b.z[k][j]) * b.weight[abs(k)];
                sw[j] += w * (I(2) / (1 - 4 * k * k));
                rot[j] += w * (I(2) / (1 - 4 * (k - 1) * (k - 1)));
            }
        for (int i = 0; i < c.p; i++)
            for (int j = 0; j < c.n; j++) {
                I s = sw[j].r;
                I a = s * (s + (mean[i] * rot[j]).r) * .5;
                out[i * c.n + j] = up(root_up(a.hi()) / (c.p * c.n));
            }
    }
    // Each retained coefficient is divided by the two nonzero tapers.
    // The missing frequencies are charged by their absolute sum.
    // f_{-a,-b}=conj f_{a,b} and f_{a,-b}=(-1)^a f_{a,b}.
    // A single absolute error includes the truncated modes and evaluation of the controls.
    double apply(const Matrix<C> &f, double *out, int stride, int col) const {
        int w = min(c.L, f.w - 1), h = min(c.J, f.h - 1);
        I e;
        for (int j = 0; j < f.h; j++) {
            int m = j > h ? 0 : w + 1;
            for (int k = m; k < f.w; k++)
                e += I(f[j][k].eu()) * ((k ? 2 : 1) * (j ? 2 : 1));
        }
        Matrix<I> rad(c.p, c.n);
        vector<I> even(c.p), odd(c.p);
        for (int b = 0; b <= h; b++) {
            fill(even.begin(), even.end(), I());
            fill(odd.begin(), odd.end(), I());
            for (int a = 0; a <= w; a++) {
                if ((a & 1) && !b)
                    continue;
                const C z = f[b][a];
                auto *r = x[a];
                if (z.zero())
                    continue;
                if (a & 1) {
                    for (int j = 0; j < c.p; j++)
                        odd[j] += z.i * r[j].r + z.r * r[j].i;
                } else {
                    for (int j = 0; j < c.p; j++)
                        even[j] += z.r * r[j].r - z.i * r[j].i;
                }
            }
            auto *y = t[b];
            for (int i = 0; i < c.p; i++) {
                const I ev = even[i], od = odd[i];
                for (int j = 0; j < c.n; j++)
                    rad[i][j] += ev * y[j].r - od * y[j].i;
            }
        }
        double worst = 0.;
        for (int i = 0; i < c.p * c.n; i++) {
            out[size_t(i) * stride + col] = rad.a[i].x;
            worst = max(worst, rad.a[i].e);
        }
        return (e + worst).hi();
    }
};
inline Poly cos_power(int k) {
    Poly p(k);
    for (int i = 0; i <= k; i++)
        p[k - 2 * i] = C(exact(binom(k, i), Z(1) << k));
    return p;
}
inline Poly combine(const Poly &p, I a, const Poly &q, I b) {
    Poly r(max(p.d, q.d));
    for (int j = -r.d; j <= r.d; j++)
        r[j] = p.at(j) * a + q.at(j) * b;
    return r;
}
struct Primitive {
    vector<I> below;
    array<Poly, 3> factors;
    explicit Primitive(int k) : below(max(k, 5) + 1) {
        // q=cos^(2k+1). below[b] is twice the sum of the even-quotient cutoff tail.
        Poly q = cos_power(2 * k + 1);
        for (int b = 0; b <= k; b++)
            for (int j = 2 * b + 1; j <= q.d; j += 2)
                below[b] += q[j].r * 2;
        Poly a0 = cos_power(0), a1(0), u(1);
        u[1] = C(0, -.5);
        u[-1] = C(0, .5);
        for (int i = 1; i <= k; i++)
            a0 = combine(cos_power(2 * i), I(1) / (2 * i + 1), a0, I(2 * i) / (2 * i + 1));
        auto a2 = combine(a0, I(1) / (2 * k + 3), cos_power(2 * k + 2), I(-1) / (2 * k + 3));
        for (int i = 0; i <= k; i++)
            a1 = combine(a1, 1, cos_power(2 * i), I(-1) / (2 * k + 2));
        Poly h = combine(cos_power(2 * k), .5, cos_power(2 * k + 2), .5);
        factors[0] = product(h, a0);
        factors[1] = product(product(q, u), a1);
        factors[2] = product(h, a2);
    }
};
struct Image {
    Dbl Y;
    vector<double> cost, mass;
    array<double, A> tail{};
    double cost_err = 0., offset = 0.;
    explicit Image(const Config &cfg) : Y(cfg.p * cfg.n, A), cost(Y.h), mass(Y.h) {}
    void generate(const Party &p, const Grid &g, const Primitive &z) {
        auto &c = g.c;
        g.caps(p, mass.data());
        int w = max(11, p.lambda.d) + c.cut + 1;
        int h = 2 * c.k + 3;
        int d = max(c.k, 5);
        Matrix<C> raw(h, w);
        vector<C> zero(w);
        I aerr, berr;
        for (int i = 0; i < A; i++) {
            const Mode &m = p.u[i];
            int order = max(m.l, 1);
            Matrix<C> v(d + 1, c.cut + m.m + 1);
            I norm;
            for (int j = 1; j <= order; j += 2)
                norm += I(m.radial[j].eu()) * (I(p.a.P[j].residual) * 2);
            aerr += norm * p.field[i].mag();
            I qerr = norm * (2 * (2 * d + 1));
            berr += qerr * p.field[i].mag();
            for (int a = 0; a < v.w; a++) {
                array<C, 6> u;
                C sum;
                for (int j = 1; j <= order; j += 2) {
                    C t = p.a(j, a - m.m, false) * m.ang(1);
                    if (m.m)
                        t += p.a(j, a + m.m, false) * m.ang(-1);
                    u[j / 2] = t * m.radial[j];
                    sum += u[j / 2];
                }
                if (a & 1)
                    zero[a] += sum * (p.field[i] * 2);
                C r;
                for (int b = d; b >= 0; b--) {
                    if (b <= order / 2)
                        r += u[b];
                    if ((a & 1) && !b)
                        continue;
                    C t = (a & 1) ? r - sum * z.below[b] : r;
                    v[b][a] = t.times_i() * I(2);
                    raw[b][a] += v[b][a] * p.field[i];
                }
            }
            tail[i] = (qerr + g.apply(v, Y.a.data(), A, i)).hi();
        }
        I e;
        for (const auto &q : zero)
            e += (q.r * q.r + q.i * q.i) * 2.;
        I bound = I(root_up(e.hi())) + aerr;
        offset = (bound * bound / (c.sig * 2)).hi();
        // sqrt(1-h^2) is positive since |alpha|<1.5.
        // |r| <= r_h - u h sign(v) + u^2 h^2/r_h.
        // Here the estimate for 1/r_h only uses the norm of the tilt.
        I amin = I(1) - I(.5) * I(p.a.bound) * p.a.bound;
        double inv = 0.;
        if (amin.lo() >= .5)
            inv = (I(1) / amin).hi();
        else {
            I t = p.a(1, 0, false).r;
            for (int j = 2; j <= c.cut; j += 2)
                t -= I(p.a(1, j, false).eu()) * 2.;
            t -= p.a.P[1].residual;
            insist(t.lo() > .1, "latitude projection");
            inv = (I(1) / t).hi();
        }
        for (int k = 0; k < 3; k++) {
            Poly y(c.cut);
            for (int a = -c.cut; a <= c.cut; a++)
                if ((a - k) % 2 == 0) {
                    if (k == 0)
                        y[a] = p.a(1, a, false);
                    if (k == 1)
                        y[a] = p.a(1, a, false).times_i() * I(-1);
                    if (k == 2)
                        y[a] = (C(a == 0 ? I(1) : I(0)) - p.a(2, a, false)) * I(inv * .5);
                }
            auto u = product(y, p.lambda);
            for (int b = 0; b < h; b++)
                for (int a = 0; a <= u.d; a++)
                    raw[b][a] -= u[a] * z.factors[k].at(2 * b);
            I e0 = k == 2 ? I(p.a.P[2].residual) * I(inv * .5) : I(p.a.P[1].residual);
            berr += l1(p.lambda) * l1(z.factors[k]) * e0;
        }
        cost_err = (berr + g.apply(raw, cost.data(), 1, 0)).hi();
    }
};
} // namespace iris
