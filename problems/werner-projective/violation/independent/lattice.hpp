// Independent radial identities and exact lattice arithmetic.
#pragma once
#include "solve.hpp"
namespace audit {
inline Fourier unity() {
    Fourier p;
    p[0] = Z(I(1));
    return p;
}
inline Fourier trig(bool sine) {
    Fourier p(1);
    p[1] = Z(rat(1, 2)).phase(sine ? -1 : 0);
    p[-1] = p[1].bar();
    return p;
}
inline Fourier power(const Fourier &x, int k) {
    auto t = unity();
    for (int j = 0; j < k; j++)
        t = convolve(t, x);
    return t;
}
inline void increase(Fourier &x, const Fourier &y, I alpha) {
    demand(x.r >= y.r, "polynomial degree");
    for (int k = -y.r; k <= y.r; k++)
        x[k] += y(k) * alpha;
}
struct Arc {
    array<Fourier, 3> fr;
    vector<I> coeff;
    int h;
    explicit Arc(int k) : h(max(5, k)) {
        const Fourier v = trig(false), u = trig(true);
        Fourier j(2 * k), f = power(v, 2 * k), a = convolve(v, f);
        for (int i = 0; i < k; i++)
            increase(j, power(v, 2 * i), I(1));
        Fourier t = convolve(convolve(j, u), v); // (cos t-q)/sin t
        for (int i = -h; i <= h; i++)
            coeff.push_back(t(2 * i).b);
        Fourier r(2 * k + 2);
        increase(r, f, rat(1, 2));
        increase(r, power(v, 2 * k + 2), rat(1, 2));
        for (int i = 0; i < 3; i++) {
            Fourier s(2 * k + i);
            for (int b = 0; b <= k; b++) {
                I m = rat(choose(k, b), 2 * b + i + 1);
                increase(s, power(u, 2 * b + i), ((b + i) % 2) ? -m : m);
            }
            fr[i] = convolve(i == 1 ? a : r, s);
        }
    }
};
struct Kernel {
    vector<I> rho;
    int size;
    explicit Kernel(int n) : size(n) {
        vector<L> t(n);
        L sq = 0;
        for (int k = 0; k < n; k++) {
            auto w = omega(k + 1, 2 * (n + 1));
            t[k] = rounded(Wide(1000000) * w.t, TURN);
            demand(0 < t[k] && t[k] <= 1000000, "weight");
            sq += t[k] * t[k];
        }
        for (int k = 0; k < n; k++) {
            L q = 0;
            for (int j = k; j < n; j++)
                q += t[j] * t[j - k];
            rho.push_back(rat(q, sq));
        }
    }
};
inline L mid(I x) { return fit((Wide(x.lo) + x.hi) >> 1); }
inline L radius(I x) { return x.hi - mid(x); }
struct Lift {
    int n, d;
    vector<L> noise, bound;
    Matrix column;
    Lift(int N, int degree, const Kernel &q, bool half)
        : n(N), d(degree), noise(2 * degree + 1), bound(2 * degree + 1),
          column(N, 2 * degree + 1) {
        int m = half ? n : 2 * n;
        vector<Z> phase;
        for (int i = 0; i < 2 * m; i++)
            phase.push_back(root_of_unity(i, 2 * m));
        for (int j = 0; j < n; j++)
            for (int u = 0; u <= degree; u++) {
                auto p = phase[(u * (2 * j + half)) % (2 * m)] * reciprocal(q.rho[u]);
                auto add = [&](int k, I v) {
                    L a = mid(v);
                    column[j][k] = a;
                    noise[k] = max(noise[k], radius(v));
                    bound[k] = max(bound[k], abs(a));
                };
                if (!u)
                    add(0, p.a);
                else {
                    add(2 * u - 1, p.a);
                    add(2 * u, p.b);
                }
            }
    }
    // dot products of the integer centres, with a common bound on the radii
    vector<I> apply(const vector<I> &x) const {
        int u = int(x.size());
        demand(u <= 2 * d + 1, "transform extent");
        vector<L> base(u);
        Wide b = 0, absolute = 0;
        for (int j = 0; j < u; j++) {
            base[j] = mid(x[j]);
            demand(x[j].absmax() < 128 * ONE && bound[j] < 1800 * ONE && noise[j] < ONE,
                   "transform scale");
            b += Wide(noise[j]) * x[j].absmax() + Wide(bound[j]) * radius(x[j]);
            absolute += Wide(bound[j]) * abs(base[j]);
            demand(absolute < (Wide(1) << 125) && b < (Wide(1) << 125), "transform product");
        }
        vector<I> out(n);
        for (int j = 0; j < n; j++) {
            Wide z = 0;
            auto *v = column[j];
            for (int k = 0; k < u; k++)
                z += Wide(v[k]) * base[k];
            out[j] = I(fit((z - b) >> SHIFT), fit((z + b + ONE - 1) >> SHIFT));
        }
        return out;
    }
};
struct Lattice {
    const Options &o;
    Kernel phi, t;
    Lift a, b;
    explicit Lattice(const Options &x)
        : o(x), phi(2 * x.p - x.l), t(x.n - x.j), a(x.p, x.l, phi, false),
          b(x.n, x.j, t, true) {}
    // f is indexed by meridian frequency+degree and by nonnegative longitude frequency.
    L project(const Spectrum &f, L *out, int stride) const {
        int d = f.m / 2, kmax = min(d, o.j);
        L omit = 0;
        for (int k = -d; k <= d; k++) {
            int start = abs(k) > o.j ? 0 : o.l + 1;
            for (int r = start; r < f.n; r++) {
                L m = f[k + d][r].absup();
                omit = add(omit, r ? add(m, m) : m);
            }
        }
        Table g(o.p, 2 * kmax + 1);
        for (int k = 0; k <= kmax; k++) {
            int cut = min(o.l, f.n - 1);
            vector<I> x(2 * cut + 1), y(2 * cut + 1);
            x[0] = f[d + k][0].a;
            y[0] = f[d + k][0].b;
            for (int m = 1; m <= cut; m++) {
                auto p = f[d + k][m], q = f[d - k][m].bar();
                auto z = p + q, w = (p - q).phase(1);
                x[2 * m - 1] = z.a;
                x[2 * m] = w.a;
                y[2 * m - 1] = z.b;
                y[2 * m] = w.b;
            }
            auto v = a.apply(x);
            if (!k) {
                for (int l = 0; l < o.p; l++)
                    g[l][0] = v[l];
            } else {
                auto w = a.apply(y);
                for (int l = 0; l < o.p; l++) {
                    g[l][2 * k - 1] = v[l] * 2;
                    g[l][2 * k] = w[l] * (-2);
                }
            }
        }
        L err = 0;
        for (int l = 0; l < o.p; l++) {
            vector<I> v(g[l], g[l] + g.n);
            auto w = b.apply(v);
            for (int j = 0; j < o.n; j++) {
                out[(l * o.n + j) * stride] = mid(w[j]);
                err = max(err, radius(w[j]));
            }
        }
        return add(err, omit);
    }
    void masses(const Wave &w, L *dest) const {
        // The two nonzero Fourier factors in cos^2(theta) are integrated against sin(t).
        vector<Z> avg(o.p), even(o.n), mixed(o.n);
        for (int i = 0; i < o.p; i++) {
            Z z;
            for (int k = 1 - phi.size; k < phi.size; k++)
                z += w.value(2, k) * root_of_unity(i * k, 2 * o.p) * phi.rho[abs(k)];
            avg[i] = z + Z(I(-1, 1), I(-1, 1));
        }
        for (int j = 0; j < o.n; j++)
            for (int k = 1 - t.size; k < t.size; k++) {
                Z g = root_of_unity((2 * j + 1) * k, 2 * o.n) * t.rho[abs(k)];
                auto h = [](int b) { return b ? rat(-2, 4 * b * b - 1) : I(2); };
                even[j] += g * h(k);
                mixed[j] += g * h(k - 1);
            }
        for (int i = 0; i < o.p; i++)
            for (int j = 0; j < o.n; j++) {
                I s = even[j].a;
                I t = over(s * (s + (mixed[j] * avg[i]).a), 2);
                demand(t.hi > 0, "area");
                dest[i * o.n + j] = over(root(I::from(t.hi)), o.n * o.p).hi;
            }
    }
};
} // namespace audit
