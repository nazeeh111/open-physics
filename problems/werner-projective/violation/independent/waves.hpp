// Angular enclosure by the trapezoid rule on a complex strip and a dyadic FFT.
#pragma once
#include "dyadic.hpp"
namespace audit {
constexpr int B = 78, C = 84, D = 162;
struct Options {
    int p, n, l, j, k, na, nl, ng, hint;
    L x, y, z, r, excess, blend, eps, tau;
    array<I, 6> slope{}, center{};
    void parse(istream &in) {
        demand(bool(in >> p >> n >> l >> j >> k >> na >> nl >> ng >> hint), "lattice");
        demand(p >= 16 && p <= 240 && n >= 16 && n <= 104 && l >= 11 && l < p && j >= 5 &&
                   j <= (n - 1) / 2 && 3 <= k && k <= 12,
               "lattice limits");
        demand(na >= 1 && na <= 80 && nl >= 1 && nl <= 96 && ng >= 1 && ng <= 120,
               "angular degrees");
        demand(bool(in >> x >> y >> z >> r >> excess >> blend >> eps >> tau), "chart");
        demand(x >= 0 && x <= 700000000 && y >= 0 && y <= 700000000 && z >= -700000000 &&
                   z <= 700000000,
               "amplitudes");
        demand(r > 0 && r <= 120000 && excess >= 0 && excess <= 30000 && blend >= 0 &&
                   blend <= 1000000 && eps >= 1 && eps <= 70000000 && tau >= 0 &&
                   tau <= 500000000,
               "constraints");
        center[2] = rat(x, 1000000000);
        center[4] = rat(y, 1000000000);
        center[5] = rat(z, 1000000000);
        for (I &x : slope) {
            L v;
            demand(bool(in >> v) && v >= -(1LL << 46) && v <= 1LL << 46, "slope");
            x = I::from(64 * v);
        }
    }
};
struct Fourier {
    int r = 0;
    vector<Z> v;
    explicit Fourier(int m = 0) : r(m), v(2 * m + 1) {}
    Z &operator[](int k) { return v[r + k]; }
    Z operator()(int k) const { return abs(k) > r ? Z() : v[r + k]; }
    void load(istream &in, bool odd) {
        for (int k = odd; k <= r; k += 2) {
            L a, b;
            constexpr L cap = 1LL << 49;
            demand(bool(in >> a >> b) && a >= -cap && a <= cap && b >= -cap && b <= cap &&
                       (k || !b),
                   "spectrum");
            (*this)[k] = Z(I::from(a * 64), I::from(b * 64));
            (*this)[-k] = (*this)[k].bar();
        }
    }
    L size() const {
        L v0 = 0;
        for (auto &a : v)
            v0 = add(v0, a.l1());
        return v0;
    }
};
inline Fourier convolve(const Fourier &x, const Fourier &y) {
    Fourier z(x.r + y.r);
    for (int i = -x.r; i <= x.r; i++)
        if (!x(i).empty())
            for (int j = -y.r; j <= y.r; j++)
                if (!y(j).empty())
                    z[i + j] += x(i) * y(j);
    return z;
}
struct Strip {
    int M, N;
    Strip(const Fourier &alpha, int width) {
        // For imaginary displacement log((d+1)/d), enclose |Im alpha| by L1 weighted by
        // (w^j-w^-j).
        M = 10000;
        N = 10000;
        for (int d : {8, 16}) {
            const int q = d == 8 ? 6 : 12;
            const L scale = 1LL << 28;
            L hi = scale, lo = scale;
            Wide t = 0;
            for (int j = 1; j <= alpha.r; j++) {
                hi = fit((Wide(hi) * (d + 1) + d - 1) / d);
                lo = fit(Wide(lo) * d / (d + 1));
                t += Wide(hi - lo) * alpha(j).l1();
            }
            Wide base = Wide(ONE) * scale;
            if (t > base * 6)
                continue;
            // exp(11 A) <= 2^(33 A/2). For j>11 the bound doubles in
            // the exponent. Only the lower phases need a uniform series.
            int h = int((t * 33 + base * 2 - 1) / (base * 2));
            int k = q * (h + 64), n = 1;
            while (n < max(2 * k, q * (2 * h + 64) + width))
                n *= 2;
            if (n < N || (n == N && k < M)) {
                N = n;
                M = k;
            }
        }
        demand(N <= 4096 && M <= 2048, "analytic strip");
    }
};
inline void transform(vector<Pair> &x, const vector<Pair> &f) {
    int n = int(x.size());
    for (int j = 1, i = 0; j < n; j++) {
        int k = n >> 1;
        while (i & k) {
            i ^= k;
            k >>= 1;
        }
        i ^= k;
        if (i > j)
            swap(x[i], x[j]);
    }
    for (int span = 2; span <= n; span *= 2) {
        for (int i = 0; i < n; i += span)
            for (int j = 0; j < span / 2; j++) {
                Pair p = x[i + j], q = times(x[i + j + span / 2], f[j * (n / span)].bar());
                x[i + j] = {add(p.r, q.r) >> 1, add(p.t, q.t) >> 1};
                x[i + j + span / 2] = {add(p.r, -q.r) >> 1, add(p.t, -q.t) >> 1};
            }
    }
}
struct Wave {
    Fourier alpha, lambda, recip;
    vector<Fourier> signal;
    int M = 0, N = 0;
    I padding;
    void parse(istream &in, const Options &o) {
        alpha = Fourier(2 * o.na - 1);
        alpha.load(in, true);
        lambda = Fourier(2 * o.nl);
        lambda.load(in, false);
        recip = Fourier(2 * o.ng);
        recip.load(in, false);
        demand(alpha.size() < 3 * ONE / 2 && lambda[0].a.lo > 0, "tilt and slope");
        auto prod = convolve(lambda, recip);
        L low = prod[0].a.lo;
        for (int i = 1; i <= prod.r; i++)
            low = add(low, -add(prod[i].l1(), prod[-i].l1()));
        demand(low > ONE / 2, "lower product");
        I inv_scale = reciprocal(I::from(low));
        for (Z &w : recip.v)
            w = w * inv_scale;
        const int K = recip.r + 22;
        Strip fit0(alpha, K);
        M = fit0.M;
        N = fit0.N;
        vector<Pair> e(N), samples(N), work(N, Pair{TURN, 0});
        for (int j = 0; j < N; j++)
            e[j] = omega(j, N);
        for (int i = 0; i < N; i++) {
            Wide w = 0;
            for (int j = 1; j <= alpha.r; j += 2) {
                auto &t = e[(i * j) % N];
                w += 2 * (Wide(t.r) * alpha[j].a.lo - Wide(t.t) * alpha[j].b.lo);
            }
            L a = rounded(w, ONE);
            demand(abs(a) <= 3 * TURN / 2, "tilt grid");
            samples[i] = exp0(a);
        }
        signal.clear();
        signal.reserve(23);
        signal.emplace_back(0);
        signal[0][0] = Z(I(1));
        for (int j = 1; j <= 22; j++) {
            for (int k = 0; k < N; k++)
                work[k] = times(work[k], samples[k]);
            if (j > 12 && j % 2 == 1) {
                signal.emplace_back(0);
                continue;
            }
            vector<Pair> a = work;
            transform(a, e);
            int span = j < 12 ? M - 1 : K;
            // Ten units at 2^-52 exceed the combined FFT and alias error.
            signal.emplace_back(span);
            Fourier &r = signal.back();
            for (int m = -span; m <= span; m++)
                r[m] = a[(m + N) % N].enclose(10);
        }
        // For the fields through order eleven the omitted Fourier series has l1 norm < 2^-58.
        padding = I::from(1);
    }
    Z value(int j, int k) const {
        int m = abs(j);
        demand(m <= 22 && (m <= 12 || !(m & 1)), "unavailable wave");
        return j >= 0 ? signal[m](k) : signal[m](-k).bar();
    }
    Z integral(int j, int k) const {
        if (!j)
            return alpha(k);
        Z a = value(j, k);
        if (!k)
            a.a -= I(1);
        return over(a.phase(j > 0 ? -1 : 1), abs(j));
    }
};
} // namespace audit
