// Order-by-order real Fourier modes. Two channels: sum and difference.
#pragma once
#include "waves.hpp"
namespace audit {
inline L choose(int n, int k) {
    L z = 1;
    for (int i = 1; i <= k; i++)
        z = fit(Wide(z) * (n + 1 - i) / i);
    return z;
}
inline Fourier associated(int l, int m) {
    // Laurent coefficients of 4^l P_l^m(sin theta) have common phase i^(l-m).
    // The recurrence climbs the diagonal to m and then keeps the order fixed.
    using Vec = array<L, 23>;
    Vec H{}, G{};
    H[11] = 1;
    L df = 1;
    for (int i = 1; i <= l; i++) {
        bool diag = i <= m;
        Vec T{};
        for (int k = -i; k <= i; k += 2) {
            L a = k == -i ? 0 : H[k - 1 + 11], b = k == i ? 0 : H[k + 1 + 11];
            Wide num = diag ? -Wide(4 * i - 2) * (a + b)
                            : Wide(4 * i - 2) * (b - a) + Wide(16 * (i + m - 1)) * G[k + 11];
            int d = diag ? 1 : i - m;
            demand(num % d == 0, "Laurent divisibility");
            T[k + 11] = fit(num / d);
        }
        if (diag)
            df *= 2 * i - 1;
        G = diag ? Vec{} : H;
        H = T;
    }
    L v = (2 * l + 1) * (m ? 2 : 1) * choose(2 * m, m),
      w = (1LL << (2 * m)) * choose(l + m, 2 * m);
    L scale = (1LL << (2 * l)) * df;
    while (v < w) {
        v *= 4;
        scale *= 2;
    }
    I s = root(rat(v, w));
    Fourier h(l);
    for (int k = -l; k <= l; k += 2)
        h[k] = Z(rat(H[k + 11], scale) * s).phase(l - m);
    return h;
}
struct Mode {
    int l, m;
    int order;
    bool imag;
    Fourier t;
    I lamp;
    Mode(int l, int m, bool s) : l(l), m(m), order(l ? l : 1), imag(s), t(order) {
        if (!l)
            t[1] = t[-1] = Z(rat(1, 2));
        else
            t = associated(l, m);
        const L ib[6] = {100000000, -67987023, 49052272, -25632610, 9223060, -1777802};
        if (l)
            lamp = rat(ib[l / 2], 100000000);
    }
    // Coefficients of the angular trigonometric factor for harmonics +m and -m.
    Z q(int direction) const {
        if (m == 0)
            return Z(I(direction > 0 ? 1 : 0));
        return Z(rat(1, 2)).phase(imag ? -direction : 0);
    }
    I mean(const Wave &w) const {
        auto integral = [&](int a, int b) {
            return over(w.integral(a - 1, b) + w.integral(a + 1, b), 2);
        };
        // Only m = 0, odd l uses this pole term. For i = 0 the
        // primitive pi/2 multiplies a purely imaginary t(+1) or t(-1)
        // and disappears on taking the real part.
        auto at_pole = [](int i) {
            if (!i)
                return Z();
            return over((Z(I(1)).phase(i) - Z(I(1))).phase(i > 0 ? -1 : 1), abs(i));
        };
        I out;
        for (int i = -order; i <= order; i += 2) {
            Z z;
            for (int j : {1, -1})
                z += q(j) * integral(i, -j * m);
            if (l && !m)
                z -= over(at_pole(i - 1) + at_pole(i + 1), 2);
            out += (t(i) * z).a;
        }
        return l ? -out : out;
    }
};
struct Moment {
    vector<Mode> modes;
    Wave wave[2];
    I energy, s0;
    I offset[6];
    array<I, C> coeff[2];
    int first = -1;
    Options opt;
    array<int, 2> index_[2][C];
    void read(istream &in) {
        opt.parse(in);
        for (auto &w : wave)
            w.parse(in, opt);
        for (int m = 11; m >= 0; --m) {
            for (int l = 11; l >= m; l -= 2) {
                if (m)
                    modes.emplace_back(l, m, true);
                if (!m && l == 1)
                    first = int(modes.size());
                modes.emplace_back(l, m, false);
            }
        }
        demand(modes.size() == B && first == B - 1, "mode count");
        for (int m : {1, 3, 5})
            for (int i = 0; i <= 1; i++)
                modes.emplace_back(0, m, i != 0);
        for (int i = 0; i < C; i++) {
            const Mode &r = modes[i];
            I a = r.mean(wave[0]), b = r.mean(wave[1]);
            if (i < B) {
                coeff[0][i] = b * r.lamp;
                coeff[1][i] = a * r.lamp;
                energy += a * coeff[0][i];
            } else {
                int s = r.m == 3 ? -1 : 1;
                coeff[0][i] = opt.slope[i - B];
                coeff[1][i] = opt.slope[i - B] * s;
                offset[i - B] = opt.center[i - B] - a - b * s;
            }
            for (int h = 0; h < 2; ++h) {
                index_[h][i][0] = i < B ? i : B + i;
                index_[h][i][1] = i < B ? B + i : -1;
            }
        }
        for (auto &w : wave)
            s0 += over(I(1) - w.value(2, 0).a, 8);
    }
    int mult(int h, int i, int ch) const {
        if (!h)
            return 1;
        if (i >= B)
            return modes[i].m == 3 ? -1 : 1;
        return ch ? -1 : 1;
    }
    Table form() const {
        Table S(D, D);
        for (int i = 0; i < B; i++) {
            I k = modes[i].lamp;
            I inv = reciprocal(k.lo > 0 ? k : -k) * (k.lo > 0 ? 2 : -2);
            S[i][i] = inv;
            S[B + i][B + i] = -inv;
        }
        for (int h = 0; h <= 1; h++) {
            Spectrum u(23, 45);
            const auto &w = wave[h];
            for (int j = -22; j <= 22; j += 2)
                for (int i = -22; i <= 22; i++) {
                    Z z;
                    for (int k = -w.recip.r; k <= w.recip.r; k += 2)
                        z += w.value(j, i - k) * w.recip(k);
                    u[(j + 22) / 2][i + 22] = z;
                }
            for (int i = 0; i < C; i++)
                for (int j = 0; j <= i; j++) {
                    const Mode &a = modes[i], &b = modes[j];
                    auto r = convolve(a.t, b.t);
                    I x;
                    for (int s : {1, -1})
                        for (int t : {1, -1}) {
                            Z factor = a.q(s) * b.q(t);
                            if (factor.empty())
                                continue;
                            Z y;
                            for (int k = -r.r; k <= r.r; k += 2)
                                y += r(k) * u[(k + 22) / 2][22 - s * a.m - t * b.m];
                            x += (factor * y).a;
                        }
                    for (int s = 0; s < (i < B ? 2 : 1); s++)
                        for (int t = 0; t < (j < B ? 2 : 1); t++) {
                            int a = index_[h][i][s], b = index_[h][j][t];
                            if (i == j && a < b)
                                continue;
                            S[a][b] -= x * (mult(h, i, s) * mult(h, j, t));
                            S[b][a] = S[a][b];
                        }
                }
        }
        return S;
    }
};
} // namespace audit
