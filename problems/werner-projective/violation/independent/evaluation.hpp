// Finite Fourier controls and their residuals.
#pragma once
#include "lattice.hpp"
namespace audit {
struct Local {
    Matrix Y;
    array<L, C> tail{};
    vector<L> cost, area;
    L shift = 0, miss = 0;
    explicit Local(int n) : Y(n, C), cost(n), area(n) {}
    void apply(const Moment &m, int s, const Lattice &grid, const Arc &arc) {
        const auto &o = m.opt;
        const auto &w = m.wave[s];
        int d = arc.h, jmax = 2 * o.k + 2;
        int amax = w.M + max(w.lambda.r, 11);
        Spectrum c(2 * jmax + 1, amax);
        vector<Z> at(amax);
        Fourier value(w.M - 1);
        L t0 = 0, t1 = 0;
        grid.masses(w, area.data());
        for (int z = 0; z < C; z++) {
            const auto &f = m.modes[z];
            I y = m.coeff[s][z];
            Spectrum l(2 * d + 1, w.M + f.m);
            L radial = 0;
            for (int j = -f.order; j <= f.order; j += 2)
                radial = add(radial, f.t(j).l1());
            // Omitted coefficients of each phase are bounded in total by one dyadic unit.
            L err = mul_up(w.padding.hi, radial);
            t0 = add(t0, mul_up(err, y.absmax()));
            L rem = err * (4 * d + 2);
            t1 = add(t1, mul_up(rem, y.absmax()));
            // Separate positive and negative meridian frequencies explicitly.
            // The central quotient uses cos(t), then Arc restores the cutoff.
            for (int a = 0; a < l.n; a++) {
                array<Z, 12> rr;
                Z boundary;
                for (int j = -f.order; j <= f.order; j += 2) {
                    Z u = f.q(1) * w.value(j, a - f.m) + f.q(-1) * w.value(j, a + f.m);
                    Z x = u * f.t(j);
                    rr[(j + 11) / 2] = x;
                    boundary += x;
                }
                at[a] += boundary * y;
                Z plus, minus;
                for (int b = d; b >= 0; b--) {
                    auto take = [&](int j, Z u) {
                        Z r = (boundary * arc.coeff[j + d] + u).phase(1);
                        l[j + d][a] = r;
                        c[j + jmax][a] += r * y;
                    };
                    if (b <= f.order / 2) {
                        plus += rr[6 + b];
                        minus += rr[5 - b];
                    }
                    if (!b)
                        take(0, plus - minus);
                    else {
                        take(b, plus * 2);
                        take(-b, minus * (-2));
                    }
                }
            }
            tail[z] = add(rem, grid.project(l, &Y[0][z], C));
        }
        // Bound the full L2 norm of the boundary residual.
        Wide sq = 0;
        for (int i = 0; i < amax; i++) {
            L n = at[i].absup();
            demand(n < ONE, "field at boundary");
            sq += Wide(n) * n * (i ? 2 : 1);
        }
        L W = add(isqrt1(sq), t0);
        L sig = rat(o.eps, 1000000000).lo;
        shift = fit((Wide(W) * W + 2 * sig - 1) / (2 * sig));
        I lim = I(1) - over(I::from(w.alpha.size()) * I::from(w.alpha.size()), 2);
        if (lim.lo < ONE / 2) {
            lim = w.value(1, 0).a;
            for (int a = 2; a < w.M; a += 2)
                lim -= I::from(w.value(1, a).absup()) * 2;
            lim -= w.padding;
        }
        I inv = reciprocal(I::from(lim.lo));
        for (int r = 0; r < 3; r++) {
            for (int k = 1 - w.M; k < w.M; k++) {
                Z a = w.value(1, k), b = w.value(-1, k);
                if (!r)
                    value[k] = over(a + b, 2);
                if (r == 1)
                    value[k] = over((a - b).phase(-1), 2);
                if (r == 2)
                    value[k] =
                        (over(Z(I(k == 0)), 2) - over(w.value(2, k) + w.value(-2, k), 4)) * inv;
            }
            auto phase = convolve(w.lambda, value);
            const auto &p = arc.fr[r];
            I er = w.padding;
            if (r == 2)
                er = over(er * inv, 2);
            t1 = add(t1, (er * I::from(w.lambda.size()) * I::from(p.size())).hi);
            for (int j = -jmax; j <= jmax; j++) {
                Z a = p(2 * j);
                if (a.empty())
                    continue;
                for (int b = 0; b <= phase.r; b++)
                    c[j + jmax][b] -= phase(b) * a;
            }
        }
        miss = add(t1, grid.project(c, cost.data(), 1));
    }
};
} // namespace audit
