// Positive index and inverse from an exact dyadic residual.
#pragma once
#include "form.hpp"
namespace audit {
// All floating values in this proposal are discarded once the symmetric dyadics are chosen.
using Matrix = Array<L>;
inline Matrix trial(const Table &x) {
    Array<double> a(D, D);
    vector<int> perm(D);
    iota(perm.begin(), perm.end(), 0);
    for (int i = 0; i < D; i++)
        for (int j = 0; j < D; j++)
            a[i][j] = x[i][j].mid();
    for (int i = 0; i < D; i++) {
        int k = i;
        for (int j = i + 1; j < D; j++)
            if (abs(a[j][i]) > abs(a[k][i]))
                k = j;
        for (int j = 0; j < D; j++)
            swap(a[k][j], a[i][j]);
        swap(perm[k], perm[i]);
        demand(abs(a[i][i]) > 1.e-10, "inverse proposal");
        for (int j = i + 1; j < D; j++) {
            double f = a[j][i] / a[i][i];
            for (int t = i + 1; t < D; t++)
                a[j][t] -= a[i][t] * f;
            a[j][i] = f;
        }
    }
    Matrix b(D, D);
    for (int i = 0; i < D; i++) {
        array<double, D> v{};
        for (int j = 0; j < D; j++) {
            double y = (perm[j] == i);
            for (int k = 0; k < j; k++)
                y -= a[j][k] * v[k];
            v[j] = y;
        }
        for (int j = D - 1; j >= 0; j--) {
            for (int k = j + 1; k < D; k++)
                v[j] -= a[j][k] * v[k];
            v[j] /= a[j][j];
            demand(abs(v[j]) < 32., "trial entry");
            b[i][j] = b[j][i] = L(round(v[j] * ONE));
        }
    }
    return b;
}
inline bool positive(Table a) {
    for (int j = 0; j < a.m; j++) {
        I d = a[j][j];
        if (d.lo <= 0)
            return false;
        for (int i = j + 1; i < a.m; i++)
            for (int k = j + 1; k <= i; k++) {
                I b = a[i][j], c = a[k][j];
                Wide x = Wide(b.lo) * c.lo, y = Wide(b.lo) * c.hi, z = Wide(b.hi) * c.lo,
                     w = Wide(b.hi) * c.hi;
                Wide u = min(min(x, y), min(z, w)), v = max(max(x, y), max(z, w));
                I r = {fit(floorby(u, u > 0 ? d.hi : d.lo)),
                       fit(-floorby(-v, v > 0 ? d.lo : d.hi))};
                a[i][k] -= r;
            }
    }
    return true;
}
struct Inversion {
    Matrix inv;
    L error = 0, curvature = 0;
    void run(const Moment &m) {
        Table a = m.form();
        Matrix u = trial(a);
        for (auto s : a.v)
            demand(s.absmax() <= 180 * ONE, "precision entry");
        L mag = 0, residual = 0;
        for (int i = 0; i < D; i++) {
            L p = 0, q = 0;
            for (int j = 0; j < D; j++) {
                p = add(p, abs(u[i][j]));
                Wide s = (i == j ? -Wide(ONE) * ONE : 0), t = s;
                for (int k = 0; k < D; k++) {
                    L v = u[i][k];
                    I a0 = a[j][k];
                    s += Wide(v) * (v > 0 ? a0.lo : a0.hi);
                    t += Wide(v) * (v > 0 ? a0.hi : a0.lo);
                }
                q = add(q, fit((max(t, -s) + ONE - 1) >> SHIFT));
            }
            mag = max(mag, p);
            residual = max(residual, q);
        }
        demand(residual < ONE / 1000, "large residual");
        error = fit(Wide(residual) * mag / (ONE - residual) + 1);
        Table box(B, B);
        for (int i = 0; i < B; i++)
            for (int j = 0; j < B; j++) {
                const int k = i + (m.modes[i].lamp.hi < 0 ? B : 0),
                          l = j + (m.modes[j].lamp.hi < 0 ? B : 0);
                box[i][j] = I::from(add(u[k][l], i == j ? -error : 0));
            }
        demand(positive(box), "inverse index");
        for (int i = 0; i < D; i++)
            u[i][i] = add(u[i][i], error);
        inv = std::move(u);
        auto check = [&](L v) {
            Table z(4, 4);
            for (int i = 0; i < 4; i++)
                for (int j = 0; j < 4; j++)
                    z[i][j] = I::from(add(i == j ? v : 0, -inv[D - 4 + i][D - 4 + j]));
            return positive(z);
        };
        L low = 0, high = ONE;
        demand(check(high), "curvature");
        for (int j = 0; j < 22; j++) {
            L z = (low + high) / 2;
            if (check(z))
                high = z;
            else
                low = z;
        }
        curvature = high;
    }
};
} // namespace audit
