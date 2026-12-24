// Inertia and upper bounds via residuals.
#pragma once
#include "curve.hpp"
namespace iris {
// The inverse proposal is never trusted. The subsequent interval
// matrix product and the positive subspace test certify it.
inline Dbl candidate(const Mat &a) {
    const int d = a.h;
    Dbl b(d, d), x(d, d);
    for (int i = 0; i < d; i++) {
        x[i][i] = 1.;
        for (int j = 0; j < d; j++)
            b[i][j] = a[i][j].x;
    }
    for (int i = 0; i < d; i++) {
        int j = i;
        for (int k = i + 1; k < d; k++)
            if (abs(b[k][i]) > abs(b[j][i]))
                j = k;
        insist(abs(b[j][i]) > 1.e-10, "inverse pivot");
        if (j != i)
            for (int k = 0; k < d; k++) {
                swap(b[i][k], b[j][k]);
                swap(x[i][k], x[j][k]);
            }
        double r = 1. / b[i][i];
        for (int k = 0; k < d; k++) {
            x[i][k] *= r;
            b[i][k] *= r;
        }
        for (int l = 0; l < d; l++)
            if (l != i) {
                double v = b[l][i];
                for (int k = 0; k < d; k++) {
                    x[l][k] -= v * x[i][k];
                    b[l][k] -= v * b[i][k];
                }
            }
    }
    for (int i = 0; i < d; i++)
        for (int j = 0; j <= i; j++)
            x[i][j] = x[j][i] = (x[i][j] + x[j][i]) * .5;
    return x;
}
inline bool pos(Mat a) {
    for (int i = 0; i < a.h; i++) {
        I x = a[i][i];
        if (!(x.lo() > 0.))
            return false;
        for (int j = i + 1; j < a.h; j++) {
            I s = a[j][i] / x;
            for (int k = i + 1; k <= j; k++)
                a[j][k] -= s * a[k][i];
        }
    }
    return true;
}
struct Inverse {
    Dbl E{D, D};
    double error, top;
    void prove(const Mat &s) {
        E = candidate(s);
        double eta = 0., mag = 0.;
        for (int i = 0; i < D; i++) {
            I a, z;
            for (int j = 0; j < D; j++) {
                I q(i == j ? -1 : 0);
                for (int k = 0; k < D; k++)
                    q += s[i][k] * I(E[j][k]);
                a += q.mag();
                z += abs(E[i][j]);
            }
            insist(isfinite(a.hi()) && isfinite(z.hi()), "finite inverse");
            eta = max(eta, a.hi());
            mag = max(mag, z.hi());
        }
        insist(eta < 1.e-4, "inverse residual");
        error = (I(mag) * eta / (I(1) - eta)).hi();
        // E has at least R positive eigenvalues. S=Q-G has at least D-R negative
        // eigenvalues because Q has that many nonpositive eigenvalues and S is nonsingular.
        Mat p(R, R);
        for (int i = 0; i < R; i++)
            for (int j = 0; j <= i; j++) {
                auto sg = [](int k) {
                    int e = 0;
                    while (k >= (e + 1) * (2 * e + 3))
                        ++e;
                    return I((e & 1) ? -1 : 1);
                };
                I c = sg(i), d = sg(j);
                p[i][j] =
                    I(E[i][j]) + E[i + R][j] * c + E[i][j + R] * d + E[i + R][j + R] * c * d;
                if (i == j)
                    p[i][j] -= I(2) * error;
            }
        insist(pos(p), "wrong inertia");
        for (int i = 0; i < D; i++)
            E[i][i] = (I(E[i][i]) + error).hi();
        Mat b4(4, 4);
        auto check = [&](double x) {
            for (int j = 0; j < 4; j++)
                for (int k = 0; k <= j; k++)
                    b4[j][k] = I((j == k) ? x : 0) - I(E[D - 4 + j][D - 4 + k]);
            return pos(b4);
        };
        double l = 0, h = 8;
        insist(check(h), "moment curvature");
        for (int j = 0; j < 23; j++) {
            double m = .5 * (l + h);
            if (check(m))
                h = m;
            else
                l = m;
        }
        top = h;
    }
};
} // namespace iris
