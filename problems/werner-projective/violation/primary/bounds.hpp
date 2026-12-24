// Upper bound for one ball of moment values.
#pragma once
#include "lift.hpp"
namespace iris {
constexpr double dot_error = 0x1p-26;
constexpr int cols = 8;
struct Chart {
    Reference ref;
    Inverse inv;
    int size = 0;
    Dbl Y{0, 0}, G{0, 0}, data{0, 0};
    array<I, 4> direction{};
    I measured, penalty, target;
    double limit = 0;
    void read(istream &f) {
        ref.read(f);
        size = ref.c.n * ref.c.p;
    }
    void assemble() {
        const auto &c = ref.c;
        const int n = 2 * size;
        inv.prove(ref.precision());
        const auto &E = inv.E;
        for (double k : E.a)
            insist(abs(k) <= 32., "E range");
        Grid g(c);
        Primitive z(c.k);
        Y = Dbl(n, A);
        G = Dbl(n, D);
        data = Dbl(n, cols);
        array<array<double, D>, 2> tail{};
        I energy = ref.score;
        for (int side = 0; side < 2; side++) {
            Image im(c);
            im.generate(ref.part[side], g, z);
            energy += im.offset;
            for (int j = 0; j < A; j++)
                tail[side][index(side, j)] = im.tail[j];
            copy(im.Y.a.begin(), im.Y.a.end(), Y[side * size]);
            for (int i = 0; i < size; i++) {
                int row = side * size + i;
                data[row][0] = im.mass[i];
                data[row][1] = (I(im.cost[i]) - im.cost_err - c.sig).lo();
                auto *y = Y[row], *h = G[row];
                for (int j = 0; j < A; j++) {
                    double t = y[j];
                    insist(abs(t) <= 64, "Y range");
                    const double *w = E[index(side, j)];
                    for (int k = 0; k < D; k++)
                        h[k] += t * w[k];
                }
            }
        }
        // Combine the constant part of the latitude price with the six
        // moment offsets before bounding movement in a ball of radius r.
        const I r = c.rad, d = c.mix, u = exact(c.budget, 1000000000);
        array<I, D> v{}, ev{};
        const I v0 = I(1) / root(3);
        v[0] = v[R] = u * v0;
        I t = r * r;
        for (int k = 0; k < 6; k++) {
            t += c.center[k] * c.center[k];
            v[NN + k] = ref.z0[k];
            energy += c.ell[k] * ref.z0[k];
        }
        I D0 = (d * c.delta + (I(1) - d) * exact(1, 10) - ref.s) * 2 + d * t * .5;
        energy += u * D0 - u * u / I(3);
        for (int i = 0; i < D; i++) {
            ev[i] = (I(E[i][0]) + E[i][R]) * v[0];
            for (int k = 0; k < 6; k++)
                ev[i] += E[i][NN + k] * ref.z0[k];
            energy += ev[i] * v[i] * .5;
        }
        I m;
        for (int k = 0; k < 4; k++) {
            int a = k + 2, j = a + NN;
            I w = c.ell[a] + ev[j] + u * d * c.center[a];
            m += w * w;
            direction[k] = (I(E[0][j]) + E[R][j]) * v0 + d * c.center[a];
        }
        energy += r * root_up(m.hi()) + (r * r * inv.top) * .5;
        limit = energy.hi();
        target = exact(691999, 1000000);
        measured = D0 + (ev[0] + ev[R]) * v0 - u * exact(2, 3);
        penalty = (I(E[0][0]) + I(E[R][0]) * 2. + E[R][R] - I(2)) / I(3);
        // A common enclosure of the discarded Fourier terms on either side.
        double e2 = 0, bb = 0, err = 0;
        for (auto &w : tail) {
            I tt, m, b;
            for (int k = 0; k < D; k++) {
                I l;
                for (int i = 0; i < D; i++)
                    l += I(w[i]) * abs(E[i][k]);
                if (k == 0 || k == R)
                    b += l * v0;
                if (k >= D - 4)
                    m += l * l;
                tt += I(w[k]) * ev[k].mag();
            }
            err = max(err, (tt + r * root_up(m.hi())).hi());
            bb = max(bb, b.hi());
            for (auto &y : tail) {
                I l;
                for (int i = 0; i < D; i++)
                    for (int j = 0; j < D; j++)
                        l += I(w[i]) * abs(E[i][j]) * y[j];
                e2 = max(e2, l.hi());
            }
        }
        for (int i = 0; i < n; i++) {
            auto *p = data[i];
            auto ell = [&](int j) { return I(G[i][j], dot_error); };
            I b = (ell(0) + ell(R)) * v0;
            I s = u * b;
            for (int j = 0; j < 6; j++)
                s += ell(j + NN) * ref.z0[j];
            p[1] = (I(p[1]) + s - err).lo();
            p[2] = (b - bb).lo();
            for (int s = 0; s < 2; s++) {
                I w;
                for (int j = 0; j < D; j++)
                    w += I(tail[s][j]) * ell(j).mag();
                p[3] = max(p[3], (w + I(.5) * e2).hi());
            }
            for (int j = 0; j < 4; j++)
                p[j + 4] = ell(j + D - 4).x;
        }
        insist(isfinite(limit) && isfinite(measured.hi()) && isfinite(penalty.hi()),
               "finite result");
        for (double a : data.a)
            insist(isfinite(a) && abs(a) <= 1.e5, "row data");
        for (double a : G.a)
            insist(abs(a) <= 64., "G range");
    }
    double cost(int i, I tau) const {
        auto p = data[i];
        I s;
        for (int k = 0; k < 4; k++) {
            I u = I(p[4 + k], dot_error) - direction[k] * tau;
            s += u * u;
        }
        return (I(p[1]) - ref.c.rad * root_up(s.hi()) - tau * measured).lo();
    }
};
} // namespace iris
