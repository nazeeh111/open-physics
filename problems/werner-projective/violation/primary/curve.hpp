// Harmonic order within each party is increasing degree, then increasing
// azimuthal order with cosine first. The six extra coordinates are shared.
// Algebra for a pair of reference graphs and its moment matrix.
#pragma once
#include "box.hpp"
namespace iris {
constexpr int R = 78, A = 84, D = 162, NN = 156;
constexpr int index(int t, int i) { return i < R ? i + t * R : NN + (i - R); }
constexpr Z denom = Z(1) << 46;
constexpr Z lamps[6] = {100000000, -67987023, 49052272, -25632610, 9223060, -1777802};
struct Config {
    int p, n, L, J, k, na, nl, ng, cut;
    Z xc, yc, ys, radius, depth, blend, eps, budget;
    array<I, 6> ell, center;
    I rad, delta, mix, sig;
    void read(istream &f) {
        insist(bool(f >> p >> n >> L >> J >> k >> na >> nl >> ng >> cut), "dimensions");
        insist(16 <= p && p <= 240 && 16 <= n && n <= 104 && 11 <= L && L < p && 5 <= J &&
                   J <= (n - 1) / 2 && k >= 3 && k <= 12,
               "grid size");
        insist(1 <= na && na <= 80 && nl >= 1 && nl <= 96 && ng >= 1 && ng <= 120 &&
                   cut >= max({2 * na, 2 * ng + 22, 2 * p - L, 96}) && cut <= 768,
               "spectrum size");
        insist(bool(f >> xc >> yc >> ys >> radius >> depth >> blend >> eps >> budget),
               "parameters");
        insist(0 <= xc && xc <= 700000000 && 0 <= yc && yc <= 700000000 && ys >= -700000000 &&
                   ys <= 700000000,
               "center");
        insist(1 <= radius && radius <= 120000 && 0 <= depth && depth <= 30000 && 0 <= blend &&
                   blend <= 1000000 && 1 <= eps && eps <= 70000000 && budget >= 0 &&
                   budget <= 500000000,
               "conditioning");
        center[2] = exact(xc, 1000000000);
        center[4] = exact(yc, 1000000000);
        center[5] = exact(ys, 1000000000);
        rad = exact(radius, 1000000);
        delta = exact(depth, 1000000);
        mix = exact(blend, 1000000);
        sig = exact(eps, 1000000000);
        for (auto &q : ell) {
            Z z;
            insist(bool(f >> z) && -denom <= z && z <= denom, "field multipliers");
            q = I(double(z) / denom);
        }
    }
};
inline Z binom(int n, int k) {
    if (k < 0 || k > n)
        return 0;
    Z c = 1;
    for (int i = 1; i <= k; i++)
        c = c * (n - i + 1) / i;
    return c;
}
struct Mode {
    int l, m;
    bool sine;
    Z sign;
    Poly radial{11};
    I gain, base;
    C ang(int s) const {
        if (m == 0)
            return C(I(s == 1 ? sign : 0));
        return sine ? C(0, -s * .5 * sign) : C(I(.5 * sign));
    }
    Mode(int degree, int order, bool sinpart, int sg)
        : l(degree), m(order), sine(sinpart), sign(sg) {
        if (!l) {
            radial[-1] = radial[1] = C(I(.5));
            return;
        }
        gain = exact(lamps[l / 2], 100000000);
        I t((2 * l + 1) * (m ? 2 : 1));
        for (int j = l - m + 1; j <= l + m; j++)
            t = t / j;
        I norm = root(t);
        for (int j = 0; 2 * j <= l - m; j++) {
            int a = l - 2 * j - m;
            Z num = binom(l, j) * binom(2 * l - 2 * j, l) * (((j + m) & 1) ? -1 : 1);
            for (int i = 0; i < m; i++)
                num *= l - 2 * j - i;
            I q = norm * exact(num, Z(1) << l);
            if (!m)
                base += q / (a + 1);
            int ph = (-a + 4 * 4) % 4;
            for (int u = 0; u <= a; u++)
                for (int v = 0; v <= m; v++) {
                    Z k = binom(a, u) * binom(m, v) * ((u & 1) ? -1 : 1);
                    I w = q * exact(k, Z(1) << (a + m));
                    if (ph >= 2)
                        w = -w;
                    int ix = a + m - 2 * (u + v);
                    if (ph & 1)
                        radial[ix].i += w;
                    else
                        radial[ix].r += w;
                }
        }
    }
    I correction(const Powers &a) const {
        C v;
        for (int s : {-1, 1}) {
            if (!m && s < 0)
                continue;
            C h;
            for (int j = -11; j <= 11; j += 2)
                if (!radial[j].zero()) {
                    C f = (a.prim(j - 1, -s * m) + a.prim(j + 1, -s * m)) * I(.5);
                    h += radial[j] * f;
                }
            v += h * ang(s);
        }
        insist(abs(v.i.x) <= v.i.e, "real moment");
        return v.r;
    }
};
inline vector<Mode> basis(int t) {
    vector<Mode> out;
    for (int l = 1; l <= 11; l += 2)
        for (int m = 0; m <= l; m++) {
            out.emplace_back(l, m, false, 1);
            if (m)
                out.emplace_back(l, m, true, 1);
        }
    for (int m : {1, 3, 5})
        for (int s : {0, 1})
            out.emplace_back(0, m, s, (m == 3 && t == 1) ? -1 : 1);
    insist(out.size() == A, "basis size");
    return out;
}
struct Party {
    int side;
    vector<Mode> u;
    Powers a;
    Poly lambda, recip;
    array<I, A> coeff{}, field{};
    I s, loss;
    explicit Party(int t) : side(t), u(basis(t)) {}
    void read(istream &f, const Config &c) {
        Laurent angle(2 * c.na - 1);
        for (int j = 1; j <= angle.p.d; j += 2) {
            Z x, y;
            insist(bool(f >> x >> y) && x >= -denom && x <= denom && y >= -denom && y <= denom,
                   "angle");
            angle.p[j] = {x * (H / denom), y * (H / denom)};
            angle.p[-j] = {x * (H / denom), -y * (H / denom)};
        }
        auto load = [&](int d) {
            Poly p(2 * d);
            for (int j = 0; j <= 2 * d; j += 2) {
                Z x, y;
                insist(bool(f >> x >> y) && x >= -8 * denom && x <= 8 * denom &&
                           y >= -8 * denom && y <= 8 * denom && (!y || j),
                       "metric");
                p[j] = {double(x) / denom, double(y) / denom};
                p[-j] = p[j].star();
            }
            insist(p[0].r.x > 0, "positive constant");
            return p;
        };
        lambda = load(c.nl);
        recip = load(c.ng);
        Poly prod = product(lambda, recip);
        I lo = prod[0].r - l1(prod, 0);
        insist(lo.lo() > .70, "reciprocal pair");
        loss = I(1) / lo;
        for (int j = -recip.d; j <= recip.d; j += 2)
            recip[j] = recip[j] * loss;
        a.build(angle, c.cut);
        for (int i = 0; i < A; i++) {
            I w = u[i].correction(a);
            coeff[i] = i < R ? u[i].base - w : w;
        }
        s = (I(1) - a(2, 0).r) * I(.125);
    }
};
template <class T> struct Matrix {
    int h, w;
    vector<T> a;
    Matrix(int r, int c) : h(r), w(c), a(size_t(r) * c) {}
    const T *operator[](int i) const { return a.data() + size_t(w) * i; }
    T *operator[](int i) { return a.data() + size_t(w) * i; }
};
using Mat = Matrix<I>;
using Dbl = Matrix<double>;
struct Reference {
    Config c;
    array<Party, 2> part = {Party(0), Party(1)};
    I score, s;
    array<I, 6> z0{};
    void read(istream &f) {
        c.read(f);
        for (auto &p : part)
            p.read(f, c);
        auto &a = part[0], &b = part[1];
        for (int i = 0; i < R; i++) {
            I lamp = a.u[i].gain;
            a.field[i] = b.coeff[i] * lamp;
            b.field[i] = a.coeff[i] * lamp;
            score += a.coeff[i] * a.field[i];
        }
        for (int i = 0; i < 6; i++) {
            a.field[R + i] = b.field[R + i] = c.ell[i];
            z0[i] = c.center[i] - a.coeff[R + i] - b.coeff[R + i];
        }
        s = a.s + b.s;
    }
    Mat precision() const {
        Mat M(D, D);
        for (int i = 0; i < R; i++)
            M[i][i + R] = M[i + R][i] = I(1) / part[0].u[i].gain;
        for (auto &p : part) {
            const auto &g = p.recip;
            // Only even meridian frequencies occur in products.
            Matrix<C> v(23, 45);
            for (int j = -22; j <= 22; j += 2)
                for (int k = -22; k <= 22; k++)
                    for (int q = -g.d; q <= g.d; q += 2)
                        v[(22 + j) / 2][k + 22] += p.a(j, k - q) * g[q];
            for (int i = 0; i < A; i++)
                for (int j = 0; j <= i; j++) {
                    const Mode &a = p.u[i], &b = p.u[j];
                    C h;
                    // Harmonic dependence on the two trigonometric types.
                    array<C, 23> q;
                    for (int s : {-1, 1})
                        for (int t : {-1, 1}) {
                            if ((!a.m && s < 0) || (!b.m && t < 0))
                                continue;
                            int k = 22 - s * a.m - t * b.m;
                            C ab = a.ang(s) * b.ang(t);
                            for (int u = 0; u < 23; u++)
                                q[u] += ab * v[u][k];
                        }
                    for (int l = -max(1, a.l); l <= max(1, a.l); l += 2) {
                        C sum;
                        for (int m = -max(1, b.l); m <= max(1, b.l); m += 2)
                            sum += q[(l + m + 22) / 2] * b.radial[m];
                        h += a.radial[l] * sum;
                    }
                    insist(abs(h.i.x) <= h.i.e, "Gram reality");
                    int x = index(p.side, i), y = index(p.side, j);
                    M[x][y] -= h.r;
                    M[y][x] = M[x][y];
                }
        }
        return M;
    }
};
} // namespace iris
