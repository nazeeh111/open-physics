// C++20, including signed 128-bit integers. All inequalities use outward rounding.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr int logd = 50, d = 8, nv = 100000;
constexpr I D = I(1) << logd, J = I(1) << 23, graph = 4 * J * J, R = (d + 1) * nv;
#define need(ok)                                                                             \
    do {                                                                                     \
        if (!(ok)) {                                                                         \
            cerr << "invalid proof calculation on line " << __LINE__ << endl;                \
            exit(1);                                                                         \
        }                                                                                    \
    } while (0)
I fit(W v) {
    need(-(W(1) << 62) < v && v < (W(1) << 62));
    return I(v);
}
I up(W v, I b) {
    need(b > 0);
    return fit((v + (v > 0 ? b - 1 : 0)) / b);
}
I down(W v, I b) { return -up(-v, b); }
struct Ball {
    I l = 0, r = 0;
    Ball() = default;
    explicit Ball(I v) : l(v), r(v) {}
    Ball(I a, I b) : l(a), r(b) { need(a <= b); }
    Ball operator-() const { return Ball(-r, -l); }
    Ball operator+(Ball b) const { return Ball(fit(W(l) + b.l), fit(W(r) + b.r)); }
    Ball operator-(Ball b) const { return *this + (-b); }
    Ball operator*(Ball b) const {
        W a = W(l) * b.l, c = W(l) * b.r, e = W(r) * b.l, f = W(r) * b.r;
        return Ball(fit(min({a, c, e, f}) >> logd), fit(-((-max({a, c, e, f})) >> logd)));
    }
    Ball scale(I a, I b = 1) const {
        if (a < 0)
            return -scale(-a, b);
        return Ball(down(W(l) * a, b), up(W(r) * a, b));
    }
};
Ball read() {
    I a, b;
    need(bool(cin >> a >> b));
    need(-2000 * D <= a && b <= 2000 * D);
    return Ball(a, b);
}
constexpr int nodes[9] = {0, 10, 38, 79, 128, 177, 218, 246, 256};
Ball halfpi;
Ball B[12][7], C[9][9];
// sin and cos on [-2,2]. First omitted terms of degree 27 and 28.
template <int n> Ball tail(Ball x2) {
    if constexpr (n >= 28)
        return Ball(0);
    else
        return Ball(D) - (x2 * tail<n + 2>(x2)).scale(1, n * (n + 1));
}
pair<Ball, Ball> sc(Ball x) {
    need(x.l >= -2 * D && x.r <= 2 * D);
    Ball q = x * x, err(-1, 1);
    return {x * tail<2>(q) + err, tail<1>(q) + err};
}
Ball cosine(int a, int b) {
    a %= 4 * b;
    if (a > 2 * b)
        a = 4 * b - a;
    if (a == 0)
        return Ball(D);
    if (a == b)
        return Ball(0);
    if (a > b)
        return -cosine(2 * b - a, b);
    return sc(halfpi.scale(a, b)).second;
}
using Feature = array<Ball, 13>;
struct Meridian {
    int s, nu, segments, nn;
    vector<int> knots;
    vector<I> weights;
    vector<Ball> h;
    Ball coeff[4][6], E[4][6][6];
    I e1, e2, Eabs = 0;
    Ball height, field[12];
    void load() {
        int a;
        need(bool(cin >> s >> nu >> segments >> a >> e1 >> e2));
        need((s == 3 || s == 5) && 1 <= a && a <= 24 && 1 <= nu && nu <= 128 &&
             1 <= segments && segments <= 64);
        need(0 <= e1 && 0 <= e2 && max(e1, e2) < D / 10);
        nn = d * segments + 1;
        knots.resize(segments + 1);
        for (int &k : knots)
            need(bool(cin >> k));
        need(knots[0] == 0 && knots.back() == nv);
        weights.resize(2 * nn);
        for (int i = 0; i < segments; i++) {
            need(knots[i] < knots[i + 1]);
            for (int j = 0; j <= d; j++)
                for (int k : {0, nn})
                    weights[k + i * d + j] += knots[i + 1] - knots[i];
        }
        for (int j = 0; j < a; j++)
            h.push_back(read());
        for (int j = 0; j * s <= 11; j++)
            for (auto &v : coeff[j])
                v = read();
        for (auto &m : E)
            for (auto &row : m)
                for (auto &v : row) {
                    v = read();
                    Eabs = fit(W(Eabs) + max(-v.l, v.r));
                }
        need(Eabs < 1500 * D);
    }
    void angle(int p, int q) {
        height = Ball();
        for (int j = 0; j < int(h.size()); j++)
            height = height + h[j] * cosine((2 * j + 1) * p, q);
        for (auto &v : field)
            v = Ball();
        for (int j = 0; j * s <= 11; j++) {
            Ball a = cosine(j * p, q);
            for (int k = 0; k < 6; k++) {
                auto &v = field[k + 6 * (j % 2)];
                v = v + coeff[j][k] * a;
            }
        }
    }
    Feature value(int j) {
        Feature v{};
        int side = j / nn, pos = j % nn;
        if (pos == nn - 1)
            return v;
        int m = pos / d, k = nodes[pos % d];
        Ball delta = (side ? halfpi : -halfpi) - height;
        int p = knots[m] * (256 - k) + knots[m + 1] * k;
        Ball x = height + delta.scale(p, 256 * nv);
        auto [a, b] = sc(x);
        Ball sin2 = (a * b).scale(2), cos2 = b * b - a * a;
        Ball sn[7], cs[7];
        cs[0] = Ball(D);
        for (int t = 1; t <= 6; t++) {
            sn[t] = sn[t - 1] * cos2 + cs[t - 1] * sin2;
            cs[t] = cs[t - 1] * cos2 - sn[t - 1] * sin2;
        }
        for (int i = 0; i < 12; i++) {
            Ball q;
            for (int t = 0; t <= 6; t++)
                if (B[i][t].l || B[i][t].r)
                    q = q + B[i][t] * (i < 6 ? sn[t] : cs[t]);
            v[i] = delta * q;
            v[12] = v[12] + v[i] * field[i];
        }
        return v;
    }
    void convert(Feature *v, int stride) {
        Feature out[d + 1]{};
        for (int i = 1; i < d; i++)
            for (int j = 0; j <= d; j++)
                for (int t = 0; t < 13; t++)
                    out[i][t] = out[i][t] + C[i][j] * v[stride * j][t];
        for (int i = 1; i < d; i++)
            v[stride * i] = out[i];
    }
    vector<Feature> row(int p, int q) {
        angle(p, q);
        vector<Feature> v(2 * nn);
        for (int j = 0; j < 2 * nn; j++)
            v[j] = value(j);
        for (int start : {0, nn})
            for (int i = 0; i < segments; i++)
                convert(&v[start + i * d], 1);
        return v;
    }
};
struct Flow {
    int n;
    vector<I> cap;
    vector<int> level, ptr, queue;
    Flow(int k) : n(k), cap((k + 2) * (k + 2)), level(k + 2), ptr(k + 2), queue(k + 2) {}
    I &at(int i, int j) { return cap[size_t(i) * (n + 2) + j]; }
    bool bfs() {
        fill(level.begin(), level.end(), -1);
        fill(ptr.begin(), ptr.end(), 0);
        int r = 1;
        queue[0] = n;
        level[n] = 0;
        for (int i = 0; i < r; i++) {
            int a = queue[i];
            I *v = &at(a, 0);
            for (int j = 0; j < n + 2; j++)
                if (v[j] > 0 && level[j] < 0) {
                    level[j] = level[a] + 1;
                    queue[r++] = j;
                }
        }
        return level[n + 1] >= 0;
    }
    I send(int i, I t) {
        if (i == n + 1)
            return t;
        for (int &j = ptr[i]; j < n + 2; j++) {
            I &a = at(i, j);
            if (a > 0 && level[j] == level[i] + 1) {
                I b = send(j, min(t, a));
                if (b) {
                    a -= b;
                    at(j, i) = fit(W(at(j, i)) + b);
                    return b;
                }
            }
        }
        return 0;
    }
    I answer() {
        I v = 0;
        for (int i = 0; i < n; i++)
            v = fit(W(v) + at(n, i));
        while (v > 0 && bfs())
            while (I b = send(n, v)) {
                v -= b;
                if (!v)
                    break;
            }
        need(v >= 0 && v < (I(1) << 60));
        return 2 * v;
    }
};
struct Pair {
    I X[12], P[4][6];
};
I peakrad = 0, peakpay = 0, peakpad = 0;
I optimize(const Meridian &m, const Feature *q) {
    int n = int(m.weights.size());
    vector<Pair> v(n);
    I err = 0, mag = 0, top = 0;
    vector<I> debt(n);
    for (int z = 0; z < n; z++) {
        auto &a = v[z];
        for (int i = 0; i < 12; i++) {
            auto p = q[z][i];
            I val = (p.l + p.r) / 2;
            a.X[i] = down(W(val) * J, D);
            need(abs(a.X[i]) <= 4 * J);
            I mid = a.X[i] * (D / J);
            err = max({err, mid - p.l, p.r - mid});
            mag = max(mag, abs(a.X[i]));
        }
        I norm = 0;
        for (int t = 0; t < 4; t++)
            for (int i = 0; i < 6; i++) {
                W lo = 0, hi = 0;
                for (int j = 0; j < 6; j++) {
                    Ball b = m.E[t][i][j];
                    I x = a.X[j + (t / 2) * 6];
                    lo += W(x) * (x < 0 ? b.r : b.l);
                    hi += W(x) * (x < 0 ? b.l : b.r);
                }
                I p = down(lo, D);
                need(up(hi, D) <= p + 2);
                a.P[t][i] = p;
                norm = fit(W(norm) + abs(p) + 2);
            }
        top = max(top, norm);
        auto p = q[z][12];
        peakpay = max(peakpay, p.r - p.l);
        debt[z] = down((W(p.l) - m.e2) * m.weights[z], (D / graph) * R);
    }
    peakrad = max(peakrad, err);
    err = fit(W(err) + m.e1);
    need(top < 1024 * J && err < D / 10);
    // Unit J^2. Bound the bilinear perturbation and the 24 rounded products.
    I lin = up(W(2) * err * top * J, D);
    I quad = up(up(W(up(W(err) * m.Eabs, D)) * err, D), D / (J * J));
    I pad = fit(W(lin) + quad + 48 * mag);
    peakpad = max(peakpad, pad);
    Flow f(n);
    for (int i = 0; i < n; i++)
        for (int j = 0; j <= i; j++) {
            I a = 0, b = 0;
            for (int t = 0; t < 4; t++) {
                I p = 0;
                for (int k = 0; k < 6; k++)
                    p += v[i].X[6 * (t / 2) + k] * v[j].P[t][k];
                a += p;
                b += (t == 0 || t == (m.s == 3 ? 3 : 2)) ? p : -p;
            }
            I x = fit(W(max(0LL, (long long)a)) + max(0LL, (long long)b) + 2 * W(pad));
            I cost = up(W(x) * m.weights[i] * m.weights[j], R * R);
            f.at(i, j) = f.at(j, i) = cost;
        }
    for (int i = 0; i < n; i++) {
        W a = -W(debt[i]);
        for (int j = 0; j < n; j++)
            a += f.at(i, j);
        I b = fit(a);
        f.at(i, i) = 0;
        if (b > 0)
            f.at(n, i) = b;
        else
            f.at(i, n + 1) = -b;
    }
    return f.answer();
}
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    halfpi = read();
    for (auto &row : B)
        for (auto &v : row)
            v = read();
    for (auto &row : C)
        for (auto &v : row)
            v = read();
    int index;
    while (cin >> index) {
        if (index < 0)
            return 0;
        peakrad = peakpay = peakpad = 0;
        Meridian m;
        m.load();
        I sum = 0, mx = 0;
        int where = -1;
        I last = -1;
        int n = m.nn * 2;
        for (int i = 0; i < m.nu; i++) {
            vector<Feature> F((d + 1) * n);
            for (int j = 0; j <= d; j++) {
                auto v = m.row(256 * i + nodes[j], m.nu * 256);
                copy(v.begin(), v.end(), F.begin() + j * n);
            }
            for (int z = 0; z < n; z++)
                m.convert(&F[z], n);
            for (int j = 0; j <= d; j++) {
                I v = (j == 0 && last >= 0) ? last : optimize(m, &F[j * n]);
                if (v > mx) {
                    mx = v;
                    where = i * d + j;
                }
                sum = fit(W(sum) + v);
                if (j == d)
                    last = v;
            }
        }
        cout << index << " " << sum << " " << mx << " " << where << " " << peakrad << " "
             << peakpay << " " << peakpad << endl;
    }
    return 2;
}
