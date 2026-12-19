// Independent interval calculation and cut upper bounds by admissible transfers.
// C++20 with __int128. The last pass certifies the transfers without assuming
// that the balancing procedure found an optimum.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <queue>
#include <utility>
using namespace std;
using Z = int64_t;
using H = __int128_t;
constexpr int bits = 52, n = 9;
constexpr Z R = Z(1) << bits, T = Z(1) << 60;
#define test(q)                                                                              \
    do {                                                                                     \
        if (!(q)) {                                                                          \
            cerr << "check failed at line " << __LINE__ << "\n";                             \
            exit(1);                                                                         \
        }                                                                                    \
    } while (0)
Z small(H v) {
    test(v > -(H(1) << 62) && v < (H(1) << 62));
    return Z(v);
}
Z bottom(H a) { return small(a >> bits); }
Z above(H a) { return -bottom(-a); }
Z read() {
    Z v;
    test(bool(cin >> v));
    test(v < 512 * R && v > -512 * R);
    return v;
}
struct I {
    Z x, r;
    I(Z a = 0, Z b = 0) : x(a), r(b) {}
    I operator-(I q) const { return I(small(H(x) - q.x), small(H(r) + q.r)); }
    I operator+(I q) const { return I(small(H(x) + q.x), small(H(r) + q.r)); }
    I operator*(I q) const {
        return I(bottom(H(x) * q.x),
                 1 + above(H(abs(x)) * q.r + H(abs(q.x)) * r + H(q.r) * r));
    }
    I enlarge(Z z) const { return I(x, small(H(r) + z)); }
};
I entry() { return I(read(), 1); }
// First 39 terms of the exponential at twice the central angle.
// Error in each output <= 1000 / T including the power recurrence.
pair<I, I> double_angle(I a) {
    Z m = small(H(2) * abs(a.x) * (T / R));
    test(m < 32 * (T / 10));
    Z p = T, x = T, y = 0;
    for (int j = 1; j <= 38; j++) {
        p = Z(((H(p) * m) >> 60) / j);
        auto &t = (j % 2 ? y : x);
        t += ((j & 2) ? -p : p);
    }
    if (a.x < 0)
        y = -y;
    Z r = small(2 * H(a.r) + 6);
    return {I(x >> 8, r), I(y >> 8, r)};
}
using Vec = array<I, 12>;
using Col = array<I, 13>;
using Transform = array<array<I, n>, n>;
Transform M;
I Tr[12][7];
I half;
array<I, n> nodes;
void polynomial(Col *v, int stride) {
    // Load one interpolation line including its endpoints.
    Col save[n];
    for (int i = 0; i < n; i++)
        save[i] = v[stride * i];
    for (int j = 1; j < n - 1; j++) {
        Col row{};
        for (int t = 0; t < 13; t++)
            for (int i = 0; i < n; i++)
                row[t] = row[t] + save[i][t] * M[j][i];
        v[j * stride] = row;
    }
}
struct Ledger {
    int d;
    vector<Z> edges, initial, slack, excess;
    Ledger(int m) : d(m), edges(m * m), initial(m), excess(m) {}
    int pos(int i, int j) const { return d * i + j; }
    void push(int i, int j, Z w) {
        if (w == 0)
            return;
        slack[pos(i, j)] -= w;
        slack[pos(j, i)] = small(H(slack[pos(j, i)]) + w);
        excess[i] -= w;
        excess[j] = small(H(excess[j]) + w);
    }
    Z bound() {
        for (int i = 0; i < d; i++) {
            H u = initial[i];
            for (int j = 0; j < d; j++)
                u += edges[pos(i, j)];
            initial[i] = small(u);
            edges[pos(i, i)] = 0;
        }
        slack = edges;
        excess = initial;
        vector<int> dist(d), list(d), at(d);
        // Send to deficits in order of increasing path length.
        for (int round = 0; round < 32; round++) {
            fill(dist.begin(), dist.end(), d);
            int end = 0;
            for (int i = 0; i < d; i++)
                if (excess[i] < 0) {
                    dist[i] = 0;
                    list[end++] = i;
                }
            if (!end)
                break;
            for (int k = 0; k < end; k++) {
                int v = list[k];
                if (end == d)
                    break;
                for (int i = 0; i < d; i++) {
                    if (dist[i] == d && slack[pos(i, v)] > 0) {
                        dist[i] = dist[v] + 1;
                        list[end++] = i;
                    }
                }
            }
            queue<int> q;
            fill(at.begin(), at.end(), 0);
            for (int i = 0; i < d; i++)
                if (excess[i] > 0 && dist[i] < d)
                    q.push(i);
            if (q.empty())
                break;
            for (int step = 0; step < d * 6 && !q.empty(); step++) {
                int i = q.front();
                q.pop();
                if (excess[i] <= 0 || dist[i] >= d)
                    continue;
                for (int &j = at[i]; j < d; j++) {
                    if (dist[i] != dist[j] + 1 || slack[pos(i, j)] <= 0)
                        continue;
                    Z w = min(excess[i], slack[pos(i, j)]);
                    bool fresh = excess[j] <= 0;
                    push(i, j, w);
                    if (fresh && excess[j] > 0)
                        q.push(j);
                    if (!excess[i])
                        break;
                }
                if (excess[i]) {
                    int next = d;
                    for (int j = 0; j < d; j++)
                        if (slack[pos(i, j)] > 0)
                            next = min(next, dist[j] + 1);
                    dist[i] = next;
                    at[i] = 0;
                    if (next < d)
                        q.push(i);
                }
            }
        }
        H sum = 0;
        for (int i = 0; i < d; i++) {
            H b = initial[i];
            for (int j = 0; j < d; j++) {
                Z a = edges[pos(i, j)], z = slack[pos(i, j)];
                test(a >= 0 && z >= 0 && H(z) + slack[pos(j, i)] == 2 * H(a));
                b += H(z) - a;
            }
            test(b == excess[i]);
            if (b > 0)
                sum += b;
        }
        return small(2 * sum);
    }
};
struct Replay {
    int s, u, w, count;
    Z qerr, berr;
    vector<I> weights;
    I matrix[2][12][6];
    vector<I> knots;
    void read_data() {
        s = read();
        u = read();
        w = read();
        qerr = read();
        berr = read();
        test((s == 3 || s == 5) && u > 0 && u <= 64 && w > 0 && w <= 48);
        test(qerr > 0 && qerr < R / 20 && berr > 0 && berr < R / 20);
        count = w * (n - 1) + 1;
        for (int j = 0; j <= w; j++)
            knots.push_back(entry());
        for (int j = 0; j < count; j++)
            weights.push_back(entry());
        for (auto &a : matrix)
            for (auto &b : a)
                for (auto &x : b)
                    x = entry();
    }
    vector<Col> sample() {
        I h = entry();
        Vec f;
        for (auto &z : f) {
            Z mid = read();
            Z r = read();
            test(r > 0 && r < R / 1000);
            z = I(mid, r);
        }
        vector<Col> v(2 * count);
        for (int side = 0; side < 2; side++) {
            I delta = (side ? half : I() - half) - h;
            Col *a = &v[side * count];
            for (int j = 0; j < count - 1; j++) {
                int k = j / (n - 1);
                I y = knots[k] + nodes[j % (n - 1)] * (knots[k + 1] - knots[k]);
                auto [p, q] = double_angle(h + y * delta);
                I co[7], si[7];
                co[0] = I(R);
                for (int l = 1; l < 7; l++) {
                    co[l] = co[l - 1] * p - si[l - 1] * q;
                    si[l] = co[l - 1] * q + si[l - 1] * p;
                }
                for (int t = 0; t < 12; t++) {
                    I sum;
                    for (int m = 0; m < 7; m++)
                        sum = sum + Tr[t][m] * (t < 6 ? si[m] : co[m]);
                    a[j][t] = sum * delta;
                    a[j][12] = a[j][12] + a[j][t] * f[t];
                }
            }
        }
        return v;
    }
    static Z high(const Vec &a, const Vec &b) {
        H t = 0;
        for (int k = 0; k < 12; k++) {
            auto [x, r] = a[k];
            auto [y, d] = b[k];
            t += H(x) * y + H(abs(y)) * r + H(abs(x)) * d + H(r) * d;
        }
        return above(t);
    }
    Z one(Col *row) {
        int m = count * 2;
        Ledger net(m);
        vector<Vec> X(m), M0(m), M1(m);
        for (int i = 0; i < m; i++) {
            I w = weights[i % count];
            auto b = row[i][12].enlarge(berr) * w;
            net.initial[i] = small(H(b.r) - b.x);
            for (int j = 0; j < 12; j++) {
                I x = row[i][j].enlarge(qerr) * w;
                test(abs(x.x) + x.r < R);
                X[i][j] = x;
            }
            for (int j = 0; j < 12; j++) {
                I a, b0;
                for (int k = 0; k < 6; k++) {
                    auto x = X[i][k + 6 * (j / 6)];
                    a = a + matrix[0][j][k] * x;
                    b0 = b0 + matrix[1][j][k] * x;
                }
                test(abs(a.x) + a.r < 4 * R && abs(b0.x) + b0.r < 4 * R);
                M0[i][j] = a;
                M1[i][j] = b0;
            }
        }
        for (int i = 0; i < m; i++)
            for (int j = i; j < m; j++) {
                Z a = max<Z>(0, high(X[i], M0[j]));
                Z b = max<Z>(0, high(X[i], M1[j]));
                net.edges[net.pos(i, j)] = net.edges[net.pos(j, i)] = (a + b + 3) / 4;
            }
        return net.bound();
    }
    void run(int index) {
        int p = 2 * count;
        vector<Col> grid(p * n);
        Z val = 0, peak = 0, prior = -1;
        for (int k = 0; k < u; k++) {
            for (int j = 0; j < n; j++) {
                // Adjacent subintervals recompute the common endpoint.
                auto t = sample();
                copy(t.begin(), t.end(), grid.begin() + j * p);
            }
            for (int i = 0; i < p; i++)
                polynomial(&grid[i], p);
            for (int j = 0; j < n; j++) {
                Col *line = &grid[p * j];
                for (int a = 0; a < 2; a++)
                    for (int l = 0; l < w; l++)
                        polynomial(line + a * count + l * (n - 1), 1);
                Z r = one(line);
                if (j == 0 && prior >= 0)
                    test(prior == r);
                if (j == n - 1)
                    prior = r;
                val = small(H(val) + r);
                peak = max(peak, r);
            }
        }
        cout << index << " " << val << " " << peak << endl;
    }
};
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    half = entry();
    for (auto &a : Tr)
        for (auto &v : a)
            v = entry();
    for (auto &a : M)
        for (auto &v : a)
            v = entry();
    for (auto &v : nodes)
        v = entry();
    for (;;) {
        Z idx = read();
        if (idx < 0)
            return 0;
        Replay r;
        r.read_data();
        r.run(int(idx));
    }
}
