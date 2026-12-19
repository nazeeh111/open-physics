// Exact meridian comparison for the cubic sign problem.
// The graph is computed one interval of boundary heights at a time.
// All cuts must have nonpositive profit. A saturated source proves this.
// Compile with signed overflow traps and assertions enabled.
#ifdef NDEBUG
#error The interval and flow checks require assertions
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
using Z = long long;
using W = __int128_t;
constexpr Z S = 1LL << 25;
Z narrow(W q) {
  assert(numeric_limits<Z>::min() <= q && q <= numeric_limits<Z>::max());
  return static_cast<Z>(q);
}
Z up(W a, W b) {
  assert(b > 0);
  return narrow(a / b + (a % b > 0));
}
Z dn(W a, W b) {
  assert(b > 0);
  return narrow(a / b - (a % b < 0));
}
Z isqrt(Z x) {
  assert(x >= 0);
  Z lo = 0, hi = S + 1;
  assert(x <= S * S);
  while (hi - lo > 1) {
    Z mid = (hi + lo) / 2;
    if (mid * mid <= x)
      lo = mid;
    else
      hi = mid;
  }
  assert(lo * lo <= x && (lo + 1) * (lo + 1) > x);
  return lo;
}
struct Seg {
  Z a, b;
};
Seg cub(Seg s, Z A, Z B, Z D) {
  // outward control points for (A x³+B x)/D, s in units S
  W lo = 0, hi = 0;
  const auto [a, b] = s;
  for (int i = 0; i <= 3; ++i) {
    W v = 3 * A;
    for (int j = 0; j < 3; ++j)
      v *= j < i ? b : a;
    v += W(B) * ((3 - i) * a + i * b) * S * S;
    if (!i || v < lo)
      lo = v;
    if (!i || v > hi)
      hi = v;
  }
  return {dn(lo, W(3) * D * S * S), up(hi, W(3) * D * S * S)};
}
Seg mul(Seg x, Seg y) {
  Z a = x.a * y.a, b = x.a * y.b, c = x.b * y.a, d = x.b * y.b;
  return {dn(min({a, b, c, d}), S), up(max({a, b, c, d}), S)};
}
struct Cell {
  Z w, m, s;
  int sign;
  Seg L, M, O;
  bool core;
};
// Features scaled by S. The even bilinear form has coefficients
// 105/16 and 121/20. The two sign choices on it are both present.
// The odd form has coefficient 721/1000.
Z kij(const Cell &x, const Cell &y) {
  auto l = mul(x.L, y.L), r = mul(x.M, y.M), o = mul(x.O, y.O);
  Z hi = 105 * 5 * l.b + 121 * 4 * r.b, lo = 105 * 5 * l.a + 121 * 4 * r.a;
  Z ov = 721 * (x.sign == y.sign ? o.b : -o.a);
  return up(max(0LL, ov * 2 + hi * 25) + max(0LL, ov * 2 - lo * 25), 4000);
}
struct Grid {
  Z D;
  vector<Cell> a;
  // Cell widths are in units of 1/D, slopes in 1/S and
  // lower intercepts in 1/(S*D). The first two grids measure the
  // distance below and above h. The third measures distance from zero.
  Grid(Z lo) {
    constexpr Z N = 64, R = 1, H = 200;
    Z hi = lo + 1;
    assert(0 <= lo && hi * 5 <= H * 3);
    const Z U = N * (1LL << R);
    D = H * U;
    Z h = lo * S / H, h0 = up(hi * S, H);
    Z ch = isqrt(S * S - h0 * h0), Ch = isqrt(S * S - h * h) + 1;
    Z v = dn(W(h) * (5 * S * S + 8 * h * h) * S, W(10) * Ch * Ch * Ch);
    vector<Z> u{0};
    for (Z i = 0; i < R; i++)
      u.push_back(1LL << i);
    for (Z i = 1; i <= N; i++)
      u.push_back(i * (1LL << R));
    for (int side = 0; side < 3; ++side)
      for (int i = 0; i + 1 < (int)u.size(); ++i) {
        Z c = u[i], d = u[i + 1], p = D, q = D, w = 0, dist = 0;
        if (side == 0) {
          p = max(Z(0), lo * U - d * H);
          q = hi * U - c * H;
          if (q <= 0)
            continue;
          w = min((d - c) * H, q);
          dist = H * c;
        }
        if (side == 1) {
          p = lo * U + c * H;
          if (p >= D)
            continue;
          q = min(D, hi * U + d * H);
          w = min((d - c) * H, D - p);
          dist = H * c;
        }
        if (side == 2) {
          p = c * H;
          q = d * H;
          w = (d - c) * H;
          dist = p;
        }
        assert(0 <= p && p < q && q <= D && w > 0 && dist >= 0);
        Seg T{p * S / D, up(q * S, D)};
        Seg C{isqrt(S * S - T.b * T.b), isqrt(S * S - T.a * T.a) + 1};
        Z z = T.a, s = C.a;
        Z slope, m;
        if (side != 2) {
          Z r = (s * s + s * ch + ch * ch) / (s + ch);
          slope = S / 2 + (4 * (h * h + h * z + z * z)) / (5 * S) +
                  dn(W(v) * (h + z) * r, W(S) * S);
          m = slope * dist;
        } else {
          slope = S / 2 + 4 * z * z / (5 * S);
          m = slope * dist + dn(W(v) * s * s * s * D, W(S) * S * S);
        }
        a.push_back({w, m, slope, side == 1 ? 1 : -1, cub(T, -1, 1, 1),
                     cub(T, 8, -3, 5), cub(C, 100, -89, 20),
                     i == 0 && (side != 2 || lo == 0)});
      }
  }
};
// Dinic blocking flow on a residual matrix.
struct Flow {
  int s, t;
  vector<vector<W>> E;
  vector<int> head, dist, q;
  Flow(int n)
      : s(n), t(n + 1), E(n + 2, vector<W>(n + 2)), head(n + 2), dist(n + 2),
        q(n + 2) {}
  bool bfs() {
    fill(dist.begin(), dist.end(), -1);
    int cnt = 0;
    q[cnt++] = s;
    dist[s] = 0;
    for (int c = 0; c < cnt; ++c) {
      int x = q[c];
      for (int i = 0; i <= t; ++i)
        if (dist[i] < 0 && E[x][i] > 0) {
          q[cnt++] = i;
          dist[i] = dist[x] + 1;
        }
    }
    return dist[t] >= 0;
  }
  W push(int i, W b) {
    if (i == t)
      return b;
    W f = 0;
    for (int &j = head[i]; j <= t; ++j) {
      W &e = E[i][j];
      if (e > 0 && dist[j] == dist[i] + 1) {
        W r = push(j, min(e, b - f));
        e -= r;
        E[j][i] += r;
        f += r;
        if (f == b)
          return f;
      }
    }
    return f;
  }
  int pass() {
    int h = 0;
    while (bfs()) {
      fill(head.begin(), head.end(), 0);
      const auto sent = push(s, W(1) << 110);
      assert(sent > 0);
      ++h;
    }
    return h;
  }
};
int check_flow(Flow &net, int n) {
  // Verify the resulting flow against the original capacities.
  const auto original = net.E;
  int k = net.pass();
  for (int i = 0; i < n + 2; i++) {
    W balance = 0;
    for (int j = 0; j < n + 2; j++) {
      if (net.E[i][j] < 0 ||
          net.E[i][j] + net.E[j][i] != original[i][j] + original[j][i])
        return -2;
      balance += original[i][j] - net.E[i][j];
    }
    if (i < n && (balance != 0 || net.E[n][i] != 0))
      return -3;
  }
  return k;
}

// Units of graph capacity are 1/(S*D^2). A positive margin on
// every interaction makes the equality statement independent of ties.
int test(const Grid &g) {
  constexpr Z slack = S / 1024;
  const auto &a = g.a;
  int n = static_cast<int>(a.size());
  Flow net(n);
  vector<Z> sub(n);
  vector<W> d(n);
  for (int i = 0; i < n; i++) {
    d[i] = -W(2) * a[i].m * a[i].w;
    for (int j = 0; j <= i; j++) {
      Z k = kij(a[i], a[j]) + slack;
      if (a[i].core && a[j].core) {
        sub[i] += k;
        if (i != j)
          sub[j] += k;
      } else if (i == j) {
        d[i] += W(max(0LL, k - a[i].s)) * a[i].w * a[i].w;
      } else {
        W v = W(k) * a[i].w * a[j].w;
        d[i] += v;
        d[j] += v;
        net.E[i][j] = net.E[j][i] = v;
      }
    }
  }
  for (int i = 0; i < n; i++) {
    if (a[i].core && sub[i] > a[i].s)
      return -1;
    if (d[i] > 0)
      net.E[n][i] = d[i];
    else
      net.E[i][n + 1] = -d[i];
  }
  return check_flow(net, n);
}
// A second price, for the third angular moments. There is only one
// nonnegative density on [0,1] in this comparison. Lengths are 1/n.
int moments() {
  constexpr Z n = 160;
  struct Row {
    Seg l, m, o, p;
  };
  vector<Row> tab;
  Flow net(n);
  vector<W> d(n);
  for (int i = 0; i < n; i++) {
    Seg z{i * S / n, up((i + 1) * S, n)};
    Seg c{isqrt(S * S - z.b * z.b), isqrt(S * S - z.a * z.a) + 1};
    Row x{cub(z, -1, 1, 1), cub(z, 3, -1, 2), cub(c, 125, -116, 25),
          cub(c, 1, 0, 1)};
    tab.push_back(x);
    const Z slope = 46 * S / 125 + 7 * z.a * z.a / (5 * S);
    d[i] = -2 * i * slope;
    for (int j = 0; j <= i; j++) {
      const auto &y = tab[j];
      auto l = mul(x.l, y.l), m = mul(x.m, y.m), a = mul(x.o, y.o),
           b = mul(x.p, y.p);
      Z top = max({8400 * l.b + 9040 * m.b, -8400 * l.a - 9040 * m.a,
                   1021 * a.b + 200 * b.b, -1021 * a.a - 200 * b.a});
      Z k = up(top, 1000) + S / 1024;
      if (i == j)
        d[i] += max(0LL, k - slope);
      else {
        d[i] += k;
        d[j] += k;
        net.E[i][j] = net.E[j][i] = k;
      }
    }
  }
  for (int i = 0; i < n; i++) {
    if (d[i] >= 0)
      net.E[n][i] = d[i];
    else
      net.E[i][n + 1] = -d[i];
  }
  return check_flow(net, n);
}

int main() {
  if (moments() < 0) {
    cerr << "angular moment inequality failed" << endl;
    return 1;
  }
  cout << "Third angular moments I passed on 160 cells." << endl;
  int calls = 0, cells = 0;
  for (int j = 0; j < 120; ++j) {
    Grid grid(j);
    const int k = test(grid);
    if (k < 0) {
      cerr << "failed at height interval " << j << " status " << k << endl;
      return 1;
    }
    calls = max(calls, k);
    cells += static_cast<int>(grid.a.size());
  }
  cout << "Meridians I passed on 120 height intervals and " << cells
       << " vertical cells. Maximum blocking flows " << calls << ".\n";
}
