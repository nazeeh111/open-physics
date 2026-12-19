// Exact meridian comparison for the cubic sign problem for t through 7/10.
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

// Product enclosures. Replacing both even features by their negatives
// at a point only exchanges the two summands in the clipped kernel.
Z kij(const Cell &x, const Cell &y) {
  const auto l = mul(x.L, y.L), r = mul(x.M, y.M), o = mul(x.O, y.O);
  const Z hi = 91875*l.b + 81600*r.b, lo = 91875*l.a + 81600*r.a;
  const Z ov = 9620 * (x.sign == y.sign ? o.b : -o.a);
  return up(max(0LL, ov + hi) + max(0LL, ov - lo), 20000);
}
constexpr Z N = 256, H = 800, D = N*H;
struct Grid {
  vector<Cell> a;
  explicit Grid(Z index) {
    const Z next = index + 1;
    assert(index >= 0 && 5*next <= 3*H);
    const Z h = index*S/H, h1 = up(next*S,H);
    const Z ch = isqrt(S*S-h1*h1), Ch = isqrt(S*S-h*h)+1;
    // v=(.8h+.57h^3)/(1-h^2)^{3/2}
    const Z v = dn(W(h)*(80*S*S + 57*h*h)*S,W(100)*Ch*Ch*Ch);
    const Z V = up(W(h1)*(80*S*S + 57*h1*h1)*S,W(100)*ch*ch*ch);
    for (int side : {-1, 1}) {
      // The first distance interval has width 2/N, all others 1/N.
      for (Z j = 2; j <= 2*N; ++j) {
        const Z left = (j==2 ? 0 : j-1)*H, right = j*H;
        const Z low = max(-D, index*N+(side<0 ? -right : left));
        const Z high = min(D, next*N+(side<0 ? -left : right));
        if (high <= low) continue;
        const Z w = min(right-left, high-low);
        Seg z{dn(W(low)*S,D),up(W(high)*S,D)};
        const Z m = z.a>0 ? z.a : z.b<0 ? -z.b : 0;
        const Z M = max(-z.a,z.b);
        Seg C{isqrt(S*S-M*M),isqrt(S*S-m*m)+1};
        Z r = dn(C.a*C.a+C.a*ch+ch*ch,C.a+ch);
        Z R = up(C.b*C.b+C.b*Ch+Ch*Ch,C.b+Ch);
        const Z e = m*m + h*h + z.a*(z.a<0 ? h1 : h);
        const Z slope = dn(80*S*S + W(57)*e,100*S)
              + dn(W(h+z.a)*(h+z.a>=0 ? W(v)*r : W(V)*R),W(S)*S);
        assert(w>0 && slope>0);
        a.push_back({w,slope*left,slope,side,cub(z,-1,1,1),
                     cub(z,163,-63,100),cub(C,1000,-853,200),j==2});
      }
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
  constexpr Z slack = S / 4096;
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

int main() {
  int cells = 0, rounds = 0;
  for (Z j=0; j<3*H/5; ++j) {
    const Grid g(j);
    const int passes = test(g);
    if (passes<0) {
      cerr << "Failed at strip " << j << " code " << passes << endl;
      return 1;
    }
    cells += static_cast<int>(g.a.size());
    rounds = max(rounds,passes);
  }
  cout << "First meridian comparison. Strips " << 3*H/5 << ", cells "
       << cells << ", maximum blocking phases " << rounds << endl;
}
