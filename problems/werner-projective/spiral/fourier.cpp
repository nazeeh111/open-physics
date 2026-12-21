// Strip comparison, direct phases, complex transform.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Z = __int128_t;
using I = int64_t;
constexpr int N = 49152;
constexpr I P = I(1) << 60;
constexpr I T = I(1) << 16;
struct C {
  I x, y;
};
I mul(I x, I y) { return I((Z(x) * y) >> 60); }
C operator*(I a, C b) { return {mul(a, b.x), mul(a, b.y)}; }
C operator*(C a, C b) {
  return {I((Z(a.x) * b.x - Z(a.y) * b.y) >> 60),
          I((Z(a.y) * b.x + Z(a.x) * b.y) >> 60)};
}
C operator+(C a, C b) { return {a.x + b.x, a.y + b.y}; }
C conj(C a) { return {a.x, -a.y}; }
I ampl(C a) {
  Z z = Z(a.x) * a.x + Z(a.y) * a.y;
  I x = abs(a.x) + abs(a.y);
  if (!x)
    return 0;
  for (;;) {
    I y = (x + I(z / x)) / 2;
    if (y >= x)
      break;
    x = y;
  }
  assert(Z(x) * x <= z && Z(x + 1) * (x + 1) > z);
  return x + 1;
}
struct Power {
  I u, v = P;
  void read(istream &f) {
    f >> u;
    assert(f && u >= 0 && u <= P);
  }
  I incr() { return v = mul(u, v); }
};
struct Point {
  int j;
  Power l, r;
  void read(istream &f) {
    f >> j;
    assert(j >= 0 && j <= N);
    l.read(f);
    r.read(f);
  }
  C eval(const C *z, C turn) {
    C a{}, b{};
    if (j > 0)
      a = l.incr() * z[j - 1];
    if (j < N)
      b = r.incr() * (turn * conj(z[N - 1 - j]));
    return a + b;
  }
};

constexpr int H = 16384;
using Vec = vector<C>;
struct Line {
  Point lo, hi;
  Power sep;
  Vec coeff;
  void read(istream &f, int K) {
    lo.read(f);
    hi.read(f);
    sep.read(f);
    coeff.reserve(K + 1);
    coeff.push_back({0, 0});
  }
  void incr(const C *z, C turn, int k) {
    I h = sep.incr();
    C a = lo.eval(z, turn) + hi.eval(z, turn);
    C b = turn * conj(a);
    I s = (k % 2 ? -1 : 1);
    C both{a.x + s * b.x, a.y + s * b.y};
    I d = P + mul(h, h);
    C val{I((Z(h) * both.x / d) / k), I((Z(h) * both.y / d) / k)};
    coeff.push_back(val);
  }
};
struct Grid {
  Vec roots;
  vector<int> rev;
  Grid(const C &w) : roots(H), rev(H) {
    roots[0] = {P, 0};
    for (int i = 1; i < H; i++) {
      roots[i] = w * roots[i - 1];
      rev[i] = rev[i >> 1] / 2 + (i & 1) * (H >> 1);
    }
  }
  I calc(Vec &a) {
    a.resize(H);
    for (int j = 0; j < H; j++)
      if (j < rev[j])
        swap(a[j], a[rev[j]]);
    for (int r = 1; r < H; r *= 2)
      for (int j = 0; j < H; j += 2 * r) {
        int step = H / (2 * r);
        for (int i = 0; i < r; i++) {
          C t = roots[i * step] * a[j + r + i], s = a[j + i];
          a[j + i] = s + t;
          a[j + r + i] = {s.x - t.x, s.y - t.y};
        }
      }
    I ans = 0;
    for (auto y : a)
      ans = max(ans, -y.x);
    return ans;
  }
};
void dec(Z z) {
  if (z >= 10)
    dec(z / 10);
  cout << int(z % 10);
}
int main(int argc, char **argv) {
  assert(argc == 2);
  ifstream f(argv[1]);
  int K, M;
  C u, r;
  f >> K >> M >> u.x >> u.y >> r.x >> r.y;
  assert(f && K > 0 && K < H / 2 && M > 0 && M <= 4096);
  Grid grid(r);
  vector<Power> rad(N);
  vector<Line> a(M);
  vector<C> z(N);
  for (int j = 1; j < N; j++)
    rad[j].read(f);
  for (auto &e : a)
    e.read(f, K);
  C w{P, 0};
  for (int k = 1; k <= K; k++) {
    w = w * u;
    C b{P, 0};
    z[0] = C{P / T, 0};
    for (int j = 1; j < N; j++) {
      b = w * b;
      z[j] = rad[j].incr() * z[j - 1] + C{b.x >> 16, b.y >> 16};
    }
    for (auto &e : a)
      e.incr(z.data(), b, k);
    if (k % 1000 == 0)
      cerr << "mode " << k << "\n";
  }
  int n = 0;
  for (auto &e : a) {
    Z dd = 0, sz = 0;
    for (int k = 1; k <= K; k++) {
      I t = ampl(e.coeff[k]);
      dd += Z(k) * k * t;
      sz += t;
    }
    assert(sz <= P / 4);
    auto q = e.coeff;
    I v = grid.calc(q);
    cout << v << " ";
    dec(dd);
    cout << " ";
    dec(sz);
    cout << "\n";
    if (++n % 160 == 0)
      cerr << "line " << n << "\n";
  }
}
