#ifdef NDEBUG
#error Assertions required
#endif
// Real modal recursion in centered phases with a decimation-in-frequency cosine
// evaluation.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
using Z = __int128_t;
struct C {
  I x, y;
};
constexpr int H = 16384, N = 49152;
constexpr I P = I(1) << 60;
inline I prod(I x, I y) { return I((Z(x) * y + P / 2) >> 60); }
inline C turn(C a, C b) {
  return {I((Z(a.x) * b.x - Z(a.y) * b.y + P / 2) >> 60),
          I((Z(a.x) * b.y + Z(a.y) * b.x + P / 2) >> 60)};
}
struct Pow {
  I base = 0, v = P;
  void read(istream &f) {
    f >> base;
    assert(f && base >= 0 && base <= P);
  }
  I next() { return v = prod(v, base); }
};
struct Endpoint {
  int j;
  Pow m, u;
  void read(istream &f) {
    f >> j;
    assert(f && 0 <= j && j <= N);
    m.read(f);
    u.read(f);
  }
  I eval(const vector<I> &l, const vector<I> &r) {
    return prod(m.next(), l[j]) + prod(u.next(), r[j]);
  }
};
void dec(Z z) {
  assert(z >= 0);
  if (z >= 10)
    dec(z / 10);
  cout << int(z % 10);
}
struct Panel {
  Endpoint low, high;
  Pow q;
  vector<I> cv;
  void read(istream &f, int K) {
    low.read(f);
    high.read(f);
    q.read(f);
    cv.resize(K);
  }
  void add(const vector<I> &l, const vector<I> &r, int k) {
    I h = q.next(), s = low.eval(l, r) + high.eval(l, r);
    cv[k - 1] = I((Z(h) * s * 2 / (P + prod(h, h))) / k);
  }
  void finish(const vector<C> &u) {
    vector<C> y(H);
    Z d = 0, sz = 0;
    for (int k = 1; k <= int(cv.size()); k++) {
      I x = cv[k - 1];
      y[k].x = x;
      d += Z(k) * k * abs(x);
      sz += abs(x);
    }
    assert(sz <= (P >> 2));
    for (int r = H / 2; r > 0; r /= 2) {
      int s = H / (r * 2);
      for (int j = 0; j < H; j += r * 2)
        for (int i = 0; i < r; i++) {
          auto a = y[j + i], b = y[j + i + r];
          y[j + i] = {a.x + b.x, a.y + b.y};
          y[j + i + r] = turn(C{a.x - b.x, a.y - b.y}, u[i * s]);
        }
    }
    I high = 0;
    for (auto z : y)
      high = max(high, -z.x);
    cout << high << " ";
    dec(d);
    cout << " ";
    dec(sz);
    cout << "\n";
  }
};
int main(int argc, char **argv) {
  assert(argc == 2);
  ifstream f(argv[1]);
  int K, M;
  f >> K >> M;
  assert(f && K >= 1 && K < H / 2 && M > 0 && M < 4096);
  vector<C> u(H / 2), t(N), x(N, C{P, 0});
  for (auto &v : u)
    f >> v.x >> v.y;
  for (auto &v : t)
    f >> v.x >> v.y;
  vector<Pow> a(N + 1);
  for (int j = 1; j < N; j++)
    a[j].read(f);
  vector<Panel> p(M);
  for (auto &q : p)
    q.read(f, K);
  vector<I> l(N + 1), r(N + 1);
  for (int k = 1; k <= K; k++) {
    for (int j = 0; j < N; j++) {
      auto &w = x[j];
      w = turn(t[j], w);
      l[j + 1] = ((w.x + 32768) >> 16) + prod(a[j].next(), l[j]);
    }
    for (int j = N - 1; j >= 0; j--)
      r[j] = ((x[j].x + 32768) >> 16) + prod(a[j + 1].v, r[j + 1]);
    for (auto &q : p)
      q.add(l, r, k);
    if (k % 1000 == 0)
      cerr << "order " << k << endl;
  }
  int i = 0;
  for (auto &q : p) {
    q.finish(u);
    if (++i % 256 == 0)
      cerr << "panel " << i << endl;
  }
}
