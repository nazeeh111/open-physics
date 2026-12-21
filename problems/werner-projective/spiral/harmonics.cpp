// Normalized solid harmonics, using the orthogonal isometric embedding into
// V_{l-1} x V_1.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
using namespace std;
using I = int64_t;
using Z = __int128_t;
constexpr int N = 49152, A = 58, T = 42, L = 70, d = 265;
constexpr I P = I(1) << A, S = I(1) << T;
using Row = array<int32_t, d>;
constexpr int deg[] = {1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 25};
struct C {
  I x = 0, y = 0;
};
I mul(I x, I y) { return I(Z(x) * y >> A); }
C operator+(C a, C b) { return {a.x + b.x, a.y + b.y}; }
C operator*(I a, C b) { return {mul(a, b.x), mul(a, b.y)}; }
C operator*(C a, C b) {
  return {I((Z(a.x) * b.x - Z(a.y) * b.y) >> A),
          I((Z(a.x) * b.y + Z(a.y) * b.x) >> A)};
}
C conj(C b) { return {b.x, -b.y}; }
void emit(Z v) {
  if (v < 0) {
    cout << '-';
    v = -v;
  }
  if (v > 9)
    emit(v / 10);
  cout << int(v % 10);
}
template <class U> U take(istream &f) {
  U a;
  f.read((char *)&a, sizeof(a));
  assert(f);
  return a;
}
struct Level {
  I b[2]{}, p[L + 1]{}, q[L + 1]{}, r[L + 1]{};
  int pos = -1;
  I sum[L * 2 + 1]{};
  Z ss[2]{};
  I residual[51]{};
  void coefficients(istream &f, int l) {
    for (auto &z : b)
      z = take<I>(f);
    for (int j = 0; j <= l; j++) {
      p[j] = take<I>(f);
      q[j] = take<I>(f);
      r[j] = take<I>(f);
    }
  }
  void step(C x, I z, C *cur, C *next, int l) {
    for (int m = 0; m <= l; m++) {
      C a = (m == 0 ? (-P) * conj(cur[1]) : cur[m - 1]);
      C y = (-p[m]) * (x * a) + q[m] * (z * cur[m]) +
            r[m] * (conj(x) * cur[m + 1]);
      assert(abs(y.x) <= P + 100000000000LL && abs(y.y) <= P + 100000000000LL);
      if (!m) {
        assert(abs(y.y) < 5);
        y.y = 0;
      }
      next[m] = y;
    }
  }
  void add(C *cur, int l, const Row &row, int side) {
    for (int m = 0; m <= l; m++) {
      for (int j = 0; j <= int(m > 0); j++) {
        int idx = m + j * l;
        I val = mul(b[m > 0], (j ? cur[m].y : cur[m].x)) >> (A - T);
        if (!side && (l % 2 == 0)) {
          assert(abs(val) <= 12 * S);
          sum[idx] += val;
        }
        if (pos >= 0) {
          I e = val - I(row[pos + idx]) * (S / 32768);
          if (abs(e) > S / 64) {
            cerr << "side " << side << " degree " << l << " index " << idx
                 << " expected " << double(val) / S << " stored "
                 << double(row[pos + idx]) / 32768 << "\n";
            abort();
          }
          ss[side] += Z(e) * e;
          residual[idx] = e;
        }
      }
    }
  }
};
#ifdef NDEBUG
#error This checker requires assertions
#endif
int main() {
  ifstream f("points", ios::binary), h("left", ios::binary),
      g("right", ios::binary);
  ofstream eout[] = {ofstream("delta-a", ios::binary),
                     ofstream("delta-b", ios::binary)};
  assert(f && h && g);
  Level lev[L + 1];
  int m = 0;
  for (int i : deg) {
    lev[i].pos = m;
    m += 2 * i + 1;
  }
  assert(m == d);
  for (int l = 1; l <= L; l++)
    lev[l].coefficients(f, l);
  for (int i = 0; i < N; i++)
    for (int side = 0; side < 2; side++) {
      auto row = take<Row>(side ? g : h);
      C p = take<C>(f);
      I z = take<I>(f);
      assert(abs(p.x) <= P && abs(p.y) <= P && abs(z) <= P);
      C u[L + 2]{}, v[L + 2]{};
      C *cur = u;
      C *next = v;
      cur[0] = {P, 0};
      for (int l = 1; l <= (side ? 25 : L); l++) {
        lev[l].step(p, z, cur, next, l);
        swap(cur, next);
        if (!side || lev[l].pos >= 0)
          lev[l].add(cur, l, row, side);
        if (lev[l].pos >= 0 && l <= 11)
          for (int k = 0; k <= 2 * l; k++) {
            I a = lev[l].residual[k] >> 10;
            assert(abs(a) < (I(1) << 22));
            int32_t w = int32_t(a);
            eout[side].write((char *)&w, 4);
          }
      }
    }
  assert(f.peek() == EOF && g.peek() == EOF && h.peek() == EOF && eout[0] &&
         eout[1]);
  for (int l = 1; l <= L; l++) {
    auto &r = lev[l];
    if (!(l % 2)) {
      cout << "even " << l;
      for (int i = 0; i <= 2 * l; i++)
        cout << " " << r.sum[i];
      cout << "\n";
    }
    if (r.pos >= 0) {
      cout << "err " << l << " ";
      emit(r.ss[0]);
      cout << " ";
      emit(r.ss[1]);
      cout << "\n";
    }
  }
}
