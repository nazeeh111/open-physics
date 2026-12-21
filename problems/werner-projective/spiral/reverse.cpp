// Second coordinate and moment calculation. 116-bit fixed point, order first.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
using W = __int128_t;
using L = int64_t;
using J = int32_t;
constexpr int levels[11] = {1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 25};
constexpr int n = 49152, k = 265;
constexpr W P = W(1) << 116, mask = (W(1) << 58) - 1;
constexpr L M = L(1) << 25, D = 10000000;
template <class T> T get(istream &f) {
  T t;
  f.read((char *)&t, sizeof(t));
  assert(f);
  return t;
}
W positive(W t) { return t < 0 ? -t : t; }
void print(W n) {
  if (n < 0) {
    cout << '-';
    n = -n;
  }
  if (n >= 10)
    print(n / 10);
  cout << int(n % 10);
}
inline W product(W x, W y) {
  assert(positive(x) <= 24 * P && positive(y) <= 24 * P);
  W a = x >> 58, b = x & mask, c = y >> 58, d = y & mask;
  return a * c + ((a * d + c * b + ((b * d) >> 58)) >> 58);
}
struct Input {
  W diag[71]{}, scale[71][2]{}, a[71][71]{}, b[71][71]{};
  L root, base[26]{}, up[26][26]{}, dn[26][26]{};
  int block[71];
  Input(istream &f) {
    for (int l = 1; l <= 70; l++) {
      diag[l] = get<W>(f);
      scale[l][0] = get<W>(f);
      scale[l][1] = get<W>(f);
      for (int m = 0; m < l; m++) {
        a[l][m] = get<W>(f);
        b[l][m] = get<W>(f);
      }
    }
    root = get<L>(f);
    for (int l = 1; l <= 25; l++) {
      base[l] = -get<L>(f);
      for (int m = 0; m < l; m++) {
        up[l][m] = get<L>(f);
        dn[l][m] = get<L>(f);
      }
    }
    fill_n(block, 71, -1);
    int j = 0;
    for (int i : levels) {
      block[i] = j;
      j += 2 * i + 1;
    }
    assert(j == k);
  }
};
using Point = array<J, 3>;
using Row = array<J, k>;
using Diff = array<J, 78>;
W rootfloor(W u) {
  assert(0 < u && u < (W(1) << 124));
  W a = W(1) << 62;
  while (true) {
    W b = (a + u / a) / 2;
    if (b >= a) {
      assert(a * a <= u && u < (a + 1) * (a + 1));
      return a;
    }
    a = b;
  }
}
struct Moments {
  W sum[71][141]{}, errors[2][71]{}, v[2][k][7]{};
  static L narrow(L a, L b) {
    assert(positive(a) * positive(b) < (W(1) << 62));
    return ((a * b >> 24) + 1) >> 1;
  }
  void row(const Input &t, Point pt, Row &out, int s) {
    L x[3];
    L norm = 0;
    for (int j = 0; j < 3; j++) {
      L a = pt[j];
      assert(abs(a) <= D);
      x[j] = (a * M + D * M + D / 2) / D - M;
      norm += a * a;
    }
    assert(norm > 0 && norm <= D * D);
    L a[2][26][26]{};
    a[0][0][0] = M;
    for (int l = 1; l <= 25; l++) {
      for (int z = 0; z < 2; z++) {
        L f = narrow(a[z][l - 1][l - 1], x[0]);
        L g = narrow(a[1 - z][l - 1][l - 1], x[1]);
        a[z][l][l] = narrow(f + (2 * z - 1) * g, t.base[l]);
        for (int m = 0; m < l; m++) {
          L q = narrow(a[z][l - 1][m], x[2]);
          a[z][l][m] = narrow(q, t.up[l][m]) -
                       (m < l - 1 ? narrow(a[z][l - 2][m], t.dn[l][m]) : 0);
        }
        if (t.block[l] >= 0) {
          for (int m = z; m <= l; m++) {
            L h = m == 0 ? a[z][l][m] : narrow(t.root, a[z][l][m]);
            assert(abs(h) < 16 * M);
            out[t.block[l] + m + z * l] = J(((h >> 9) + 1) >> 1);
          }
        }
      }
    }
    L b = 0;
    for (int j = 0; j < 3; j++)
      b += L(out[j]) * out[j];
    assert(256 <= b && b < (L(1) << 32));
    W r = rootfloor(W(b) << 88);
    W coord[3];
    for (int j = 0; j < 3; j++)
      coord[j] = W(out[j]) * (W(1) << 92) / r;
    for (int j = 0; j < k; j++) {
      assert(abs(out[j]) < 240000);
      for (int u = 0; u < 3; u++) {
        v[s][j][u] += L(pt[u]) * out[j];
        v[s][j][3 + u] += coord[u] * out[j];
      }
      v[s][j][6] += abs(out[j]);
    }
  }
  void angular(const Input &t, const array<W, 3> &p, const Row &out, int side,
               Diff &err) {
    W re = P, im = 0;
    int top = side ? 25 : 70;
    for (int m = 0; m <= top; m++) {
      if (m) {
        auto r = product(p[0], re) - product(p[1], im);
        auto i = product(p[1], re) + product(p[0], im);
        re = -product(t.diag[m], r);
        im = -product(t.diag[m], i);
      }
      for (int c = 0; c <= int(m != 0); c++) {
        W prev = 0, now = c ? im : re;
        for (int l = m; l <= top; l++) {
          if (l > m) {
            W z = product(p[2], now);
            W y = product(t.a[l][m], z) - product(t.b[l][m], prev);
            prev = now;
            now = y;
          }
          assert(positive(now) <= 2 * P);
          if (l == 0)
            continue;
          const int ix = m + c * l;
          if (!side && l % 2 == 0)
            sum[l][ix] += product(now, t.scale[l][m != 0]) >> 75;
          if (t.block[l] != -1) {
            const int j = t.block[l] + ix;
            W diff = (product(now, t.scale[l][m != 0]) >> 75) -
                     W(out[j]) * (L(1) << 26);
            assert(positive(diff) < (W(1) << 35));
            errors[side][l] += diff * diff;
            if (l <= 11) {
              assert(positive(diff) < (W(1) << 32));
              err[j] = J((diff + 512) >> 10);
            }
          }
        }
      }
    }
  }
};
int main() {
  static_assert(endian::native == endian::little);
  ifstream f("independent", ios::binary);
  Input coeff(f);
  Moments data;
  ofstream t0("xalt", ios::binary), t1("yalt", ios::binary);
  ofstream z0("uerr", ios::binary), z1("verr", ios::binary);
  for (int j = 0; j < n; j++)
    for (int s = 0; s < 2; s++) {
      auto x = get<array<W, 3>>(f);
      auto h = get<Point>(f);
      Row row{};
      Diff e{};
      data.row(coeff, h, row, s);
      data.angular(coeff, x, row, s, e);
      (s ? t1 : t0).write((char *)row.data(), 4 * k);
      (s ? z1 : z0).write((char *)e.data(), 4 * 78);
    }
  assert(f.peek() == EOF && t0 && t1 && z0 && z1);
  for (int l = 2; l <= 70; l += 2) {
    for (int m = 0; m <= 2 * l; m++) {
      print(data.sum[l][m]);
      cout << " ";
    }
    cout << "\n";
  }
  for (int j : levels) {
    for (int t = 0; t < 2; t++) {
      print(data.errors[t][j]);
      cout << " ";
    }
    cout << "\n";
  }
  for (auto &a : data.v)
    for (auto &row : a) {
      for (W z : row) {
        print(z);
        cout << " ";
      }
      cout << "\n";
    }
}
