// Row-by-row reconstruction of the 49152-setting Bell matrix.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Z = __int128_t;
using I = int64_t;
using A = int32_t;
static_assert(endian::native == endian::little && sizeof(I) == 8 &&
              sizeof(A) == 4);
#ifdef NDEBUG
#error need assertions
#endif
constexpr int n = 49152, d = 265, D = 10000000;
constexpr I B = I(1) << 25;
constexpr int levels[11] = {1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 25};
using R = array<A, d>;
using Point = array<A, 3>;
Z absz(Z x) { return x < 0 ? -x : x; }
void emit(Z t) {
  if (t < 0) {
    cout << "-";
    t = -t;
  }
  if (t >= 10)
    emit(t / 10);
  cout << char('0' + t % 10);
}
template <class T> void readv(ifstream &f, T *a, size_t m) {
  f.read((char *)a, sizeof(T) * m);
  assert(f);
}
I rounded(I q, I den) {
  I u = (q + den / 2) / den;
  if (u * den > q + den / 2)
    --u;
  assert(-den <= 2 * (q - u * den) && 2 * (q - u * den) < den);
  return u;
}
I mul(I a, I b) {
  assert(absz(a) * absz(b) < (Z(1) << 62));
  return (a * b + B / 2) >> 25;
}
I root(I a, I b) {
  assert(0 <= a && b > 0);
  Z l = 0, h = Z(64) * B + 1;
  while (l + 1 < h) {
    Z mid = (h + l) >> 1;
    if ((2 * mid - 1) * (2 * mid - 1) * b <= 4 * Z(a) * B * B)
      l = mid;
    else
      h = mid;
  }
  assert((2 * l + 1) * (2 * l + 1) * b > 4 * Z(a) * B * B);
  return I(l);
}
struct Lift {
  I u[26][26]{}, v[26][26]{}, cc[26]{};
  int idx[26];
  I rt;
  Lift() {
    fill_n(idx, 26, -1);
    int start = 0;
    for (int l : levels) {
      idx[l] = start;
      start += 2 * l + 1;
    }
    assert(start == d);
    rt = root(2, 1);
    for (int m = 1; m <= 25; m++)
      cc[m] = -root(2 * m + 1, 2 * m);
    for (int j = 1; j <= 25; j++)
      for (int m = 0; m < j; m++) {
        u[j][m] = root(4 * j * j - 1, j * j - m * m);
        v[j][m] = root((2 * j + 1) * ((j - 1) * (j - 1) - m * m),
                       (2 * j - 3) * (j * j - m * m) > 0
                           ? (2 * j - 3) * (j * j - m * m)
                           : 1);
      }
  }
  void lift(const Point &p, R &row) const {
    I x = rounded(I(p[0]) * B, D), y = rounded(I(p[1]) * B, D),
      z = rounded(I(p[2]) * B, D);
    I real[26] = {B}, imag[26] = {};
    for (int m = 1; m <= 25; m++) {
      real[m] = mul(cc[m], mul(x, real[m - 1]) - mul(y, imag[m - 1]));
      imag[m] = mul(cc[m], mul(y, real[m - 1]) + mul(x, imag[m - 1]));
    }
    for (int m = 0; m <= 25; m++)
      for (int t = 0; t <= int(m > 0); t++) {
        I prev = 0, here = t ? imag[m] : real[m];
        for (int l = m; l <= 25; l++) {
          if (l > m) {
            I a = mul(u[l][m], mul(z, here)) - mul(v[l][m], prev);
            prev = here;
            here = a;
          }
          if (idx[l] >= 0) {
            int pos = idx[l] + m + (t ? l : 0);
            I r = m ? mul(rt, here) : here;
            assert(absz(r) < 64 * B);
            row[pos] = A((r + 512) >> 10);
          }
        }
      }
  }
};

// Round a/sqrt(b) towards zero at 45 binary places.
I component(I a, I b) {
  assert(absz(a) < 60000 && 0 < b && b < (I(1) << 33));
  Z num = Z(a) * a * (Z(1) << 90);
  I u = 0;
  for (int k = 45; k >= 0; k--) {
    I v = u + (I(1) << k);
    if (Z(v) * v * b <= num)
      u = v;
  }
  assert(Z(u + 1) * (u + 1) * b > num);
  return a < 0 ? -u : u;
}
int main() {
  ifstream in("triples", ios::binary);
  ofstream out[] = {ofstream("left", ios::binary),
                    ofstream("right", ios::binary)};
  assert(in && out[0] && out[1]);
  Lift basis;
  Z cent[2][d][7]{};
  for (int i = 0; i < n; i++)
    for (int s = 0; s < 2; s++) {
      Point p;
      readv(in, p.data(), 3);
      I mu = 0;
      for (auto a : p) {
        assert(absz(a) <= D);
        mu += I(a) * a;
      }
      assert(0 < mu && mu <= I(D) * D);
      R y;
      basis.lift(p, y);
      out[s].write((char *)y.data(), d * 4);
      assert(out[s]);
      I m = I(y[0]) * y[0] + I(y[1]) * y[1] + I(y[2]) * y[2];
      I q[3];
      for (int a = 0; a < 3; a++)
        q[a] = component(y[a], m);
      for (int j = 0; j < d; j++) {
        I f = y[j];
        assert(absz(f) < 240000);
        for (int a = 0; a < 3; a++) {
          cent[s][j][a] += f * p[a];
          cent[s][j][a + 3] += Z(f) * q[a];
        }
        cent[s][j][6] += absz(f);
      }
    }
  assert(in.peek() == EOF);
  for (auto &side : cent)
    for (auto &vals : side) {
      for (Z v : vals) {
        emit(v);
        cout << ' ';
      }
      cout << "\n";
    }
}
