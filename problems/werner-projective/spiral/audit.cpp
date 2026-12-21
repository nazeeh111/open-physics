// Independent column products, positive definiteness and signed Walsh sums.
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
#ifdef NDEBUG
#error assertions required
#endif
using W = __int128_t;
using Int = int64_t;
using Entry = int32_t;
const int n = 49152, k = 265;
constexpr Int c0 = Int(n) << 30;
void show(W x) {
  if (x < 0) {
    cout << '-';
    x = -x;
  }
  if (x > 9)
    show(x / 10);
  cout << int(x % 10);
}
W absval(W x) { return x < 0 ? -x : x; }
template <int d> using Word = array<Entry, d>;
template <int d> using Data = vector<Word<d>>;
template <int d> using Form = vector<array<Int, d>>;
template <int d> Data<d> load(string s, int bound) {
  ifstream f(s, ios::binary);
  Data<d> x(n);
  f.read((char *)x.data(), n * d * 4);
  assert(f && f.peek() == EOF);
  assert(W(bound) * bound * n < (W(1) << 62));
  for (auto &row : x)
    for (auto v : row)
      assert(abs(v) < bound);
  return x;
}
template <int d> Form<d> matrix(const Data<d> &x) {
  vector<vector<Entry>> a(d, vector<Entry>(n));
  for (int j = 0; j < n; j++)
    for (int i = 0; i < d; i++)
      a[i][n - 1 - j] = x[j][i];
  Form<d> h(d);
  for (int i = 0; i < d; i++)
    for (int j = i; j < d; j++) {
      uint64_t r = 0;
      const Entry *b = a[i].data(), *c = a[j].data();
      for (int t = 0; t < n; t++)
        r += uint64_t(Int(b[t]) * c[t]);
      h[i][j] = h[j][i] = bit_cast<Int>(r);
    }
  return h;
}
Int lowroot(W a) {
  assert(a > 0 && a < (W(1) << 94));
  Int x = 0;
  for (int j = 46; j >= 0; j--) {
    Int v = x + (Int(1) << j);
    if (W(v) * v <= a)
      x = v;
  }
  return x;
}
void positive(const Form<k> &g, int s) {
  // Prove (floor(0.00024 c0) I + s (G - c0 I)) positive.
  constexpr W unit = W(1) << 32, margin = W(1) << 44;
  const Int delta = 24 * c0 / 100000;
  vector<array<Int, k>> L(k);
  vector<W> gaps(k);
  for (int i = 0; i < k; i++)
    for (int j = 0; j <= i; j++) {
      W h = i == j ? delta + s * (g[i][i] - c0) : s * g[i][j];
      W t = h * unit;
      for (int a = 0; a < j; a++)
        t -= W(L[i][a]) * L[j][a];
      if (i == j) {
        L[i][j] = lowroot(t - margin);
        assert(L[i][j] > 0);
      } else {
        W q = t / L[j][j];
        assert(absval(q) < (W(1) << 47));
        L[i][j] = Int(q);
      }
      W residue = t - W(L[i][j]) * L[j][j];
      if (i == j)
        gaps[i] += residue;
      else {
        gaps[i] -= absval(residue);
        gaps[j] -= absval(residue);
      }
    }
  assert(*min_element(gaps.begin(), gaps.end()) > 0);
  show(*min_element(gaps.begin(), gaps.end()));
  cout << " ";
}
void energy(const Form<k> &g, const Data<k> &x) {
  for (int s : {1, -1})
    positive(g, s);
  Int norm = 0;
  for (auto &v : x)
    norm = max(norm, Int(v[0]) * v[0] + Int(v[1]) * v[1] + Int(v[2]) * v[2]);
  cout << norm << "\n";
  for (int i = 0; i < 3; i++) {
    for (auto t : g[i])
      cout << t << " ";
    cout << "\n";
  }
}
vector<array<Int, k>> signatures(const Data<k> &x, int side,
                                 const vector<unsigned char> &data) {
  constexpr int block = n / 8;
  int cnt = int(data.size() / (2 * block));
  vector<array<Int, k>> u(cnt);
  array<Word<k>, 256> small{};
  for (int j = 0; j < block; j++) {
    small[0].fill(0);
    for (int h = 0; h < 8; h++)
      for (int t = 0; t < k; t++)
        small[0][t] += x[8 * j + h][t];
    for (unsigned b = 1; b < 256; b++) {
      const auto &r = x[8 * j + 7 - countr_zero(b)];
      const auto &prv = small[b & (b - 1)];
      for (int t = 0; t < k; t++)
        small[b][t] = prv[t] - 2 * r[t];
    }
    for (int f = 0; f < cnt; f++) {
      const auto &a = small[data[(2 * f + side) * block + j]];
      for (int t = 0; t < k; t++)
        u[f][t] += a[t];
    }
  }
  return u;
}
int main() {
  static_assert(endian::native == endian::little);
  ifstream f("signs", ios::binary | ios::ate);
  assert(f && f.tellg() > 0 && f.tellg() % (n / 4) == 0 &&
         f.tellg() <= 8192 * (n / 4));
  vector<unsigned char> data(f.tellg());
  f.seekg(0);
  f.read((char *)data.data(), data.size());
  assert(f);
  const Int w[11] = {10000000, -6795963, 4889024, -2512732, 828163, -66385,
                     -94595,   47987,    -17282,  -13519,   -1155};
  const int d[11] = {3, 7, 11, 15, 19, 23, 27, 31, 35, 43, 51};
  vector<Int> weight;
  for (int j = 0; j < 11; j++)
    for (int r = 0; r < d[j]; r++)
      weight.push_back(w[j]);
  assert(weight.size() == k);
  Data<k> x[2];
  vector<array<Int, k>> a[2];
  for (int i = 0; i < 2; i++) {
    x[i] = load<k>(i ? "yalt" : "xalt", 240000);
    energy(matrix<k>(x[i]), x[i]);
    auto err = matrix<78>(load<78>(i ? "verr" : "uerr", 1 << 22));
    for (auto &row : err) {
      for (auto u : row)
        cout << u << " ";
      cout << "\n";
    }
    a[i] = signatures(x[i], i, data);
  }
  for (int s = 0; s < 2; s++) {
    W m = W(1) << 100, b = 0;
    for (int j = 0; j < n; j++) {
      W u = 0;
      for (int r = 0; r < k; r++)
        u += W(x[s][j][r]) * a[1 - s][0][r] * weight[r];
      if ((data[s * (n / 8) + (j >> 3)] >> (7 - j % 8)) & 1)
        u = -u;
      m = min(m, u);
      b += u;
    }
    assert(m > 0);
    show(m);
    cout << " ";
    show(b);
    cout << "\n";
  }
  for (size_t i = 0; i < a[0].size(); i++) {
    int l = 0;
    for (int len : d) {
      W u = 0;
      for (int j = 0; j < len; j++, l++)
        u += W(a[0][i][l]) * a[1][i][l];
      show(u);
      cout << " ";
    }
    cout << "\n";
  }
}
