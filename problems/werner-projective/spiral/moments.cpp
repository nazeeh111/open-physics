// Dot products for the two feature tables and the table errors.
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
#error Assertions required
#endif
using I = int64_t;
using U = uint64_t;
using Z = __int128_t;
constexpr int n = 49152, d = 265;
constexpr I unit = I(n) << 30;
I signed_word(U x) { return bit_cast<I>(x); }
void countz(Z t) {
  assert(t >= 0);
  if (t > 9)
    countz(t / 10);
  cout << int(t % 10);
}
template <int m> using V = array<int32_t, m>;
template <int m> using Table = vector<V<m>>;
template <int m> Table<m> read(const string &name, int bound) {
  static_assert(endian::native == endian::little);
  Table<m> rows(n);
  ifstream in(name, ios::binary);
  assert(in);
  in.read((char *)rows.data(), size_t(n) * m * 4);
  assert(in && in.peek() == EOF && Z(bound) * bound * n < (Z(1) << 62));
  for (auto &r : rows)
    for (auto a : r)
      assert(-bound < a && a < bound);
  return rows;
}
template <int m> void gram(const string &name, int bound) {
  auto a = read<m>(name, bound);
  vector<array<U, m>> g(m);
  for (int k = 0; k < n; k++) {
    const auto &r = a[k];
    for (int i = 0; i < m; i++) {
      I f = r[i];
      for (int j = 0; j <= i; j++)
        g[i][j] += U(f * r[j]);
    }
  }
  for (int i = 0; i < m; i++) {
    for (int j = 0; j <= i; j++) {
      g[j][i] = g[i][j];
      cout << signed_word(g[i][j]) << ' ';
    }
    cout << "\n";
  }
  if constexpr (m == d) {
    for (int i = 0; i < m; i++) {
      g[i][i] -= unit;
      for (auto x : g[i]) {
        I y = signed_word(x);
        assert(-(I(1) << 36) < y && y < (I(1) << 36));
      }
    }
    vector<array<I, m>> h(m);
    for (int i = 0; i < m; i++)
      for (int j = 0; j <= i; j++) {
        Z w = 0;
        for (int k = 0; k < m; k++)
          w += Z(signed_word(g[i][k])) * signed_word(g[j][k]);
        h[i][j] = h[j][i] = I(w >> 26);
        assert(abs(h[i][j]) < (I(1) << 51));
      }
    Z upper = 0;
    for (int i = 0; i < m; i++) {
      Z row = 0;
      for (int j = 0; j < m; j++) {
        Z w = 0;
        for (int k = 0; k < m; k++)
          w += Z(h[i][k]) * h[j][k];
        row += (w < 0 ? -w : w);
      }
      upper = max(upper, row);
    }
    countz(upper);
    cout << "\n";
  }
}
array<I, d> products(string name, int side, int cnt) {
  array<I, d> first{};
  auto rows = read<d>(name, 240000);
  ifstream f("signs", ios::binary);
  assert(f);
  static constexpr int size = n / 8;
  array<unsigned char, size> x{};
  for (int t = 0; t < cnt; t++) {
    f.seekg((t * 2 + side) * size, ios::beg);
    f.read((char *)x.data(), size);
    assert(f);
    array<U, d> b{};
    for (int i = 0; i < n; i++) {
      I s = 1 - 2 * ((x[i / 8] >> (7 - i % 8)) & 1);
      for (int j = 0; j < d; j++)
        b[j] += U(s * rows[i][j]);
    }
    if (!t)
      for (int j = 0; j < d; j++)
        first[j] = signed_word(b[j]);
    for (auto y : b)
      cout << signed_word(y) << ' ';
    cout << "\n";
  }
  return first;
}
void responses(const string &name, int side, array<I, d> other) {
  auto rows = read<d>(name, 240000);
  ifstream f("signs", ios::binary);
  assert(f);
  f.seekg(side * (n / 8));
  const int dim[] = {3, 7, 11, 15, 19, 23, 27, 31, 35, 43, 51};
  const I coefficient[] = {10000000, -6795963, 4889024, -2512732,
                           828163,   -66385,   -94595,  47987,
                           -17282,   -13519,   -1155};
  int j = 0;
  for (int a = 0; a < 11; a++)
    for (int r = 0; r < dim[a]; r++)
      other[j++] *= coefficient[a];
  assert(j == d);
  Z m = Z(1) << 100;
  for (int i = 0; i < n; i += 8) {
    int b = f.get();
    assert(b >= 0);
    for (int h = 0; h < 8; h++) {
      Z y = 0;
      for (int u = 0; u < d; u++)
        y += Z(rows[i + h][u]) * other[u];
      if (b & (128 >> h))
        y = -y;
      m = min(m, y);
    }
  }
  assert(m == (side ? 11174118902330334LL : 59026164234330758LL));
  cerr << "Minimum signed field " << side << " " << I(m) << "\n";
}
int main(int argc, char **argv) {
  assert(argc == 2);
  int cnt = stoi(argv[1]);
  if (cnt == 0) {
    gram<d>("left", 240000);
    gram<d>("right", 240000);
    gram<78>("delta-a", 1 << 22);
    gram<78>("delta-b", 1 << 22);
  } else {
    assert(0 < cnt && cnt < 8192);
    auto a = products("left", 0, cnt);
    auto b = products("right", 1, cnt);
    responses("left", 0, b);
    responses("right", 1, a);
  }
  assert(cout.good());
}
