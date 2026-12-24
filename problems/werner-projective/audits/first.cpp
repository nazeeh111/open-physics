// The zero and minus-one coefficients of exp(2 i q) by Laurent arithmetic.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
using I = long long;
using W = __int128;
constexpr I T = 1LL << 60;
constexpr int K = 24, M = 161, N = K * M;
struct A {
    I r = 0, s = 0;
};
struct B {
    W r = 0, s = 0;
};
I fit(W v) {
    assert(v >= -W(4) * T && v <= W(4) * T);
    return I(v);
}
int main() {
    for (int p = 0; p < 62; ++p) {
        std::vector<A> ang(2 * M + 1), terms(2 * N + 1);
        std::vector<B> temp(2 * N + 1);
        W l = 0;
        for (int k = 3; k <= M; k += 2) {
            I a, b;
            assert(std::cin >> a >> b);
            ang[M + k] = {b, a};
            ang[M - k] = {-b, a};
            l += 2 * (std::abs(a) + std::abs(b));
        }
        // Exact 2q Fourier L1 norm below 2. Paired with the per-term
        // bound of 4*T in fit(), any accumulation has modulus < 8*T^2.
        assert(l < 2 * T);
        terms[N].r = T;
        A z{T, 0}, s{};
        // Keep all frequencies of (2 i q)^j / j!, rounding both
        // components toward zero. Only even terms have a constant
        // coefficient, and only odd terms contribute to order -1.
        for (int j = 1; j <= K; j++) {
            int h = (j - 1) * M;
            for (int k = -h; k <= h; k += 2) {
                A a = terms[k + N];
                if (!a.r && !a.s)
                    continue;
                for (int v = -M; v <= M; v += 2) {
                    A b = ang[v + M];
                    auto &c = temp[k + v + N];
                    c.r += W(a.r) * b.r - W(a.s) * b.s;
                    c.s += W(a.s) * b.r + W(a.r) * b.s;
                }
            }
            for (int k = -M * j; k <= M * j; k += 2) {
                auto &t = temp[k + N];
                terms[k + N] = {fit(t.r / (W(j) * T)), fit(t.s / (W(j) * T))};
                t = {};
            }
            if (j % 2) {
                s.r += terms[N - 1].r;
                s.s += terms[N - 1].s;
            } else {
                z.r += terms[N].r;
                z.s += terms[N].s;
            }
        }
        assert(!z.s);
        std::cout << s.s << " " << -s.r << " " << T + z.r << "\n";
    }
}
