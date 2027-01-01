// All labelled simple graphs on seven vertices. No symmetry assumption on a code.
#include <array>
#include <cstdint>
#include <iostream>

using Bits = std::array<bool, 128>;
using Adj = std::array<unsigned, 7>;
using Count = std::array<std::uint64_t, 4>;
struct Label { unsigned shift, sign; };
static Bits odd{};

static bool works(const Bits& hit, const unsigned *holes, unsigned n,
                  unsigned a, unsigned b) {
    unsigned sector[127], used = 0;
    for (unsigned j = 0; j < n; ++j) {
        unsigned h = holes[j];
        if (odd[h & a] || odd[h & b]) continue;
        for (unsigned i = 0; i < used; ++i)
            if (!hit[h ^ sector[i]]) return false;
        sector[used++] = h;
    }
    return true;
}

static unsigned classify(const Adj& g) {
    Label single[7][3]{};
    Bits hit{}, diagonal{};
    auto add = [&](Label z) {
        hit[z.shift] = true;
        if (z.shift == 0) diagonal[z.sign] = true;
    };
    for (unsigned i = 0; i != 7; ++i) {
        unsigned e = 1u << i;
        single[i][0] = {e, 0};             // Z
        single[i][1] = {g[i], e};          // X
        single[i][2] = {g[i]^e, e};        // Y up to phase
        for (auto x : single[i]) {
            add(x);
            for (unsigned j = 0; j < i; ++j)
                for (auto y : single[j]) add({x.shift^y.shift, x.sign^y.sign});
        }
    }
    unsigned holes[127], chars[127], n = 0, t = 0;
    for (unsigned i = 1; i != 128; ++i) {
        if (!hit[i]) holes[n++] = i;
        if (diagonal[i]) chars[t++] = i;
    }
    if (works(hit, holes, n, 0, 0)) return 0;
    for (unsigned i = 0; i != t; ++i)
        if (works(hit, holes, n, chars[i], 0)) return 1;
    for (unsigned i = 0; i < t; ++i)
        for (unsigned j = i+1; j < t; ++j)
            if (diagonal[chars[i]^chars[j]] && works(hit, holes, n, chars[i], chars[j]))
                return 2;
    return 3;
}

int main() {
    for (unsigned i = 1; i < 128; ++i) odd[i] = (odd[i/2] != bool(i & 1));
    Count tally{};
    for (unsigned mask = 0; mask < (1u << 21); ++mask) {
        Adj g{};
        unsigned n = 0, edges = 0;
        for (unsigned j = 1; j < 7; ++j)
            for (unsigned i = 0; i < j; ++i) {
                if (mask & (1u << n)) {
                    g[i] |= 1u << j;
                    g[j] |= 1u << i;
                    ++edges;
                }
                ++n;
            }
        unsigned k = classify(g);
        if ((k == 3) != (edges < 2)) {
            std::cerr << "unexpected graph " << mask << '\n';
            return 1;
        }
        ++tally[k];
    }
    for (auto n : tally) std::cout << n << '\n';
}
