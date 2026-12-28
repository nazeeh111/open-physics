// Enumerate all graph bases. The input proposes label changes, never exclusions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
using Neighbours = array<int, 7>;
using Map = array<int, 128>;
using Four = array<int, 4>;
constexpr int graph_count = 1 << 21;

void check(bool condition, const char* reason) {
    if (!condition) throw runtime_error(reason);
}

int edge(int a, int b) {
    if (a > b) swap(a, b);
    return 1 << (b * (b - 1) / 2 + a);
}

Neighbours decode(int g) {
    Neighbours w{};
    for (int b = 1; b < 7; ++b)
        for (int a = 0; a < b; ++a)
            if (g & edge(a, b)) {
                w[a] |= 1 << b;
                w[b] |= 1 << a;
            }
    return w;
}

// The adjacent transpositions generate all permutations. Each other move
// complements the edges strictly among the neighbours of a single site.
int cover(int root, vector<unsigned char>& used) {
    check(!used[root], "repeated graph orbit");
    vector<int> queue{root};
    used[root] = 1;
    auto add = [&](int x) {
        if (!used[x]) {
            used[x] = 1;
            queue.push_back(x);
        }
    };
    for (size_t t = 0; t < queue.size(); ++t) {
        const int g = queue[t];
        auto w = decode(g);
        for (int i = 0; i < 7; ++i) {
            int h = g;
            for (int a = 0; a < 7; ++a)
                if ((w[i] >> a) & 1)
                    for (int b = 0; b < a; ++b)
                        if ((w[i] >> b) & 1) h ^= edge(a, b);
            add(h);
            if (i == 6) continue;
            h = g;
            for (int a = 0; a < 7; ++a)
                if (a != i && a != i + 1 && (((w[i] ^ w[i + 1]) >> a) & 1))
                    h ^= edge(a, i) | edge(a, i + 1);
            add(h);
        }
    }
    return int(queue.size());
}

using Columns = array<array<int, 3>, 7>;
Columns actions(const Neighbours& w, const Map& s) {
    Columns out;
    for (int i = 0; i < 7; ++i) {
        const int z = 1 << i;
        out[i] = {s[z], s[w[i]], s[z ^ w[i]]};
        sort(out[i].begin(), out[i].end());
    }
    sort(out.begin(), out.end());
    return out;
}

Map read_map(const Neighbours& w, const Columns& wanted) {
    Map s{};
    for (int i = 0; i < 7; ++i) {
        int x;
        check(bool(cin >> x) && x > 0 && x < 128, "map column");
        for (int j = 0; j < (1 << i); ++j) s[j | (1 << i)] = s[j] ^ x;
    }
    check(find(s.begin() + 1, s.end(), 0) == s.end(), "singular map");
    check(actions(w, s) == wanted, "map does not preserve site triples");
    return s;
}

// Translate one of the four points to zero. The least sorted result is
// the representative. The orbit has exactly four elements before sorting
// by the choice of origin, because the xor of all four points is nonzero.
int key(int a, int b, int c) { return (a << 14) | (b << 7) | c; }

int translate(int a, int b, int c) {
    int best = 1 << 21;
    for (int i = 0; i < 4; ++i) {
        int u = min({a, b, c}), w = max({a, b, c});
        best = min(best, key(u, a ^ b ^ c ^ u ^ w, w));
        // In the next order the old second point is the origin.
        int x = a;
        a ^= b;
        b = c ^ x;
        c = x;
    }
    return best;
}

vector<int> supports() {
    vector<int> out;
    for (int a = 1; a < 128; ++a)
        for (int b = a + 1; b < 128; ++b)
            for (int c = b + 1; c < 128; ++c)
                if ((a ^ b ^ c) && key(a,b,c) == translate(a,b,c))
                    out.push_back(key(a,b,c));
    check(out.size() == 82677, "translation count");
    return out;
}

// Reject a word fixed by a check of weight one or two. The identity
// is excluded. Every row of the graph stabilizer has label (p,Gp).
vector<int> small_checks(const Neighbours& w) {
    vector<int> out;
    Map t{};
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < (1 << i); ++j) {
            int p = j | (1 << i);
            t[p] = t[j] ^ w[i];
            if (__builtin_popcount(unsigned(p | t[p])) <= 2) out.push_back(p);
        }
    return out;
}

int main() {
    int g, maps, graphs = 0, labelled = 0, reps = 0, tested = 0;
    vector<unsigned char> used(graph_count);
    const auto normalized = supports();
    vector<int> lookup(graph_count, -1);
    for (int i = 0; i < int(normalized.size()); ++i) lookup[normalized[i]] = i;
    Map identity{};
    for (int i = 0; i < 128; ++i) identity[i] = i;
    while (cin >> g) {
        check(bool(cin >> maps) && 0 <= maps && maps <= 100, "map count");
        check(0 <= g && g < graph_count, "graph range");
        int size = cover(g, used);
        ++graphs;
        labelled += size;
        auto w = decode(g);
        vector<Map> sym;
        for (int i = 0; i < maps; ++i) sym.push_back(read_map(w, actions(w,identity)));
        auto small = small_checks(w);
        vector<unsigned char> seen(normalized.size());
        int count = 0, kept = 0;
        vector<int> queue;
        for (int i = 0; i < int(normalized.size()); ++i) {
            if (seen[i]) continue;
            ++count;
            int x = normalized[i];
            int a = x >> 14, b = (x >> 7) & 127, c = x & 127;
            bool bad = false;
            for (int p : small)
                if (!__builtin_parity(unsigned(p & a)) &&
                    !__builtin_parity(unsigned(p & b)) &&
                    !__builtin_parity(unsigned(p & c))) bad = true;
            if (!bad) {
                cout << g << ' ' << a << ' ' << b << ' ' << c << '\n';
                ++kept;
            }
            queue.clear();
            queue.push_back(x);
            seen[i] = 1;
            for (size_t t = 0; t < queue.size(); ++t) {
                int y = queue[t];
                for (auto& s : sym) {
                    int z = translate(s[y >> 14], s[(y >> 7) & 127], s[y & 127]);
                    int j = lookup[z];
                    check(j >= 0, "map left support list");
                    if (!seen[j]) {
                        seen[j] = 1;
                        queue.push_back(z);
                    }
                }
            }
        }
        reps += count;
        tested += kept;
        cerr << g << ' ' << size << ' ' << count << ' ' << kept << '\n';
    }
    check(cin.eof(), "graph input");
    check(labelled == graph_count && graphs == 59, "graph coverage");
    check(reps == 106411 && tested == 47577, "support counts");
    cerr << "graphs " << labelled << ", representatives " << reps
         << ", with no small check " << tested << '\n';
}
