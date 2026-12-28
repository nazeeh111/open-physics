// From a translated four-point support to a list of necessary conditions.
// The logical companions are arbitrary complex vectors throughout.
#include "lift.hpp"
#include <set>

using namespace exact;
using namespace std;

namespace {
struct Counters {
    int inputs = 0, product = 0, rotation = 0, means = 0, initial = 0;
    int further = 0, spaces = 0, leaves = 0, nodes = 0;
} total;

struct Error { int x, z, weight, shift; };
struct Graph {
    int name;
    int image[128]{};
    vector<Error> errors;

    explicit Graph(int g) : name(g) {
        require(g >= 0 && g < (1 << 21), "graph");
        int col[7]{};
        for (int j = 1; j < 7; ++j) for (int i = 0; i < j; ++i)
            if (g >> (j*(j-1)/2+i) & 1) {
                col[i] |= 1 << j;
                col[j] |= 1 << i;
            }
        for (int p = 0; p < 128; ++p) {
            for (int j = 0; j < 7; ++j) if (p >> j & 1) image[p] ^= col[j];
            for (int q = 0; q < 128; ++q) {
                int weight = bits(p | q);
                if (weight <= 2) errors.push_back({p,q,weight,image[p]^q});
            }
        }
        require(errors.size() == 211, "error count");
    }
};

struct Check {
    int label, negative, weight;
};

struct Chart {
    const Graph& graph;
    int a, b, c;
    int origin[16]{}, block[128]{}, index[128]{}, character[128]{};
    int spin[8][8]{};
    vector<Check> checks;
    array<Actions, 16> actions{};
    int start[16]{};
    set<System> seen;

    Chart(const Graph& g, int a, int b, int c) : graph(g), a(a), b(b), c(c) {
        require(0 < a && a < b && b < c && c < 128 && (a^b^c), "simplex");
        fill(block, block+128, -1);
        int n = 0;
        for (int i = 0; i < 128; ++i) {
            character[i] = parity(i & a) + 2*parity(i & b) + 4*parity(i & c);
            if (block[i] != -1) continue;
            require(n < 16, "excess blocks");
            origin[n] = i;
            for (int j = 0; j < 8; ++j) {
                int x = i ^ (j&1 ? a:0) ^ (j&2 ? b:0) ^ (j&4 ? c:0);
                require(block[x] == -1, "overlapping blocks");
                block[x] = n;
                index[x] = j;
            }
            ++n;
        }
        require(n == 16, "block count");
        for (int i = 1; i < 128; ++i) if (!character[i]) {
            int mask = 0, weight = bits(i | g.image[i]);
            require(weight > 2, "small check");
            for (int f = 0; f < 16; ++f) if (parity(i & origin[f])) mask |= 1 << f;
            checks.push_back({i,mask,weight});
        }
        require(checks.size() == 15, "check count");
    }

    // Each nontrivial character on the four checks defines a hyperplane.
    // On that hyperplane count the distinct nonidentity axes at every site.
    bool product_axes() const {
        for (int f = 1; f < 16; ++f) {
            bool product = true;
            unsigned axes[7]{};
            for (auto t : checks) if (!(t.negative >> f & 1)) {
                int p = t.label, q = graph.image[p];
                for (int i = 0; i < 7; ++i) {
                    int k = ((p >> i) & 1) + 2 * ((q >> i) & 1);
                    if (k) axes[i] |= 1u << k;
                    if (bits(axes[i]) > 1) { product = false; break; }
                }
                if (!product) break;
            }
            if (product) return true;
        }
        return false;
    }

    bool admissible(int mask) const {
        if (bits(mask) < 4) return false;
        for (auto t : checks) {
            if (!(mask & t.negative)) return false;
            if (t.weight == 3 && !(mask & ~t.negative)) return false;
        }
        return true;
    }

    // Return true only for a pair of single-site rotations which can
    // cancel one of the four nonzero reference amplitudes.
    bool prepare(System& s) {
        vector<array<int,3>> singles;
        const int y = 127 ^ graph.image[127];
        for (auto e : graph.errors) {
            const int d = index[e.shift], k = character[e.x], f = block[e.shift];
            actions[f][d] |= 1 << k;
            if (e.weight == 1 && !block[e.shift ^ y])
                ++spin[index[e.shift ^ y]][character[e.x ^ 127]];
            if (f || !e.weight) continue;
            if (!d) {
                Row v{};
                for (int i = 0; i < 4; ++i) v[i] = sign(O[i] & k);
                s.P.add(v);
            } else if (d != 7) {
                for (int i = 0; i < 4; ++i) for (int j = 0; j < i; ++j)
                    if ((O[i] ^ O[j]) == d) {
                        Row z{};
                        z[i] = 1;
                        z[j] = sign(d & k);
                        s.T.add(z);
                    }
                if (e.weight == 1) {
                    for (auto [shift, mask, site] : singles) {
                        if (shift != d || site == (e.x | e.z)) continue;
                        int pair = 0, plus = 0;
                        for (int i = 0; i < 4; ++i) {
                            if (find(O, O+4, d^O[i]) != O+4) pair |= 1 << i;
                            if (sign(O[i] & (k^mask)) == 1) plus |= 1 << i;
                        }
                        if (plus == pair || plus == (15 ^ pair)) return true;
                    }
                    singles.push_back({d,k,e.x | e.z});
                }
            }
        }
        return false;
    }

    // Contributions of nonzero shifts are exact. For shift zero
    // retain the square only when all phase ratios are known.
    bool spin_allowed(const System& s) const {
        int b[4][4]{};
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j)
            if (i != j) for (int k = 0; k < 8; ++k) b[i][j] += 2*spin[O[i]^O[j]][k];
        if (s.T.rank == 3) {
            Row t{};
            for (auto v : s.T.orthogonal().rows) if (first(v) < 4) t = v;
            for (auto x : t) require(abs(x) == 1, "phase sign");
            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j)
                for (int k = 0; k < 8; ++k)
                    b[i][j] += t[i]*t[j]*sign((O[i]^O[j]) & k)*spin[0][k];
        }
        vector<Row> rays;
        require(positive(s.P, &rays), "absent positive vector");
        for (auto x : rays) for (auto y : rays) {
            __int128 z = 0;
            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j)
                z += __int128(x[i]) * y[j] * (1000*b[i][j] - 638);
            if (z < 0) return true;
        }
        return false;
    }

    // If two phases are not real multiples, both real coefficients
    // of each square relation must vanish. Otherwise their ratio is a sign.
    bool divide_phases(const System& s, int mask) {
        if (s.T.rank != 2) return false;
        auto Q = s.T.orthogonal();
        vector<Row> t;
        for (auto x : Q.rows) if (first(x) < 4) t.push_back(x);
        require(t.size() == 2, "two phases");
        for (int i = 0; i < 4; ++i)
            if (abs(t[0][i])+abs(t[1][i]) != 1) return false;
        System next = s;
        next.P.join(System::products(s.A,Q));
        if (next.P == s.P) return false;
        for (int e : {1,-1}) {
            Row x;
            for (int i = 0; i < 4; ++i) x[i] = t[0][i] + e*t[1][i];
            Space line;
            line.add(x);
            System child = s;
            child.T = line.orthogonal();
            visit(child, mask);
        }
        visit(next, mask);
        return true;
    }

    void visit(System s, int mask) {
        if (!s.close() || !seen.insert(s).second) return;
        ++total.nodes;
        if (!spin_allowed(s) || divide_phases(s, mask)) return;
        set<System> children;
        int base = 0, possible = 0;
        int live[16]{};
        for (int f = 0; f < 16; ++f) if (mask >> f & 1) {
            Fibre w(actions[f],start[f],s.A);
            for (int u = 0; u < 8; ++u) if (w.live >> u & 1) {
                if (w.if_used[u] == s.A) {
                    base |= 1 << f;
                    live[f] |= 1 << u;
                } else {
                    System child = s;
                    child.A = w.if_used[u];
                    if (!child.close()) continue;
                    children.insert(child);
                }
                possible |= 1 << f;
            }
        }
        if (!admissible(possible)) return;
        if (admissible(base)) {
            cout << graph.name << ' ' << a << ' ' << b << ' ' << c << ' ' << base;
            write(s.A);
            write(s.P);
            write(s.T);
            for (int f = 0; f < 16; ++f) if (base >> f & 1) cout << ' ' << live[f];
            cout << '\n';
            ++total.leaves;
        }
        for (auto& child : children) visit(child, possible);
    }

    void classify() {
        ++total.inputs;
        if (product_axes()) { ++total.product; return; }
        System s;
        if (prepare(s)) { ++total.rotation; return; }
        if (!s.close()) { ++total.means; return; }
        int mask = 0;
        for (int f = 0; f < 16; ++f) {
            start[f] = trim(actions[f]);
            if (start[f]) mask |= 1 << f;
        }
        if (!admissible(mask)) { ++total.initial; return; }
        int before = total.leaves;
        visit(s, mask);
        if (before == total.leaves) ++total.further;
        else ++total.spaces;
    }
};
} // namespace

int main() {
    int g, a, b, c;
    Graph current(0);
    while (cin >> g) {
        require(bool(cin >> a >> b >> c), "incomplete support");
        if (current.name != g) current = Graph(g);
        Chart(current,a,b,c).classify();
    }
    require(cin.eof(), "support input");
    cerr << "supports " << total.inputs << ", product " << total.product
         << ", rotations " << total.rotation << ", means " << total.means
         << ", first support test " << total.initial << ", further " << total.further
         << ", retained " << total.spaces << ", nodes " << total.nodes
         << ", cases " << total.leaves << '\n';
    require(total.inputs == 47577, "wrong number of input supports");
#ifdef AUDIT
    cerr << "graded nullspaces checked " << verification_count << '\n';
#endif
}
