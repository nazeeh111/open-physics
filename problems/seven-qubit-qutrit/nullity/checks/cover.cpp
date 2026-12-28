// Match the seven local column spaces of a check matrix up to GL(5,2).
// Only successful maps are used. The Python reader verifies the witnesses.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Triple = std::array<int, 3>;
using Frame = std::array<Triple, 7>;
using Linear = std::array<int, 32>;
using Invariant = std::array<int, 41>;

static int parity(int x) {
    int bit = 0;
    for (; x; x &= x-1) bit ^= 1;
    return bit;
}

static int graph(int g, int x) {
    int y = 0;
    for (int j = 1; j < 7; ++j) {
        for (int i = 0; i < j; ++i) {
            if ((g >> (j*(j-1)/2+i)) & 1) {
                y ^= ((x >> i) & 1) << j;
                y ^= ((x >> j) & 1) << i;
            }
        }
    }
    return y;
}

struct Matrix {
    Frame local{};
    Linear count{};
    Invariant tag{};

    Matrix(int g, int a, int b) {
        if (!(0 < a && a < b && b < (a^b) && (a|b) < 128))
            throw std::runtime_error("bad plane");
        bool used[128] = {true};
        int size = 0;
        for (int h = 1; h < 128; ++h) {
            if (used[h] || parity(a&h) || parity(b&h)) continue;
            int z = graph(g,h);
            for (int i = 0; i < 7; ++i) {
                local[i][0] |= ((h >> i) & 1) << size;
                local[i][1] |= ((z >> i) & 1) << size;
            }
            for (int i = 0; i < h; ++i) if (used[i]) used[h^i] = true;
            ++size;
        }
        if (size != 5) throw std::runtime_error("bad dimension");
        for (auto &r : local) {
            r[2] = r[0]^r[1];
            std::sort(r.begin(), r.end());
            for (int j : r) ++count[j];
        }
        for (int v = 1; v < 32; ++v) {
            int w = 0;
            for (auto r : local) w += parity(r[0]&v) || parity(r[1]&v);
            ++tag[w];
            ++tag.at(8+count[v]);
        }
        tag[40] = count[0];
    }
};

static bool extend(Linear &p, int x, int y) {
    if (p[x] >= 0) return p[x] == y;
    if (std::find(p.begin(),p.end(),y) != p.end()) return false;
    Linear old = p;
    for (int i = 0; i < 32; ++i) {
        if (old[i] >= 0) p[i^x] = old[i]^y;
    }
    return true;
}

static bool search(const Matrix &a, const Matrix &b, int left, int right, Linear &p) {
    if (!left) {
        Linear q = p;
        std::sort(q.begin(),q.end());
        for (int x = 0; x < 32; ++x) {
            if (q[x] != x) return false;
            for (int y = 0; y < 32; ++y)
                if (p[x^y] != (p[x]^p[y])) return false;
        }
        Frame from = a.local, to = b.local;
        for (auto &r : from) {
            for (int &j : r) j = p[j];
            std::sort(r.begin(),r.end());
        }
        std::sort(from.begin(),from.end());
        std::sort(to.begin(),to.end());
        return from == to;
    }
    int i = -1, score = -1;
    for (int j = 0; j < 7; ++j) if ((left >> j)&1) {
        int s = 0;
        for (int v : a.local[j]) s += p[v] >= 0;
        if (s > score) {score=s; i=j;}
    }
    for (int j = 0; j < 7; ++j) if ((right >> j)&1) {
        Triple v = b.local[j];
        do {
            Linear q = p;
            bool ok = true;
            for (int k = 0; k < 3; ++k) {
                int x = a.local[i][k];
                if (a.count[x] != b.count[v[k]] || !extend(q,x,v[k])) {
                    ok = false;
                    break;
                }
            }
            if (ok && search(a,b,left^(1<<i),right^(1<<j),q)) {
                p = q;
                return true;
            }
        } while (std::next_permutation(v.begin(),v.end()));
    }
    return false;
}

int main() {
    std::map<Invariant,std::vector<int>> index;
    std::vector<Matrix> sites;
    int label,g,a,b;
    while (std::cin >> label >> g >> a >> b) {
        if (label != int(sites.size())) throw std::runtime_error("bad index");
        sites.emplace_back(g,a,b);
        index[sites.back().tag].push_back(label);
    }
    for (int root : {103864,104020,104096}) {
        for (a = 1; a < 128; ++a) for (b = a+1; b < 128; ++b) {
            if (b >= (a^b)) continue;
            const Matrix src(root,a,b);
            bool done = false;
            for (int i : index[src.tag]) {
                Linear q;
                q.fill(-1);
                q[0] = 0;
                if (search(src,sites[i],127,127,q)) {
                    std::cout << root << ' ' << a << ' ' << b << ' ' << i;
                    for (int k = 0; k < 5; ++k) std::cout << ' ' << q[1<<k];
                    std::cout << '\n';
                    done = true;
                    break;
                }
            }
            if (!done) throw std::runtime_error("missing image");
        }
    }
}
