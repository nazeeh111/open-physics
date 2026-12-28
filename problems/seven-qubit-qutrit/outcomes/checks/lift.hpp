#pragma once
#include "square.hpp"
#ifdef AUDIT
#include "independent.hpp"
#endif

namespace exact {
constexpr int O[4] = {0, 1, 2, 4};
using Exponent = array<int, 4>;

// Ordered lists for the four reference amplitudes. Different binomial
// orderings only permute columns. The grade uses the last three bits.
struct Monomials {
    vector<Exponent> terms[5];
    int grade[5][35]{};
    int next[4][20][4]{};

    Monomials() {
        for (int d = 0; d <= 4; ++d)
            for (int i = 0; i <= d; ++i)
                for (int j = 0; j <= d - i; ++j)
                    for (int k = 0; k <= d - i - j; ++k) {
                        int n = int(terms[d].size());
                        grade[d][n] = (i & 1) + 2 * (j & 1) + 4 * (k & 1);
                        terms[d].push_back({d-i-j-k, i, j, k});
                    }
        require(terms[2].size() == 10 && terms[3].size() == 20 &&
                terms[4].size() == 35, "monomial counts");
        for (int d = 0; d < 4; ++d)
            for (int k = 0; k < int(terms[d].size()); ++k)
                for (int i = 0; i < 4; ++i) {
                    Exponent e = terms[d][k];
                    ++e[i];
                    auto& list = terms[d+1];
                    auto iter = find(list.begin(), list.end(), e);
                    require(iter != list.end(), "monomial product");
                    next[d][k][i] = int(iter - list.begin());
                }
    }

    int square(int k, int i) const { return next[3][next[2][k][i]][i]; }
};
inline const Monomials index_set;
using Actions = array<int, 8>;
using Large = Vector<35>;

// A set of four positions gets the annihilator of the projection of
// the lifted nullspace. Its equations apply even at exceptional points.
struct Projection {
    vector<Large> kernel;
    Space equations(const array<int,4>& columns) const {
        Space image;
        for (const auto& v : kernel) {
            Row r{};
            for (int j = 0; j < 4; ++j) r[j] = v[columns[j]];
            image.add(r);
            if (image.rank == 4) return Space{};
        }
        return image.orthogonal();
    }
};

// For a given shift the four entries are a sign matrix times
// nonzero scalings. Unit pivots force individual amplitudes to vanish.
inline int trim(const Actions& actions) {
    int live = 255, before;
    do {
        before = live;
        for (int d = 0; d < 8 && live; ++d) if (actions[d]) {
            Space B;
            for (int k = 0; k < 8; ++k) if (actions[d] >> k & 1) {
                Row r{};
                for (int i = 0; i < 4; ++i)
                    if (live >> (O[i]^d) & 1) r[i] = sign(k & O[i]);
                B.add(r);
            }
            for (int i = 0; i < 4; ++i)
                if (B.forces_zero(i)) live &= ~(1 << (O[i]^d));
        }
    } while (live != before);
    return live;
}

struct Fibre {
    int live;
    array<Space, 8> if_used;  // extra equations on the four squares

    Fibre(const Actions& actions, int initial, const Space& squares) : live(initial) {
        if_used.fill(squares);
        int before;
        do {
            before = live;
            for (int grade = 0; grade < 8 && live; ++grade)
                refine(actions, grade, squares);
        } while (live != before);
    }

    void refine(const Actions& actions, int grade, const Space& squares) {
        const auto& M = index_set;
        Basis<35> B;
#ifdef AUDIT
        vector<Large> input;
#endif
        auto enter = [&](const Large& row) {
            B.add(row);
#ifdef AUDIT
            input.push_back(row);
#endif
        };
        for (int i = 0; i < 35; ++i) if (!(live >> (grade ^ M.grade[4][i]) & 1)) {
            Large row{};
            row[i] = 1;
            enter(row);
        }
        for (int i = 0; i < 20; ++i) {
            int d = grade ^ M.grade[3][i];
            for (int k = 0; k < 8; ++k) if (actions[d] >> k & 1) {
                Large row{};
                for (int j = 0; j < 4; ++j) row[M.next[3][i][j]] = sign(k & O[j]);
                enter(row);
            }
        }
        for (int i = 0; i < 10; ++i) for (auto b : squares.rows) if (first(b) < 4) {
            Large row{};
            for (int j = 0; j < 4; ++j) row[M.square(i,j)] = b[j];
            enter(row);
        }
        Projection p;
        for (int i = 0; i < 35; ++i) if (!B.rows[i][i]) p.kernel.push_back(B.solution(i));
#ifdef AUDIT
        verify_kernel(input, p.kernel);
#endif
        for (int i = 0; i < 35; ++i)
            if (B.forces_zero(i)) live &= ~(1 << (grade ^ M.grade[4][i]));
        for (int i = 0; i < 10; ++i) {
            int u = grade ^ M.grade[2][i];
            if (!(live >> u & 1)) continue;
            array<int,4> columns{};
            for (int j = 0; j < 4; ++j) columns[j] = M.square(i,j);
            if_used[u].join(p.equations(columns));
            if (!if_used[u].all_nonzero_possible()) live &= ~(1 << u);
        }
    }
};
} // namespace exact
