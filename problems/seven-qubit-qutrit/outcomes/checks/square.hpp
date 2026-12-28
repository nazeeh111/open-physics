#pragma once
#include "linear.hpp"
#include <tuple>

namespace exact {
// Equations on A_i = conjugate(x_i)^2, p_i = |x_i|^2 and
// t_i = conjugate(x_i)/x_i. We always have A_i = p_i t_i.
struct System {
    Space A, P, T;
    bool operator<(const System& y) const {
        return tie(A, P, T) < tie(y.A, y.P, y.T);
    }

    // A forced rational ratio of two squares fixes a positive
    // magnitude ratio and the relative sign of two unit phases.
    void ratios() {
        auto B = A.orthogonal();
        for (int i = 0; i < 4; ++i) for (int j = 0; j < i; ++j) {
            for (auto v : B.rows) if (v[i]) {
                Row c{};
                c[i] = v[j];
                c[j] = -v[i];
                if (v[j] && A.contains(c)) {
                    c[i] = abs(v[j]);
                    c[j] = -abs(v[i]);
                    P.add(c);
                    c[i] = 1;
                    c[j] = (v[i] > 0) == (v[j] > 0) ? -1 : 1;
                    T.add(c);
                }
                break;
            }
        }
    }

    bool unit_phases() const {
        auto B = T.orthogonal();
        for (int i = 0; i < 4; ++i) for (int j = 0; j < i; ++j) {
            for (auto v : B.rows) if (v[i]) {
                Row c{};
                c[i] = v[j];
                c[j] = -v[i];
                if (abs(v[i]) != abs(v[j]) && T.contains(c)) return false;
                break;
            }
        }
        return true;
    }

    static Space products(const Space& B, const Space& C) {
        Space span;
        for (auto b : B.rows) if (first(b) < 4)
            for (auto c : C.rows) if (first(c) < 4) {
                Row u{};
                for (int i = 0; i < 4; ++i) u[i] = checked(b[i] * c[i]);
                span.add(u);
            }
        return span;
    }

    bool close() {
        for (;;) {
            int old = A.rank + P.rank + T.rank;
            if (!A.all_nonzero_possible()) return false;
            ratios();
            if (!T.all_nonzero_possible() || !positive(P) || !unit_phases()) return false;
            auto p = P.orthogonal(), t = T.orthogonal();
            if (t.rank == 1) P.join(products(A, t));
            if (p.rank == 1) T.join(products(A, p));
            A.join(products(p, t).orthogonal());
            if (old == A.rank + P.rank + T.rank) return true;
        }
    }
};
} // namespace exact
