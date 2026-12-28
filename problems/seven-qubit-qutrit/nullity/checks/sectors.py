"""Check the exact input to each of the four two-sector arguments in the paper."""

from pauli import check, anti, trans, parity
from sieve import context, width, BOTH


def run(k, y, L):
    X, S, H, R = context(y.key)
    U = set(y.dim)
    check(y.t == -1 and (L == ((1, 8, 9),) if k == 11 else not L), "sector case")
    masks = {s: {a for a, b in R[s]} for s in R}

    def sign(f, s):
        v = y.skew[f]
        check(v is not None and all(trans(v ^ u) for u in X[f]), "skew representative")
        return (-1) ** (trans(s) ^ anti(v, s))

    def count(axis, a, b):
        check({a, b} <= masks[axis] and all(not parity(a & f) for f in U), "two representatives")
        return {f for f in U if not parity(b & f)}

    if k == 11:
        check(y.key == (104020, 1, 114) and 0 in masks[1], "first case")
        check(U == {4, 8, 12, 14, 20, 22, 28, 30, 40, 42, 44, 46}, "group 11 fibres")
        check(masks[9] == {16, 32, 64} and masks[1] == {0}, "group 11 masks")
        C = {4, 8, 12}
        D = C | {14}
        check(D <= U and width(D, H) not in BOTH, "three-dimensional label support")
        check(all(X[f] == {0, 1, 8, 9} for f in C) and X[14] == {1, 8}, "missing line")
        check(count(9, 64, 16) & count(9, 64, 32) == D, "joint even cells")
        check(all(sign(f, 9) == 1 and sign(f, 1) == -1 for f in U - D), "regular signs")
    elif k == 20:
        check(y.key == (104020, 4, 64) and {1, 2} <= S and set(R) == {1, 2, 3}, "second case")
        check(U == {24, 27, 35, 41, 43, 51, 56, 57, 58, 59}, "group 20 fibres")
        check(masks == {1: {0, 32}, 2: {0}, 3: {0, 2}}, "group 20 masks")
        T = {24, 41, 57}
        V = {27, 58}
        check(count(1, 0, 32) == {24, 27} and count(3, 0, 2) == T | {56}, "even cells")
        check(T | V <= U and 0 in masks[2], "active domain")
        check(all(len(X[f]) == 3 and X[f] <= {0, 1, 2, 3} for f in T), "reciprocal cells")
        check(all(X[f] == {0, 1} for f in V), "sector complements")
        check(all(sign(f, 1) == sign(f, 2) == -1 for f in U - T - V), "regular signs")
    elif k == 67:
        check(y.key == (104096, 1, 2) and {1, 2} <= S and set(R) == {1, 2, 3}, "third case")
        check(all(count(s, 0, 64) == {52, 56, 60} for s in R), "common even cells")
        check(X[52] == X[56] == {0, 1, 2} and X[60] == {0, 3}, "conditional cells")
    elif k == 87:
        check(y.key == (104096, 3, 81) and S == {7, 9} and not L, "fourth case")
        check(
            set(R) == {7, 9, 14, 1, 6}
            and all(all(not parity(f & a) for f in U) for s in R for a, b in R[s]),
            "all actions have the same signs",
        )
        check(masks == {9: {64}, 7: {2}, 14: {66}, 1: {0}, 6: {2}}, "group 87 masks")
        check(U == {12, 36, 40, 45, 52, 53, 56, 60, 61}, "cell set")
        check(X[12] == X[60] == {0, 9} and X[61] == {2, 11}, "conditional complements")
        check(X[40] == {0, 7, 9} and X[53] == {0, 9, 14} and X[56] == {0, 7, 14}, "reciprocals")
        check(
            all(
                [sign(f, s) for s in (9, 7, 1, 6)] == [-1, -1, d, d]
                for f, d in ((36, 1), (45, 1), (52, -1))
            ),
            "skew sector signs",
        )
        check(
            all(not anti(9, s) and not anti(2, s) for s in (7, 1, 6)) and anti(2, 9) and anti(1, 6),
            "qubit axes and sector swap",
        )
        check(
            all(width(T, H) not in BOTH for T in ({36, 45, 52, 61}, {36, 45, 56})),
            "two narrow supports",
        )
    else:
        raise ValueError(("unlisted case", k))
    return sorted(U)
