"""Exact finite checks of the adjoint score and regular-flat counting."""
from itertools import product

P = 257


def rank_mod(rows):
    rows = [list(row) for row in rows]
    r = 0
    for col in range(4):
        first = next((i for i in range(r, len(rows)) if rows[i][col] % P), None)
        if first is None:
            continue
        rows[first], rows[r] = rows[r], rows[first]
        z = pow(rows[r][col], -1, P)
        rows[r] = [z * a % P for a in rows[r]]
        for i in range(r+1, len(rows)):
            rows[i] = [(a - b*rows[i][col]) % P for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def regular_flat():
    # Twisted discrete exterior derivative in Fourier coordinates.
    # In the adjoint representation of i in SU(2), two axes change sign.
    checked, jumps = 0, 0
    for H, T in ((4, 4), (4, 8), (8, 4)):
        def roots(n, sign):
            out = [z for z in range(P) if pow(z, n, P) == sign % P]
            assert len(out) == n
            return out

        def sector(sign):
            nonlocal checked
            total = 0
            for z in product(roots(H, sign), roots(H, 1), roots(H, 1), roots(T, 1)):
                v = [a - 1 for a in z]
                rows = [[v[i]*(j == k) - v[j]*(i == k) for k in range(4)]
                        for i in range(4) for j in range(i+1, 4)]
                r = rank_mod(rows)
                assert r == (3 if any(v) else 0)
                total += r
                checked += 1
            return total

        toral, root = sector(1), sector(-1)
        regular = toral + 2*root
        assert regular == 3 * (3*H**3*T - 1)
        assert 3 * toral == regular - 6
        jumps += 1
    return checked, jumps


def skew_and_casimir():
    checks = 0
    # Quaternion brackets [e_i,e_j] = 2 e_i cross e_j.
    for x, y, z in product(range(-4, 5), repeat=3):
        J = ((0, -2*z, 2*y), (2*z, 0, -2*x), (-2*y, 2*x, 0))
        A = [[J[i][j]//2 for j in range(3)] for i in range(3)]
        skew = sum((A[i][j] - A[j][i])**2 for i in range(3) for j in range(3))
        assert skew == 8*(x*x + y*y + z*z) == 4*sum(v*v for row in A for v in row)
        checks += 1
    return checks


def periodic_test():
    total, open_failures = 0, 0
    for T in range(4, 13):
        chars = [1, 1j, -1, -1j]
        spatial, temporal = {}, {}
        # First variation of a temporal plaquette in a common toral direction.
        for t, x in product(range(T), range(4)):
            val = chars[x]
            for tbl, key, sign in ((temporal, (t, x), 1), (temporal, (t, (x+1)%4), -1),
                                   (spatial, ((t+1)%T, x), 1), (spatial, (t, x), -1)):
                tbl[key] = tbl.get(key, 0) + sign*val
        assert not any(spatial.values())
        assert all(v == chars[x] - chars[x-1] for (t, x), v in temporal.items())
        total += len(temporal)
        # An open interval leaves two uncancelled temporal endpoints.
        cut = dict(spatial)
        for x in range(4):
            cut[0, x] -= chars[x]
            cut[T-1, x] += chars[x]
        residuals = sum(v != 0 for v in cut.values())
        assert residuals == 2*len(chars)
        open_failures += residuals
    return total, open_failures


if __name__ == "__main__":
    print("adjoint Casimir and skew equalities:", skew_and_casimir())
    print("twisted modes, singular codimension changes:", *regular_flat())
    print("periodic characters, uncancelled open terms:", *periodic_test())
