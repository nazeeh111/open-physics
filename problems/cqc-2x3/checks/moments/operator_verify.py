"""Independent exact verification of the qutrit certificates in Section 5.

Run python3 operator_verify.py alongside forms.json. This uses only the
standard library. Explicit matrix entries in Z[omega] give the polynomial,
with rational denominators handled separately. Two alternative centering
pivots give exact zero remainders. Integer congruences prove positivity.
"""

import json
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import lcm
from pathlib import Path


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def load():
    data = json.loads(Path(__file__).with_name('forms.json').read_bytes())
    pairs = {str(b) + str(a) for a, b in combinations_with_replacement(range(4), 2)}
    check(set(data) == pairs, 'wrong labels')
    for name, blocks in data.items():
        check(len(blocks) == 4, name + ' block count')
        for den, *rows in blocks:
            check(type(den) is int and den > 0, name + ' denominator')
            check(len(rows) == 75, name + ' block size')
            for n, row in zip(range(75, 0, -1), rows):
                check(len(row) == n and all(type(x) is int for x in row),
                      name + ' upper triangle')
    return data


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def find_basis(h):
    # Fixed-point Gram-Schmidt for the bilinear form h. A new row close to
    # an integer relation may be replaced by it only if h kills it exactly.
    size = len(h)
    unit = 1 << 64
    basis, active = [], []
    for i in range(size):
        v = [0]*i + [unit] + [0]*(size-1-i)
        for j, hv, d in active:
            n = dot(v, hv)
            for k in range(j+1):
                v[k] -= (n*basis[j][k] + d//2)//d
        candidate = [(x+unit//2)//unit for x in v]
        if all(dot(row, candidate) == 0 for row in h):
            v = candidate
        else:
            hv = [dot(row, v) for row in h]
            d = dot(v, hv)
            check(d > 0, 'failed to find positive vector')
            active.append((i, hv, d))
        basis.append(v)
    return basis


def positive_rank(rows):
    n = len(rows)
    h = [[rows[min(i, j)][abs(i-j)] for j in range(n)] for i in range(n)]
    q = find_basis(h)
    check(len(q) == n and all(len(v) == n and v[i] and not any(v[i+1:])
                              for i, v in enumerate(q)), 'invalid triangular basis')
    # Form q h q^t from scratch. Remove all-zero rows and matching columns.
    # Every other row has diagonal > sum of absolute off-diagonal entries,
    # hence this principal block is positive definite. q is invertible.
    qh = [[dot(v, col) for col in zip(*h)] for v in q]
    rank = 0
    for i in range(n):
        row = [dot(qh[i], v) for v in q]
        if any(row):
            check(2*row[i] > sum(map(abs, row)), 'strict diagonal dominance failed')
            rank += 1
    return rank


# Each variable has a base-8 digit. No exponent in these products exceeds 4.
# The order is t_0,...,t_8, x,u_1,u_2,u_3, z,v_1,v_2,v_3.
SLOTS = [8**i for i in range(17)]
TKEY, UKEY, VKEY = SLOTS[:9], SLOTS[9:13], SLOTS[13:]


class Poly:
    """Polynomial coefficients (a + b*omega) / d, d common and positive."""

    def __init__(self, terms, d=1):
        self.terms = {m: v for m, v in terms.items() if v != (0, 0)}
        self.d = d

    def __add__(p, q):
        d = lcm(p.d, q.d)
        k, l = d // p.d, d // q.d
        result = {m: (k*a, k*b) for m, (a, b) in p.terms.items()}
        for m, (a, b) in q.terms.items():
            c, f = result.get(m, (0, 0))
            result[m] = (c + l*a, f + l*b)
        return Poly(result, d)

    def __sub__(p, q):
        return p + q*(-1)

    def __mul__(p, q):
        if isinstance(q, (int, F)):
            n = q.numerator
            return Poly({m: (a*n, b*n) for m, (a, b) in p.terms.items()},
                        p.d*q.denominator)
        result = {}
        for m, (a, b) in p.terms.items():
            for t, (c, f) in q.terms.items():
                x, y = result.get(m+t, (0, 0))
                # omega^2 = -1 - omega
                result[m+t] = (x+a*c-b*f, y+a*f+b*c-b*f)
        return Poly(result, p.d*q.d)

    def real(p):
        check(all(b == 0 for a, b in p.terms.values()), 'complex coefficient')
        return {m: a for m, (a, _) in p.terms.items()}


ZERO = Poly({})
ROOTS = [Poly({0: v}) for v in [(1, 0), (0, 1), (-1, -1)]]
R = range(3)


class Mat:
    """3 by 3 matrices over Poly."""

    def __init__(self, entry):
        self.a = {(i, j): entry(i, j) for i, j in product(R, repeat=2)}

    def __add__(u, v):
        return Mat(lambda i, j: u.a[i, j] + v.a[i, j])

    def __sub__(u, v):
        return Mat(lambda i, j: u.a[i, j] - v.a[i, j])

    def __mul__(u, scalar):
        return Mat(lambda i, j: u.a[i, j] * scalar)

    def __matmul__(u, v):
        return Mat(lambda i, j: sum((u.a[i, k]*v.a[k, j] for k in R), ZERO))

    def tr(u):
        return sum((u.a[i, i] for i in R), ZERO) * F(1, 3)


def matrix(h):
    # Apply the clock to column j, then shift its basis vector by a.
    a, b = h % 3, h // 3
    return Mat(lambda i, j: ROOTS[(b*j + 2*a*b) % 3] if i == (j+a) % 3 else ZERO)


W = [matrix(i) for i in range(9)]


def check_weyl():
    for a, b, c, d in product(R, repeat=4):
        lhs = W[a + 3*b] @ W[c + 3*d]
        rhs = W[(a+c) % 3 + 3*((b+d) % 3)] * ROOTS[(2*(b*c-a*d)) % 3]
        check(not any(entry.terms for entry in (lhs - rhs).a.values()), 'Weyl law')
    for h in range(9):
        opposite = W[(-h) % 3 + 3*((-(h//3)) % 3)]
        for i, j in product(R, repeat=2):
            a, b = W[h].a[j, i].terms.get(0, (0, 0))
            check(opposite.a[i, j].terms.get(0, (0, 0)) == (a-b, -b), 'adjoint')


def var(m):
    return Poly({m: (1, 0)})


NULL = Mat(lambda i, j: ZERO)
T = sum((w * var(k) for w, k in zip(W, TKEY)), NULL)
A = sum((W[i] * var(UKEY[i+1]) for i in R), NULL)
B = sum((W[3*i] * var(VKEY[i+1]) for i in R), NULL)
X, Z = var(UKEY[0]), var(VKEY[0])
T2 = T @ T
N = T2.tr()


def avg(k):
    return (T2 @ k).tr()


def jordan(k, j):
    return (k @ j + j @ k) * F(1, 2)


def gamma(k, j):
    return avg(jordan(k, j))*F(1, 3) + (T @ k @ T @ j).tr()*F(2, 3)


def skew(k):
    comm = T @ k - k @ T
    ans = (comm @ comm).tr()*F(-1, 2)
    check(not (ans - avg(k @ k) + (T @ k @ T @ k).tr()).terms, 'commutator')
    return ans


def phis(a, b, x, z):
    e, p = a*z, b*x
    j = jordan(a, b)*F('0.094') + e*F('0.193') + p*F('0.204')
    common = (gamma(b, jordan(a, j))*2 + avg(jordan(e, j))*2
              - avg(j @ j)*F('1.4'))
    gp, gpe, ee = gamma(p, j), gamma(p, e), avg(e @ e)
    out = []
    for g in [F(0), F('0.0087')]:
        j0 = j - e*g
        cost = ee*(F('0.0195')/F('0.0087')*g) + avg(j0 @ j0)*F(60, 17)
        for ell in [F(1), F('1.025')]:
            c = ell/3 + (2-ell)*g
            out.append(common + gp*(2*ell) + gpe*(2*c) - cost)
    return out


def targets():
    ia, ib = skew(A), skew(B)
    a2, b2 = A @ A, B @ B
    shared = ((Z*Z*ia + X*X*ib)*F('4.85')
              + (b2.tr()*ia + a2.tr()*ib)*F('0.099')
              - (Z*Z*avg(a2) + X*X*avg(b2))*F('0.0005'))
    forward = phis(A, B, X, Z)
    reverse = phis(B, A, Z, X)
    return {(i, j): N * (shared + (forward[i] + reverse[j])*F(1, 2))
            for i, j in product(range(4), repeat=2)}


def weight(m):
    return sum(w*((m//TKEY[i]) % 8) for i, w in [(4, 3), (6, 2), (7, 3)])


def rule(poly, old, head, sign):
    nums = poly.real()
    check(len(nums) == 15 and nums[old] == poly.d, 'published centering pivot')
    for m in nums.keys() - {old}:
        check((m//TKEY[1]) % 8 + (m//TKEY[3]) % 8 < 2, 'published descent')
    # Use t4 t7 u2 and t6^2 v3 instead of the pivots in the manuscript.
    lead = nums.pop(head)
    check(lead == sign*poly.d, 'alternate centering pivot')
    tail = []
    for m, n in nums.items():
        drop = weight(head) - weight(m)
        check(drop > 0 and n % lead == 0, 'alternate descent')
        tail.append((m-head, -n//lead, drop))
    required = [(s, (head//s) % 8) for s in SLOTS if (head//s) % 8]
    return required, tail


def rules():
    return [
        rule(avg(A), 2*TKEY[1]+UKEY[2], TKEY[4]+TKEY[7]+UKEY[2], -1),
        rule(avg(B), 2*TKEY[3]+VKEY[2], 2*TKEY[6]+VKEY[3], 1),
    ]


def reduce_difference(diff, relations):
    levels = [defaultdict(int) for _ in range(13)]
    for m, n in diff.items():
        levels[weight(m)][m] = n
    count = 0
    for level in reversed(range(13)):
        for m, n in levels[level].items():
            if not n:
                continue
            for required, tail in relations:
                if all((m//s) % 8 >= need for s, need in required):
                    count += 1
                    for offset, factor, drop in tail:
                        levels[level-drop][m+offset] += n*factor
                    break
            else:
                raise ValueError(f'nonzero remainder {n} at {m:o}')
    return count


def check_modes():
    # Check both frequency rules in Section 5, independently of targets().
    j = jordan(A, B)*F('0.094') + (A*Z)*F('0.193') + (B*X)*F('0.204')
    table = NULL
    for p, q in product(range(4), repeat=2):
        if p == q == 0:
            continue
        a, b = max(0, p-1), max(0, q-1)
        if p == 0:
            c = F('0.204')
        elif q == 0:
            c = F('0.193')
        else:
            c = F('-0.047') if a*b else F('0.094')
        table = table + W[a+3*b]*(var(UKEY[p])*var(VKEY[q])*c)
    check(not any(x.terms for x in (j - table).a.values()), 'J frequencies')
    for a, p, q in product(R, repeat=3):
        left = jordan(W[a], W[p+3*q])
        right = W[(a+p) % 3 + 3*q]*(F(-1, 2) if a*q else 1)
        check(not any(x.terms for x in (left - right).a.values()), 'A o J')


def positions():
    # A monomial contains four T variables and two variables from each
    # observable group, with at most two factors from the two means x,z.
    # The latter restriction excludes a factor x*z at either Gram index.
    pairs = list(combinations_with_replacement(range(4), 2))
    tails = defaultdict(list)
    for u, v in product(pairs, repeat=2):
        if u.count(0) + v.count(0) > 2:
            continue
        i = (u.count(3)-u.count(2)) % 3
        j = (v.count(3)-v.count(2)) % 3
        tails[i, j].append(sum(UKEY[k] for k in u) + sum(VKEY[k] for k in v))
    result = set()
    for t in combinations_with_replacement(range(9), 4):
        i, j = sum(t) % 3, sum(k//3 for k in t) % 3
        m = sum(TKEY[k] for k in t)
        result.update(m+tail for tail in tails[i, j])
    check(len(result) == 5115, 'expected position count')
    return result


def coordinates():
    labels = [(1, 0), (2, 0), (3, 0), (0, 1), (0, 2), (0, 3)]
    labels += [(p, q) for q in (1, 2, 3) for p in (1, 2, 3)]
    groups = [[] for _ in W]
    f = [0, 0, 1, -1]
    for i, j in combinations_with_replacement(range(9), 2):
        for p, q in labels:
            a = (i % 3 + j % 3 + f[p]) % 3
            b = (i//3 + j//3 + f[q]) % 3
            groups[a + 3*b].append((i, j, p, q))
    check(all(len(g) == 75 for g in groups), 'coordinate count')
    return groups


def orbit(coords, s, t):
    y = [TKEY[(i*s) % 3 + 3*((i//3*t) % 3)] for i in range(9)]
    u = UKEY if s > 0 else [UKEY[i] for i in (0, 1, 3, 2)]
    v = VKEY if t > 0 else [VKEY[i] for i in (0, 1, 3, 2)]
    return [y[i] + y[j] + u[p] + v[q] for i, j, p, q in coords]


def gram(blocks, groups):
    d = 4*lcm(*(b[0] for b in blocks))
    coeff = defaultdict(int)
    for (den, *rows), w, mult in zip(blocks, (0, 1, 3, 4), (1, 2, 2, 4)):
        scale = mult*(d//(4*den))
        for s, t in product((1, -1), repeat=2):
            right = orbit(groups[w], s, t)
            left = orbit(groups[w], -s, -t)
            for i, row in enumerate(rows):
                for j, val in enumerate(row, i):
                    coeff[left[i]+right[j]] += val*scale
                    if i != j:
                        coeff[left[j]+right[i]] += val*scale
    check(len(coeff) == 5115, 'support size')
    return d, coeff


def exchange(m):
    axes = [TKEY[h//3 + 3*(h % 3)] for h in range(9)] + VKEY + UKEY
    return sum(((m//key) % 8)*image for key, image in zip(SLOTS, axes))


def verify(goal, d, coeff, relations):
    num = goal.real()
    check(num.keys() <= coeff.keys(), 'support mismatch')
    diff = {m: n*goal.d - num.get(m, 0)*d for m, n in coeff.items()}
    return reduce_difference(diff, relations)


def main():
    data = load()
    check_weyl()
    check_modes()
    groups = coordinates()
    relations = rules()
    goals = targets()
    support = positions()
    swaps = {m: exchange(m) for m in support}
    check(set(swaps.values()) == support, 'exchange support')
    print('Explicit 3x3 expansion complete.', flush=True)
    for name, blocks in sorted(data.items()):
        i, j = map(int, name)
        d, coeff = gram(blocks, groups)
        check(set(coeff) == support, 'Gram support')
        n = verify(goals[i, j], d, coeff, relations)
        # Exchanging the Weyl coordinates conjugates the phases. The full
        # matrix expansion above has rational coefficients for either order.
        reflected = {swaps[m]: v for m, v in coeff.items()}
        r = verify(goals[j, i], d, reflected, relations)
        ranks = [positive_rank(rows) for _, *rows in blocks]
        check(ranks == [64]*4, name + ' wrong rank')
        print(name, 'and', name[::-1], len(coeff), 'positions, zero remainders,',
              n, r, 'substitutions, positive ranks', *ranks, flush=True)


if __name__ == '__main__':
    main()
