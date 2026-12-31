"""Exact algebra checks for the surface incidence argument.

Run locally with python3 -B check_incidence.py. This checks selected algebraic identities.
"""
from collections import Counter
from itertools import combinations

import sympy as sp


if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def zero(expression):
    result = sp.factor(expression)
    assert result == 0, result


def radial_and_poles():
    t = sp.Symbol("t")
    r = sp.Function("r")(t)
    z, B, m1, m2, mj, b, A, L, omega = sp.symbols(
        "z B m1 m2 mj b A L omega", nonzero=True
    )
    m = m1 + m2
    w = m1*m2
    # Internal terms of 2u.a' + 6u'.a for a = -m u / r^3, u^2 = r^2.
    internal = -2*m*(r**2*sp.diff(r**-3, t) + 4*r*sp.diff(r, t)*r**-3)
    zero(internal - 2*m*sp.diff(1/r, t))

    F = sp.Symbol("F")
    U = w/B
    response = (B**2/(1-z*F/U)**2 - B**2)/z
    series = sp.series(response, z, 0, 2).removeO().expand()
    zero(series - (2*B**3*F/w + z*3*B**4*F**2/w**2))

    # At a double target L^2 = -delta b A omega^2 / 2.
    for delta, sigma, weight in [(m2/m, -mj, m1*mj), (-m1/m, mj, m2*mj)]:
        left = (2*B**3/w)*weight*sp.diff(1/(L*t), t, 3)
        right = sigma*b*A*sp.diff((L*t)**-3, t)
        ratio = sp.cancel(left/right).subs(L**2, -delta*b*A*omega**2/2)
        zero(ratio.subs(omega**2, m/B**3) - 2)
        # Contraction in the degenerate, single-exponential case.
        zero((w/m)*sigma/(2*delta) + weight/2)
    lam = sp.Symbol("lambda", nonzero=True)
    limit_rate = -lam/2
    zero(2*(limit_rate**3-lam**2*limit_rate) - 3*lam**3/4)
    zero(-lam**2*(-limit_rate-2*lam) - 3*lam**3/2)

    # Leading coefficient when the opposite signed roots in a column
    # are perturbed. At this order a common perturbation can be arbitrary.
    q, g, d = sp.symbols("q g d", nonzero=True)
    difference = (q+t*(g+d))**sp.Rational(-1, 2) - (q+t*(g-d))**sp.Rational(-1, 2)
    zero(sp.diff(difference, t).subs(t, 0) + d*q**sp.Rational(-3, 2))
    for numerator_order, lead in [(0, -sp.Rational(105, 8)), (1, -sp.Rational(15, 8))]:
        beta = numerator_order-sp.Rational(3, 2)
        zero(sp.diff(t**beta, t, 3) - lead*t**(beta-3))
    print("Internal radial term, response, both double targets, exponential limits, hidden column: OK")


def gram(square):
    # Displacements q_2-q_1, q_3-q_1, q_4-q_1.
    def s(i, j):
        return square.get(tuple(sorted((i, j))), sp.Integer(0))

    return sp.Matrix([[(s(1, i)+s(1, j)-s(i, j))/2 for j in (2, 3, 4)]
                      for i in (2, 3, 4)])


def gram_pencils():
    edges = [(1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
    a, b, c, d, e, x, y, v, p, k = sp.symbols("a b c d e x y v p k")
    G = gram(dict(zip(edges, [a, b, c, d, e])))
    D = 4*G.det()
    zero(D - (-b*(a-c)**2 - a*(b-d)**2 + (a+b-e)*(a-c)*(b-d)))
    zero(D.subs({a:k*c, b:k*d}) + (k-1)**2*c*d*e)

    tally = Counter()
    for triple in combinations(edges, 3):
        degrees = sorted(Counter(i for edge in triple for i in edge).values())
        leading = gram(dict(zip(triple, (x, y, v))))
        determinant = sp.factor(4*leading.det())
        if degrees == [2, 2, 2]:
            tally["triangle"] += 1
            zero(determinant + x*y*v)
        elif degrees == [1, 1, 2, 2]:
            tally["path"] += 1
            # Endpoints of the complementary path are internal in this triple.
            count = Counter(i for edge in triple for i in edge)
            middle = next(term for edge, term in zip(triple, (x, y, v))
                          if all(count[i] == 2 for i in edge))
            other = [term for term in (x, y, v) if term != middle]
            zero(determinant - sp.prod(other)*(middle-sum(other)))
        else:
            assert degrees == [1, 1, 1, 3]
            tally["star"] += 1
            assert leading.rank() == 2
    assert tally == {"triangle":2, "path":6, "star":2}, tally

    # Explicit specialization of the constant pair and varying star.
    m1, m2, m3, m4 = sp.symbols("m1 m2 m3 m4", positive=True)
    P = D.subs({a:x*p, c:y*p, e:v*p})
    reduced = P.subs({d:-m1*b/m2, y:-(m1*x+m4*v)/m2}).expand()
    zero(reduced.coeff(p, 1) - (m1+m2)*m4*b**2*v/m2**2)
    zero(reduced.coeff(p, 2)
         + ((m1+m2)*x+m4*v)*(m1+m2+m4)*b*v/m2**2)
    zero(reduced.subs(p, 0))
    # Affine matrix pencil: vanishing odd Gram term gives a skew part.
    k1, k2, k3 = sp.symbols("k1 k2 k3")
    u = sp.Matrix([k1, k2, k3])
    K = sp.Matrix([[0, -k3, k2], [k3, 0, -k1], [-k2, k1, 0]])
    assert K**2 == u*u.T-u.dot(u)*sp.eye(3)

    # At equality of columns, the observer-plane determinant and final
    # hidden determinant use only the two cluster masses.
    s, t, H = sp.symbols("s t H")
    crossing = G.subs({c:a, d:b, e:-(m1+m2)*(a/m4+b/m3)})
    initial = crossing[1:, 1:].det()
    zero(initial.subs(a, 0) + b**2*(1+(m1+m2)/m3)**2/4)
    C = (m1+m2)*(m3+m4)/(m1+m2+m3+m4)
    E = m3*m4/(m3+m4)
    y2, z2 = s, -E*s/C
    alpha3, alpha4 = -m4/(m3+m4), m3/(m3+m4)
    a3, a4 = [z2+2*g*t+g**2*y2 for g in (alpha3, alpha4)]
    zero((m1+m2)*(m3*a3+m4*a4)+m3*m4*y2)
    zero(sp.resultant(a3, a4, t) - 2*m3*m4*s/((m1+m2)*(m3+m4)))
    hidden = sp.Matrix([[H, 0, 0], [0, y2, t], [0, t, z2]])
    zero(sp.discriminant(hidden.det(), t)-4*H**2*y2*z2)
    print("Gram pencils:", dict(tally), "and the observer and binary determinants: OK")


def partitions(pairs):
    first = pairs[0]
    for e in pairs[1:]:
        yield ((first, e), tuple(f for f in pairs if f != first and f != e))


def incidence():
    vertices = set(range(1, 5))
    edges = tuple(combinations(sorted(vertices), 2))
    line_types = Counter()
    # Store every possible zero set with three members and the unordered
    # pair of surviving edges whose ratio is positive. The outstanding
    # nonzero edge has negative ratio to both by positive inertia weights.
    stars_or_paths = []
    for fixed in edges:
        complement = next(edge for edge in edges if not set(fixed).intersection(edge))
        for single in edges:
            if single == fixed:
                continue
            remaining = [e for e in edges if e not in (fixed, single)]
            for groups in partitions(remaining):
                if single != complement:
                    assert set(single).intersection(fixed)
                    line_types["adjacent point"] += 1
                    continue
                hits = set(groups[0][0]).intersection(groups[0][1])
                if hits and not hits.intersection(fixed):
                    line_types["column"] += 1
                    continue
                pattern = "row" if hits else "diagonal"
                line_types[pattern] += 1
                for i, group in enumerate(groups):
                    zeros = frozenset((fixed, *group))
                    graph = Counter(v for e in zeros for v in e)
                    assert len(graph) == 4  # never a triangle
                    if pattern == "diagonal":
                        assert set(fixed) == {v for v in graph if graph[v] == 2}
                    else:
                        assert sorted(graph.values()) == [1, 1, 1, 3]
                    stars_or_paths.append((fixed, zeros, frozenset(groups[1-i])))
    for (a, Z, P), (b, W, Q) in combinations(stars_or_paths, 2):
        if a != b and Z == W:
            assert P != Q
    assert line_types == {"adjacent point":72, "column":6, "row":6, "diagonal":6}
    U, x, y, A, B = sp.symbols("U x y A B")
    zero((U*x/A-1)*(U*y/B-1)-1 - U*x*y/(A*B)*(U-A/x-B/y))
    print("All exceptional-edge and pair choices:", dict(line_types))
    print("Global polynomial identity and three-zero incidence signs: OK")


if __name__ == "__main__":
    radial_and_poles()
    gram_pencils()
    incidence()
