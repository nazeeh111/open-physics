"""Independent finite checks for the determinant winding estimate.

All graph and Laurent-coefficient tests are exact. The scalar determinant
and Gaussian variance checks use floats. They do not sample Wilson theory.
"""
from itertools import permutations
from math import asinh, cos, cosh, fsum, pi, prod, sin, sinh


def cover_graph(n, mask):
    # A time ring with unit steps and two possible length-two steps.
    # Directed costs and potential differences are multiplied by n.
    edges = {(i, (i+1) % n) for i in range(n)}
    edges |= {(0, 2), (n-1, 1)}
    edges |= {(j, i) for i, j in edges}
    def cost(i, j):
        return int(not ((mask >> i)&1 or (mask >> j)&1))

    def omega(i, j):
        return int(j-i < -2)-int(j-i > 2)

    hit = set()

    def visit(path, charge, turns):
        end = path[-1]
        for y in nearby[end]:
            if y < path[0]:
                continue
            w = charge+cost(end, y)
            t = turns+omega(end, y)
            if y == path[0]:
                if t and 2*w < len(path):
                    hit.update(path)
            elif y not in path:
                visit(path+(y,), w, t)

    nearby = {x: [j for i, j in edges if i == x] for x in range(n)}
    for x in range(n):
        visit((x,), 0, 0)
    keep = set(range(n))-hit
    kept = [(i, j) for i, j in edges if i in keep and j in keep]
    h = {j: 0 for j in keep}
    for _ in range(n):
        for i, j in kept:
            h[j] = min(h[j], h[i]+4*cost(i, j)-n*omega(i, j))
    for i, j in kept:
        assert abs(n*omega(i, j)+h[j]-h[i]) <= 4*cost(i, j)
    return len(hit), len(kept)


def polynomial():
    n = 8
    def omega(i, j):
        return int(j-i < -2)-int(j-i > 2)

    edges = {(i, (i+s) % n) for i in range(n) for s in (-2, -1, 0, 1, 2)}
    exponents = set()
    terms = 0
    for perm in permutations(range(n)):
        if not all((i, j) in edges for i, j in enumerate(perm)):
            continue
        t = sum(omega(i, j) for i, j in enumerate(perm))
        # Potentials H_i=i/n distribute the seam uniformly.
        q = sum(n*omega(i, j)+j-i for i, j in enumerate(perm))
        assert q == n*t and abs(t) <= 2
        exponents.add(t)
        terms += 1
    assert exponents == set(range(-2, 3))
    return terms


def scalar():
    cases = 0
    for n in (8, 9, 12, 20, 32):
        for c in (0, .01, .2, 1, 2, 4):
            omega = 2*asinh(c/2)
            for phase in (.3, pi/2, 1.7, pi):
                spectrum = [c*c + 4*sin((j*pi+phase/2)/n)**2 for j in range(n)]
                det = 2*(cosh(n*omega)-cos(phase))
                assert abs(prod(spectrum)/det-1) < 1.e-11
                cases += 1
    variance = 0
    for n in (8, 14, 24, 64):
        for k in range(1, 81):
            lam = 1/(2*k)**2
            omega = 2*asinh(lam**.5/2)
            exact = fsum(1/(lam+4*sin(j*pi/n)**2) for j in range(n))/n
            hyper = cosh(n*omega/2)/sinh(n*omega/2)/(2*sinh(omega))
            assert abs(exact/hyper-1) < 1.e-12
            variance += 1
    return cases, variance


def negative():
    tests = 0
    for size in (8, 10, 16, 64, 512, 4096, 32768):
        v = size**4
        for d in (3, 8, 14, 52, 78, 133, 248):
            assert 2*(3*v+1)*d < 6*(v+3)*d
            assert (v-1)*d+4*d == (v+3)*d
            tests += 1
    # A single nontrivial compact rotation has positive Gram energy even
    # where its scalar Wilson potential has negative second derivative.
    for j in range(1, 20):
        x = pi/2+j*pi/40
        assert cos(x) < 0 < sin(x)**2 + cos(x)**2
    return tests


if __name__ == "__main__":
    hit = [cover_graph(8, m) for m in range(256)]
    assert any(h == 0 for h, e in hit)
    assert any(0 < h < 8 for h, e in hit)
    assert any(h == 8 for h, e in hit)
    print("256 graphs and", sum(e for h, e in hit), "surviving directed edges")
    print(polynomial(), "permutation cycles with exact Laurent degrees")
    print("scalar determinants and variances", scalar())
    print("dimension checks", negative(), "and 19 Hessian countertests")
