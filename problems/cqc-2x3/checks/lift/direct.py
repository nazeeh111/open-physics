"""Independent numerical check using full projectors and matrix traces.

This test uses 80-digit Decimal arithmetic and natural logs from Python
3.11 or later. The proofs use the rational intervals in replay.py.
"""
from decimal import Decimal as D, localcontext


def need(ok):
    if not ok:
        raise ArithmeticError("direct check failed")


def close(x, y):
    need(abs(x-y) < D("1e-66"))


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col, strict=True))
             for col in zip(*b)] for row in a]


def product(a, b):
    return [x*y for x in a for y in b]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def form(r, f):
    return sum(dot(row, f)*x for row, x in zip(r, f, strict=True))


def entropy(p):
    need(min(p) >= 0)
    close(sum(p), 1)
    return -sum(x*x.ln() for x in p if x)/D(2).ln()


def spectral(r, eigs):
    close(sum(eigs), 1)
    need(min(eigs) >= 0)
    n = len(r)
    for i in range(n):
        for j in range(n):
            close(r[i][j], r[j][i])
    # The first n traces of powers determine the characteristic polynomial.
    u = r
    for k in range(1, n+1):
        close(sum(u[i][i] for i in range(n)), sum(x**k for x in eigs))
        u = matmul(u, r)
    return entropy(eigs)


def information(r, bases):
    alice, bob = bases
    p = [[form(r, product(f, re))+form(r, product(f, im))
          for re, im in bob] for f in alice]
    return (entropy([sum(row) for row in p])+entropy([sum(c) for c in zip(*p)])
            -entropy([x for row in p for x in row]))


def check():
    a, b, c = (D(k).sqrt() for k in (2, 3, 10))
    Z = [[D(1), D(0)], [D(0), D(1)]]
    X = [[1/a, 1/a], [1/a, -1/a]]
    Q = [([D(i == j) for j in range(3)], [D(0)]*3) for i in range(3)]
    R = [([1/b]*3, [D(0)]*3)]
    for s in [1, -1]:
        R.append(([1/b, -1/(2*b), -1/(2*b)], [D(0), D(s)/2, -D(s)/2]))
    for i in range(2):
        for j in range(2):
            close(dot(X[i], X[j]), int(i == j))
            close(dot(Z[i], X[j])**2, D(1)/2)
    for i, (u, v) in enumerate(R):
        for j, (w, y) in enumerate(R):
            close(dot(u, w)+dot(v, y), int(i == j))
            close(dot(u, y)-dot(v, w), 0)
            close(u[j]**2+v[j]**2, D(1)/3)

    A0, A1 = [3/c, 1/c], [-1/c, 3/c]
    data = [(3, 40, 0, 1, 371250915), (1, 20, 1, 400, 257285184),
            (1, 24, 1, 160, 198642051), (1, 40, 1, 100, 94926421),
            (1, 200, 1, 250, 9035393)]
    for j, k, m, n, expected in data:
        d, e = D(j)/k, D(m)/n
        q = D(1)/4
        noise = e/4
        l0, l1 = 1-q-3*noise, d-e
        weight = 1-l0-l1-6*noise
        u, v = product(A0, Q[0][0]), product(A1, Q[1][0])
        w = product(A1, Q[0][0])
        psi = [l0.sqrt()*x+l1.sqrt()*y for x, y in zip(u, v)]
        close(dot(psi, w), 0)
        r = [[psi[i]*psi[j]+weight*w[i]*w[j]+noise*(i == j) for j in range(6)]
             for i in range(6)]
        s = [[sum(r[3*i+k][3*j+k] for k in range(3)) for j in range(2)]
             for i in range(2)]
        t = [[r[i][j]+r[3+i][3+j] for j in range(3)] for i in range(3)]
        gap = (spectral(s, [q, 1-q])+spectral(t, [1-d, l1+2*noise, 2*noise])
               -spectral(r, [l0+l1+noise, weight+noise]+[noise]*4)
               -information(r, (Z, Q))-information(r, (X, R)))
        need(expected < gap*10**9 < expected+1)
        print("d", d.quantize(D("1e-9")), "e", e, "gap", gap.quantize(D("1e-18")))
    print("Five projector checks passed.")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 80
        check()
