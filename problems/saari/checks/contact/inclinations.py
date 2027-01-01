"""Exact leading equations for the spatial contact construction.

K and all higher row and column scalings have been removed. The normalized
matrix entries in the two limiting rank checks are rational.
"""
from fractions import Fraction as Q
from math import prod


def invertible(rows):
    """Exact elimination of a small square matrix."""
    b = [list(row) for row in rows]
    n = len(b)
    assert all(len(row)==n for row in rows)
    for k in range(n):
        pivot = next((i for i in range(k,n) if b[i][k]), None)
        if pivot is None:
            return False
        b[k], b[pivot] = b[pivot], b[k]
        for i in range(k+1, n):
            factor = b[i][k]/b[k][k]
            for j in range(k+1, n):
                b[i][j] -= factor*b[k][j]
    return True


def setup(r, second=Q(3, 5)):
    assert r >= 2 and 0 < second < 1
    a = {j:4**(j-1) for j in range(1,r+2)}
    nodes = sorted(list(a.values())+[9*a[i] for i in range(1,r)])
    assert len(set(nodes)) == 2*r

    def poly(j,y,exclude=None):
        return prod(a[i]-y for i in range(1,r+1) if i!=j and i!=exclude)

    def qprime(y):
        return prod(y-b for b in nodes if b!=y)
    v = {y:Q(1,qprime(y)) for y in nodes}
    rho = v[9]/v[1]*Q(poly(1,1),39*poly(1,9))
    c2 = [None,4*rho/(5*rho-1),second**2]+[Q(16,25)]*(r-2)
    assert 0 < c2[1] < Q(4,5)
    assert (1-c2[2]) != 4*(1-c2[1]) and c2[1]!=c2[2]
    F = {r: Q(0)}
    T, B, b = {}, {}, {}
    for i in range(1,r):
        b[i] = 9*a[i]
        B[i] = v[b[i]]
        F[i] = B[i]*Q(poly(i,a[i]),39*poly(i,b[i]))*(5*c2[i]-4)/c2[i]
    assert F[1] == v[1]
    for i in range(1,r):
        T[i] = v[a[i+1]]-F[i+1]
    T[r] = v[a[r+1]]
    return a, c2, F, T, B, b, nodes, poly


def matrices(r, second=Q(3, 5)):
    a, c2, F, T, B, b, nodes, poly = setup(r, second)
    odd, even = [], []
    # Reading the columns as rows gives the transposed Jacobians.
    for i in range(1, r+1):
        f = 4*a[i]
        peak = B.get(i, 0)
        high = b.get(i, 1)
        speed = [F[i]*a[i]**m+T[i]*f**m+peak*high**m
                 for m in range(2*r)]
        odd.append(speed)
        # Multiply the cosine column by the cosine before testing rank.
        Fdot = (peak*Q(poly(i,a[i]),39*poly(i,high))*(15*c2[i]-4)/c2[i]
                if i < r else 0)
        even.append([Fdot*a[i]**m+2*T[i]*f**m+3*peak*high**m
                     for m in range(2*r-1)])
        if i < r:
            even.append([Q(f**m) for m in range(2*r-1)])
    assert [sum(col[m] for col in odd) for m in range(2*r)] == [0]*(2*r-1)+[1]
    for i in range(1, r+1):
        w, x = a[i], 4*a[i]
        P = poly(i, x)
        Pd = -sum(poly(i, x, j) for j in range(1,r+1) if j != i)
        torque = []
        for m in range(2*r):
            value, derivative = P*x**m, Pd*x**m+P*m*x**(m-1) if m else Pd
            torque.append(Q(-112*w*w*derivative-26*w*value-2*w*poly(i,0)*(m==0)))
        odd.append(torque)
    return even, odd


def check():
    for r in range(2, 13):
        for c in (Q(3,5), Q(4,5)):
            even, odd = matrices(r, c)
            assert invertible(even)
            assert invertible(odd)
        print(f"N={r+2:2d}   high ranks {2*r-1:2d} and {2*r:2d}   change at {6*r+2:2d}")
    print("PASS rational limiting systems for 2 choices of inclination per body count")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
