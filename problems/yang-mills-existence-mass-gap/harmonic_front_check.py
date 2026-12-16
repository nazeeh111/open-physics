"""Exact clamped harmonic endpoint tests. Python standard library."""
from fractions import Fraction as Q
from random import Random


def check(n, d, transverse, rng):
    rate = Q(d)**2
    shift = Q(0 if transverse else d)
    curl = Q(d if transverse else 0)
    y = [0]*n+[0]
    y[n-1] = Q(1)
    for j in range(n-1, 0, -1):
        y[j-1] = (2+rate)*y[j]-y[j+1]
    u = [a/y[0] for a in y]
    w = [shift*sum(u[j+1:n]) for j in range(n)]
    J = [u[j+1]-u[j]+shift*w[j] for j in range(n)]
    assert all(J[j]-J[j-1] == curl**2*u[j] for j in range(1, n))
    assert J[-1] == -u[-2]
    assert all(shift*t == -shift*u[-2] for t in J)
    a = [[Q(rng.randrange(-8, 9)) for _ in range(n+1)] for _ in range(2)]
    a[0][0], a[1][0] = Q(3), Q(-5)
    v = [[Q(rng.randrange(-8, 9)) for _ in range(n)] for _ in range(2)]

    def action(b, z):
        return (sum((b[j+1]-b[j]+shift*z[j])**2 for j in range(n))
                + sum((curl*b[j])**2 for j in range(1, n)))/2

    direct = Q(0)
    right = Q(0)
    first = Q(0)
    temporal = Q(0)
    for x in (0, 1):
        delta = a[1-x][0]-a[x][0]
        b = [p+delta*t for p, t in zip(a[x], u)]
        z = [p+delta*t for p, t in zip(v[x], w)]
        direct += action(b, z)-action(a[x], v[x])
        first -= (a[x][0]+delta/2)*delta*J[0]
        right -= a[x][-1]*delta*u[-2]
        temporal -= sum((p+delta*t/2)*shift*delta*u[-2]
                        for p, t in zip(v[x], w))
    assert first == 0
    assert direct == right+temporal
    if temporal:
        assert direct != right-temporal
    return bool(temporal)


def main():
    rng = Random(470283)
    n, k = 0, 0
    for m in (1, 2, 3, 4, 7, 8, 12, 16, 32):
        for d in (0, Q(1, 8), Q(1, 2), 1, 2):
            for t in (False, True):
                n += 1
                k += check(m, d, t, rng)
    assert k > 30
    print(f"{n} harmonic pair identities, {k} time-sign controls")


if __name__ == "__main__":
    main()
