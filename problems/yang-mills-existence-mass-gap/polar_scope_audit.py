"""Jacobi deficiency and translated commutator checks in exact arithmetic."""
from fractions import Fraction as F

v = [F(1), F(1)]
bound = F(2)
for n in range(1,161):
    v.append((v[n]+n*n*v[n-1])/(n+1)**2)
    assert (n+1)**2*v[n+1]-n*n*v[n-1] == v[n]
    assert F(n*(n+2),(n+1)**2) <= 1
    assert F(n+2,(n+1)**3) <= F(2,(n+1)**2)
    bound *= 1 + F(2,(n+1)**2)
    assert (n+2)*abs(v[n+1]) <= bound < 8
print("160 exact Jacobi defect steps and the square-summability majorant passed")


def apply(z, x):
    # z is a Gaussian integer of norm one, representing exp(i t).
    y = [0j]*(len(x)+1)
    for n,c in enumerate(x):
        y[n+1] += z*(n+1)**2*c
        if n:
            y[n-1] += z.conjugate()*n*n*c
    return y


for z in [1+0j,1j,-1+0j,-1j]:
    for n in range(8):
        x = [0j]*n+[1+0j]
        xy = apply(z,apply(1+0j,x))
        yx = apply(1+0j,apply(z,x))
        ans = [a-b for a,b in zip(xy,yx)]
        expected = [0j]*(n+3)
        expected[n] = (z.conjugate()-z)*((n+1)**4-n**4)
        assert ans == expected
print("32 phase commutators passed, including the nonzero translated obstruction")
