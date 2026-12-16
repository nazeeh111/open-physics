"""Finite exact checks for the determinant Hessian in the smooth gauge argument.

Use a periodic graph compressed by uneven mean-zero constraints. Its incidence
differential is perturbed by a nonsymmetric rank-one term on each edge, with
rational coefficients. Multiaffinity of the resulting determinant permits
independent exact mixed differentiation by evaluating a four-point stencil.
This tests algebraic signs and weighting. It is not a simulation of the
Wilson law or a bound uniform in volume.
"""

from fractions import Fraction as F
from itertools import combinations
from random import Random

rng = Random(0x8C51AC)


def transpose(a):
    return list(zip(*a))


def mul(a, b):
    columns = transpose(b)
    return [[sum(x*y for x,y in zip(row,col)) for col in columns]
            for row in a]


def determinant_inverse(a):
    n = len(a)
    m = [list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(a)]
    det = F(1)
    for i in range(n):
        k = next(j for j in range(i,n) if m[j][i])
        if k!=i:
            det = -det
            m[i],m[k] = m[k],m[i]
        r = m[i][i]
        det *= r
        m[i] = [x/r for x in m[i]]
        for j in range(n):
            if j!=i and m[j][i]:
                old = m[j][i]
                m[j] = [x-old*y for x,y in zip(m[j],m[i])]
    return det,[line[n:] for line in m]


def test(widths):
    n = sum(widths)
    zt = []
    off = 0
    for w in widths:
        for i in range(off+1,off+w):
            zt.append([int(j==i)-int(j==off) for j in range(n)])
        off += w
    z = transpose(zt)
    edges = [(i,(i+1)%n) for i in range(n)] + [(1,n-1),(0,3)]
    size = len(edges)
    d = [[int(x==i)-int(y==i) for i in range(n)] for x,y in edges]
    jac = [row[:] for row in d]
    derivative = [[0]*n for _ in edges]
    for j,(x,y) in enumerate(edges):
        for site in (x,y):
            jac[j][site] += F(rng.randrange(-6,7),128)
            derivative[j][site] = F(rng.randrange(1,9),19)
    rhs = transpose(mul(d,z))
    compressed = mul(rhs,mul(jac,z))
    assert compressed != transpose(compressed)
    delta,inv = determinant_inverse(compressed)
    assert delta > 0
    b = mul(z,mul(inv,rhs))
    tangent = mul(derivative,b)

    def value(*hits):
        modified = [row[:] for row in jac]
        for j in hits:
            modified[j] = [x+y for x,y in zip(modified[j],derivative[j])]
        full = mul(rhs,mul(modified,z))
        return determinant_inverse(full)[0]

    single = [value(i) for i in range(size)]
    for i,t in enumerate(single):
        assert (t-delta)/delta == tangent[i][i]
        # In one direction the determinant is affine since only one row
        # changes before compression.
        assert value(i,i) == 2*t-delta
    incorrect = 0
    for i,j in combinations(range(size),2):
        d2 = value(i,j)-single[i]-single[j]+delta
        minus_log = ((single[i]-delta)*(single[j]-delta)-delta*d2)/delta**2
        assert minus_log == tangent[i][j]*tangent[j][i]
        incorrect += minus_log != tangent[i][j]**2
    assert incorrect >= size

    def weight(i,j):
        k = abs(edges[i][0]-edges[j][0])
        return F(65,64)**min(k,n-k)

    for i in range(size):
        total = sum(weight(i,j)*abs(tangent[i][j]*tangent[j][i])
                    for j in range(size))
        row = sum((weight(i,j)*tangent[i][j])**2 for j in range(size))
        column = sum(tangent[j][i]**2 for j in range(size))
        assert total**2 <= row*column
    return size*(size-1)//2,incorrect


def saturation():
    # f(x) = -log(1+x), x=δ r and local saturation s(x)=δ(1+r-r²/4).
    # The cancellation subtracts f'(0) times the saturation and restores
    # the affine term. The uncorrected Hessian can grow like 1/δ.
    for j in range(4,65):
        delta = F(1,2**j)
        r = F(3,2)
        a = delta*(1+r-r*r/4)
        first = 1-r/2
        second = -1/(2*delta)
        raw = first**2/(1+a)**2 - second/(1+a)
        corrected = raw + second
        assert abs(corrected) <= 2
        assert raw > 1/(3*delta)


if __name__ == "__main__":
    results = [test(w) for w in ((2,3,2),(4,2,3),(2,3,4,2))]
    print(sum(r[0] for r in results), "exact mixed determinant derivatives passed")
    print(sum(r[1] for r in results), "fail under a spurious symmetry assumption")
    saturation()
    print("61 exact checks of the affine correction under saturation passed")
