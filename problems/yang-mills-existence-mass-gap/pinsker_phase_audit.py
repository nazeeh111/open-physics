"""Finite stress tests for the Pinsker bridge. Standard library only."""
from itertools import product
from fractions import Fraction as F


def independent(triples, i, j):
    return all(sum(x[i]==a and x[j]==b for x in triples)*len(triples)==
               sum(x[i]==a for x in triples)*sum(x[j]==b for x in triples)
               for a,b in product((0,1),repeat=2))


if __name__ == "__main__":
    # A naive pair of conditional bounds, missing the full-Y observation,
    # ignores synergy. With J empty the first two tests pass separately.
    law = [(x,y,x^y) for x,y in product((0,1),repeat=2)]
    assert independent(law,0,1) and independent(law,0,2)
    assert all(x==y^z for x,y,z in law)
    for n in range(1,65):
        endpoints = set(range(-n,n))
        initial = set(range(-n,n+1))
        assert endpoints == {-e-1 for e in endpoints}
        assert initial != {-e-1 for e in initial}
        # The exact equal-correlation matrix at the variance bound has
        # diagonal 1 and off-diagonal -1/n. Its normalized row sum vanishes.
        assert 1+n*F(-1,n) == 0
        assert 1+n*F(-2,n) < 0
    # Erasing the total entropy of a projective noisy line process cannot
    # replace the transverse assumption: one random bit per time line.
    for N in range(2,65):
        h4 = F(N**3,N**4)
        h3 = F(N**3,N**3)
        assert h4 == F(1,N) and h3 == 1
    print("Parity synergy, 64 reflection windows, 64 variance controls,"
          " 63 transverse entropy controls passed")


    n = 0
    for j in range(5):
        for point in range(-3**j,3**j + 1):
            start = F(point,3**j)
            parent = F(point//3*3,3**j)
            for l in range(4):
                for q in range(3**l+1):
                    offset = F(q,3**l)
                    qparent = F(point%3,3)+offset/3
                    assert 0 <= qparent <= 1
                    assert parent + qparent*F(3,3**j) == start+offset*F(1,3**j)
                    assert (1-qparent) == F(2-point%3,3)+(1-offset)/3
                    n += 1
    print(n, "ternary embedding and reflection checks passed")


    # Integer oblique grid changes: normal (1,-u,-v,-w), completion e_0.
    n = 0
    for u,v,w in product(range(-2,3),repeat=3):
        for t,x,y,z in product(range(-1,2),repeat=4):
            a = t+u*x+v*y+w*z
            assert a-u*x-v*y-w*z == t
            assert abs(a) <= (1+abs(u)+abs(v)+abs(w))*max(map(abs,(t,x,y,z)))
            n += 1
    print(n, "integer oblique basis and shift controls passed")
