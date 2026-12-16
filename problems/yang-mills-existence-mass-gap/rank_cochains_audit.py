"""Independent GF(2) quotient counts and exact D=2–3 finite transfer spectra."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def dual_data(ns):
    vertices = list(product(*(range(n) for n in ns)))
    d = len(ns)
    v = len(vertices)
    def advance(x,i):
        return tuple((a+(j==i))%n for j,(n,a) in enumerate(zip(ns,x)))
    edge = {(x,i):1<<(j*d+i) for j,x in enumerate(vertices) for i in range(d)}
    squares = []
    for x in vertices:
        for i,j in combinations(range(d),2):
            squares.append(edge[x,i]^edge[advance(x,i),j]^edge[advance(x,j),i]^edge[x,j])
    seam = [sum(edge[x,i] for x in vertices if x[i]==0) for i in range(d)]
    lines = []
    for x in vertices:
        for i in range(d):
            if x[i]==0:
                lines += [sum(edge[y,i] for y in vertices
                              if y[:i]+y[i+1:]==x[:i]+x[i+1:])]
    return v,squares,seam,lines


def rank(vs):
    pivots = {}
    for x in vs:
        while x:
            j = x.bit_length()
            if j in pivots:
                x ^= pivots[j]
            else:
                pivots[j] = x
                break
    return len(pivots)


def checks():
    geom = 0
    for d in range(2,6):
        for ns in product([2,3],repeat=d):
            v,squares,seam,lines = dual_data(ns)
            assert all((x&y).bit_count()%2==0 for x in squares for y in seam)
            r = rank(squares)
            assert r == (d-1)*(v-1)
            assert len(squares)-r == comb(d-1,2)*v+d-1
            assert rank(squares+lines) == r+d
            geom += 1
    states = 0
    for ns in [(2,),(3,),(4,),(2,2)]:
        # Reconstruct the spatial convolution kernel in each fibre
        # of the spatial divergence, then diagonalize by characters.
        v,squares,seam,lines = dual_data(ns)
        d = len(ns)
        def sums(rows):
            out = [0]
            for x in rows:
                out += [a^x for a in out]
            return out
        L = sums(lines)
        B = sums(squares)
        Z = sorted(set(a^b for a in L for b in B))
        assert len(Z)==2**(d*v-v+1)
        chars = {tuple(1-2*((a&b).bit_count()%2) for a in Z)
                 for b in range(2**(d*v))}
        assert len(chars) == len(Z)
        for x in (Q(1,3),Q(2,3)):
            f = [sum(x**(w^z).bit_count() for z in B if (w^z) in L)/2**(comb(d,2)*v)
                 for w in Z]
            eig = sorted(y for h in chars if (y:=sum(a*b for a,b in zip(h,f)))!=0)
            expected = sorted(prod((1+s*x**a)**(v//a) for a,s in zip(ns,signs))
                              for signs in product([-1,1],repeat=d))
            assert eig == expected
            states += len(chars)
    print(geom, "cochain geometry tests and",states, "finite character multipliers")


if __name__ == "__main__":
    checks()
