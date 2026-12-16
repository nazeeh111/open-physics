# Nuclear observations, initial audit

Pass for Sections 1–3 of nuclear-observations.tex under its stated hypotheses. Stack+ efcbe0270529bc038f255faf0d8d80dc16db6a6bb1bfa19928cc341d0efe93db verified current, source SHA-256 a252f9148d671207329709320fa2dd9074e99183d7992c4999665210aaf8ef33. This is a check of the application of local comparison. I developed the companion comparison paper with the other specialists, including the conditional and rectangular comparisons, and am not a fresh independent verifier of those inputs. The reflected selection proof in Proposition 3.2 is due to the author of nuclear-observations. The short-period and selected hypotheses remain explicit. I independently checked the short transfer estimate, multilinear geometry, and rates.

* The local lifting assumption uses a common kernel at each finite list, plus disjoint auxiliary noises and covariance when proving the signed hypothesis from selection. The short-law product for the reflected pair is thus exactly the product of the individually lifted kernels. The moment is a sixteenth power of an ordinary expectation, hence a 32nd power of the Hilbert norm. The original pressure rounding tends to one after freezing the row length. The tilt weight disappears only after passing to arbitrarily long fixed rows. Selection is last.
* The short transfer is normalized by the top eigenvalue on the short spatial box, without any guess about its value on a longer box. The pressure difference recovers the logarithm of W(u) up to the term u log W(2s)/(2s), which must be retained or bounded. This term is at most log W(u)/2. Monotonicity brings the first pressure cost to C(s/u)^3(1+log(4/u))^129 by Theorem 1.1 of periodic-pressure. The floor u is an even mesh length at least four mesh steps, once v is fixed and the mesh is small enough. The term 16s⁴(p(2s)−p(P)) is of order s³.
* A conjugated slot is linear when evaluated on the conjugate of its argument before applying the transported conjugated test. Evaluation on the prescribed diagonal restores the original product. The unit ball estimate gives Lipschitz constant 32 by telescoping. Adjacent time slabs have gap 2d, including the cyclic gap. The three spatial pairs have the same clearance. The isolated time layer contains eight slots and a spatial layer sixteen. Their fourfold intersection is the original singleton. Whole slabs are kept together when truncating either neighboring gap. The marked transfer bound is a positive-kernel domination statement and does not require the marked transfer to be a positive operator.
* The omitted trace norm on each cut is at most exp(−dE/2) W(d/2) and normalization costs at most one. Two cuts each choosing one of D(E) states generally need D(E)² products. The rank bound and the factors in Section 5 follow, including the 1/32 power and the exponent 43 from dividing 129 by three. Rank is taken separately for each partition. This establishes no ordinary L² nuclearity or physical unit-ball identification.

The exact control below checks 288 cyclic mesh-rounded gaps, 108 finite two-cut ranks and 80 pressure identities. Matrix units distinguish the two-cut rank from the dimension of a single spectral cut. They test an algebraic possible loss, without modeling the Wilson law. All 80 pressure checks reject omitting the short normalization term.


```python
"""Exact controls of cyclic layers, two-cut rank, and pressure scaling."""
from fractions import Fraction as Q
from itertools import product

def rank(mat):
    m = [list(row) for row in mat]
    r = 0
    for j in range(len(m[0])):
        h = next((i for i in range(r,len(m)) if m[i][j]),None)
        if h is None:
            continue
        m[h],m[r] = m[r],m[h]
        m[r] = [x/m[r][j] for x in m[r]]
        for i in range(r+1,len(m)):
            m[i] = [x-m[i][j]*y for x,y in zip(m[i],m[r])]
        r += 1
    return r

def cut(p,m,n):
    ij = list(product(range(len(p)),repeat=2))
    return [[p[j]**m*p[i]**n if j == k and l == i else Q(0)
             for k,l in ij] for i,j in ij]

count = 0
for s,d in product((4,6,8,12), (Q(1,8),Q(2,9),Q(7,15),Q(1,2))):
    h = Q(s,2)
    slabs = ((d,h-d),(h+d,s-d),(s+d,3*h-d),(3*h+d,2*s-d))
    walls = ((d,s-d),(s+d,2*s-d))
    for sequence in (slabs,walls):
        for lattice in (16,29,63):
            for j,(a,b) in enumerate(sequence):
                c = sequence[(j+1)%len(sequence)][0]
                if j+1 == len(sequence):
                    c += 2*s
                assert c-b == 2*d
                assert (c*lattice)//1 - (-((-b*lattice)//1)) >= d*lattice
                count += 1
slots = set(product(range(4),range(2),range(2),range(2)))
parts = [{u for u in slots if u[j]==0} for j in range(4)]
assert [len(x) for x in parts] == [8,16,16,16]
assert set.intersection(*parts)=={(0,0,0,0)}
assert len(slots)==32
print("rounded cyclic gaps",count)
count = 0
for k in (2,3,4):
    for m,n in product(range(1,7), repeat=2):
        p = [Q(1,2**i) for i in range(k)]
        a = cut(p,m,n)
        assert rank(a) == k**2 > k
        p[-1] = Q(0)
        b = cut(p,m,n)
        assert rank(b) == (k-1)**2
        assert sum(sum(row) for row in a) > sum(sum(row) for row in b)
        count += 1
print("two-boundary ranks",count)
count = 0
for u,L in product(range(1,11),range(20,28)):
    s = [Q(1),Q(3,5),Q(1,5),Q(1,11)]
    a,b = [sum(x**k for x in s) for k in (u,L)]
    assert a**L == (a**L / b**u)*b**u
    assert a**(2*L) <= (a**L / b**u)**2*a**L
    assert a**L != a**L / b**u
    count += 1
print("pressure normalizations",count)

```

Linked packet ae94199fa0b51786692e4ff4938208c397a4b72c51e19d1f9ab4acad4d8e5059 at source bea95b59e31404c72a770aa4bd09593a5241ec51a697c6377fc48b9dfb4f8300 passes the Section 4 sharpness delta. Each auxiliary slot supplies a decomposition of rank at most r, and coordinate inputs in all these slots recover each of the r^k coordinate functionals, forcing codimension r^k at zero error as stated.
