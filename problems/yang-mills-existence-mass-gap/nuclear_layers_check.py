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
