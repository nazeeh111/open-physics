"""Bound projective orders of product unitaries preserving the code.

The first pass counts error images at each eigenvalue. Survivors are
checked over the rationals by signed diagonal moments. There is no
numerical optimizer and no stored solution.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, lcm
from product import reduced, evaluation


def candidates(p,stats):
    # The only composite divisors tested are 8, 9, 12. For the first
    # two and for primes a unit coefficient can always be made one.
    for u in range(7):
        head = (0,)*u + (() if p==12 else (1,))
        t = 8+2*u
        for others in combinations_with_replacement(range(1,p//2+1),7-len(head)):
            a = head+others
            if gcd(p,*a)!=1:
                continue
            poly = 1
            for w in a:
                poly = (poly+(poly << (8*w))) % ((1 << (8*p))-1)
            counts = poly.to_bytes(p,'little')
            double = p>=7 and p not in (8,9,12)
            if max(counts)<(2*t if double else t) or sum(v//t for v in counts)<3:
                continue
            # A unit power followed by bit complements, then a permutation.
            changes = []
            for z in range(1,p):
                if gcd(z,p)!=1:
                    continue
                w = [z*b%p for b in a]
                q = tuple(sorted(min(x,p-x) for x in w))
                if q<a:
                    break
                if q==a:
                    changes.append((z,sum(x for x in w if 2*x>p)))
            else:
                values = [sum(w for j,w in enumerate(a) if x >> j & 1)%p for x in range(128)]
                bands = {i:[x for x,j in enumerate(values) if i==j]
                         for i,v in enumerate(counts) if v>=t}
                choices = [i for i,B in bands.items() if len(reduced(evaluation(B,1)))==8]
                h = [8]+[0]*(p-1)
                for w in a:
                    h[w] += 1
                    h[-w] += 1
                for b in combinations_with_replacement(choices,3):
                    if len(set(b))==1 or (double and len(set(b))==3):
                        continue
                    if any(sum(h[(i-v)%p] for v in b)>count for i,count in enumerate(counts)):
                        continue
                    shifts = (0,p//2) if p%2==0 and p//2 in a else (0,)
                    if any(tuple(sorted((z*c-s-r)%p for c in b))<b
                           for z,s in changes for r in shifts):
                        continue
                    stats['tested'] += 1
                    yield a,b,[(k,bands[i]) for i,k in Counter(b).items()]


def singletons(Y,t):
    result = []
    for k,B in Y:
        if k>1:
            R = reduced(evaluation(B,2))
            delete = {i for i,row in R.items() if sum(x!=0 for x in row)==1}
            B = [x for i,x in enumerate(B) if i not in delete]
            if len(B)<k*t or len(reduced(evaluation(B,1)))<8:
                return None
            for i in range(7):
                for j in range(i):
                    cells = Counter(x & ((1 << i) | (1 << j)) for x in B)
                    if len(cells)<4 or min(cells.values())<k:
                        return None
        result.append((k,B))
    return result


def col(x,d):
    return [1-2*((x & j).bit_count()%2) for j in range(128) if j.bit_count()<=d]


def signed_minimum(Y):
    # One probability distribution per distinct eigenvalue, temporarily
    # dropping nonnegativity. The first distribution has mass one.
    # Equalities for all degree-two characters include equal masses.
    sites = [(i,k,x) for i,(k,B) in enumerate(Y) for x in B]
    m = len(sites)
    A = [[int(i==0) for i,k,x in sites]+[1]]
    for i in range(1,len(Y)):
        columns = [[(int(j==0)-int(j==i))*v for v in col(x,2)] for j,k,x in sites]
        A.extend(list(r)+[0] for r in zip(*columns))
    H = reduced(A)
    if m in H:
        return None
    s = lcm(*(row[i] for i,row in H.items()))
    D = [[k*v for v in col(x,3)[1:]] for _,k,x in sites]
    factor = [{1:5,2:1,3:3}[mask.bit_count()] for mask in range(1,128) if mask.bit_count()<=3]

    def part(j):
        return [sum(r[j]*(s//r[i])*a for (i,r),a in zip(H.items(),v)) for v in cols]

    cols = list(zip(*(D[i] for i in H)))
    C = part(m)

    def inner(u,v):
        return sum(x*y*z for x,y,z in zip(u,v,factor))

    # Orthogonalize the free directions in the weighted Euclidean norm.
    basis = []
    q = Fraction(inner(C,C))
    for j in range(m):
        if j in H:
            continue
        x = [s*a-b for a,b in zip(D[j],part(j))]
        for v,h in basis:
            b = inner(x,v)
            if b:
                x = [h*d-b*e for d,e in zip(x,v)]
                g = gcd(*x) or 1
                x = [d//g for d in x]
        if any(x):
            h = inner(x,x)
            q -= Fraction(inner(x,C)**2,h)
            basis.append((x,h))
    return q/(3*s)**2


def main():
    orders = [p for p in range(5,33) if all(p%z for z in range(2,p)) or p in (8,9,12)]
    total = Counter()
    for p in orders:
        stats = Counter()
        lower = []
        for a,b,Y in candidates(p,stats):
            q = signed_minimum(Y)
            if q is not None and q<=1:
                W = singletons(Y,8+2*a.count(0))
                if W is None:
                    stats['rank'] += 1
                    continue
                q = signed_minimum(W)
            if q is None:
                stats['inconsistent'] += 1
            elif q>1:
                stats['moment'] += 1
                lower.append(q)
            else:
                raise ValueError(('not excluded',p,a,b,str(q)))
        print('Order',p,dict(stats),'minimum',min(lower,default=None),flush=True)
        total.update(stats)
    if total['tested']!=sum(total[x] for x in ('inconsistent','rank','moment')):
        raise ArithmeticError('case count')
    print('Setwise order test passed.',dict(total))


if __name__=='__main__':
    main()
