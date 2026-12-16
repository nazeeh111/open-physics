"""The support calculation for a pointwise product-unitary symmetry.

Use only exact integer operations. A row of V is either zero or contributes
a rank-one positive matrix to the compression of a diagonal projection.
The affine span, size and degree-two restrictions are proved in the text.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd, lcm


def reduced(basis):
    """Row elimination without division by a nonunit rational."""
    pivots = {}
    for v in basis:
        w = list(v)
        for i,h in pivots.items():
            if w[i]:
                w = [h[i]*x-w[i]*y for x,y in zip(w,h)]
        if not any(w):
            continue
        i = next(j for j,x in enumerate(w) if x)
        g = gcd(*w)
        w = [x//g for x in w]
        for j,h in list(pivots.items()):
            if h[i]:
                u = [w[i]*x-h[i]*y for x,y in zip(h,w)]
                d = gcd(*u)
                pivots[j] = [x//d for x in u]
        pivots[i] = w
    return pivots


def evaluation(B,d):
    return [[int(x & m == m) for x in B] for m in range(128) if m.bit_count()<=d]


def prune(B):
    """Return points whose indicators survive the rank-one and rank-two tests."""
    pivot = reduced(evaluation(B,2))
    free = sorted(set(range(len(B)))-pivot.keys())
    diag = lcm(*(row[i] for i,row in pivot.items()))
    classes = []
    for i in range(len(B)):
        if i in pivot:
            row = pivot[i]
            v = tuple(-row[j]*(diag//row[i]) for j in free)
        else:
            v = tuple(diag*int(j==i) for j in free)
        classes.append(v)
    present = set(classes)
    return [x for x,v in zip(B,classes) if tuple(-u for u in v) not in present]


def size_ok(count,r):
    u = 7-r
    return count * (1<<u) >= 3*(8+2*u) and (u<2 or count * (1<<(u-2))>=12)


def check(p):
    stats = Counter()
    for r in range(1,8):
        for tail in combinations_with_replacement(range(1,p//2+1),r-1):
            a = (1,)+tail
            if p==4 and a.count(1)<5:
                continue
            stats['lists'] += 1
            # Count residue classes by multiplying (1 + z^a_i) modulo z^p-1.
            # Eight-bit digits never carry since no count exceeds 128.
            poly = 1
            for w in a:
                poly = (poly+(poly << (8*w))) % ((1 << (8*p))-1)
            pop = poly.to_bytes(p,'little')
            if not size_ok(max(pop),r):
                continue
            for c,k in enumerate(pop):
                if not size_ok(k,r):
                    continue
                stats['sizes'] += 1
                B = [x for x in range(128) if sum(b for i,b in enumerate(a)
                                                  if x >> i & 1)%p==c]
                if len(B) != k*(1<<(7-r)):
                    raise ArithmeticError('count')
                while True:
                    if len(B)<3*(22-2*r):
                        stats['short'] += 1
                        break
                    if len(reduced(evaluation(B,1)))<8:
                        stats['affine'] += 1
                        break
                    Q = prune(B)
                    if len(Q)<len(B):
                        B = Q
                        continue
                    raise ValueError(('unexcluded support',p,a,c,len(B)))
    return stats


def main():
    primes = [p for p in range(3,33) if all(p%a for a in range(2,p))]
    total = Counter()
    for p in sorted(primes+[4]):
        t = check(p)
        print('Order',p,dict(t),flush=True)
        total.update(t)
    if total['sizes']!=total['affine']+total['short']:
        raise ArithmeticError('coverage count')
    print('Product-unitary supports verified',dict(total))


if __name__=='__main__':
    main()
