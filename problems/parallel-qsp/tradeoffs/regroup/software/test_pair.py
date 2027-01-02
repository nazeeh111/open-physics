"""Independent audits of the exact rational endpoint packet constructor."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import factorial, prod
from random import Random

from pair_partition import assign, certificate, endpoint_products_sq, clip_side, improve


def require(ok):
    if not ok:
        raise ArithmeticError("failed exact check")


def all_partitions(items, q):
    if len(items) <= q:
        yield [items]
        return
    for tail in combinations(items[1:], q-1):
        group = (items[0],) + tail
        rest = tuple(x for x in items if x not in group)
        for other in all_partitions(rest, q):
            yield [group]+other


def direct(roots, packs):
    vals = [(prod(roots[i][0]**2+roots[i][1]**2 for i in pkt),
             prod((roots[i][0]-roots[i][2])**2+roots[i][1]**2 for i in pkt))
            for pkt in packs]
    d = len(packs)
    return [max(prod(v[int(i in selected) ^ swap] for i,v in enumerate(vals))
                for selected in combinations(range(d),p) for swap in (0,1))
            for p in range(1,d//2+1)]


def norm_squared_upper(roots, target):
    # Convex-hull proof for the squared modulus using integer coefficients.
    h = [1]
    for a,b,c in roots:
        factor = [a*a+b*b, 2*(a*a+b*b-a*c), (c-a)**2+b*b]
        v = [0]*(len(h)+2)
        for i,x in enumerate(h):
            for j,y in enumerate(factor):
                v[i+j] += x*y
        h = v
    n = len(h)-1
    h = [x*factorial(i)*factorial(n-i) for i,x in enumerate(h)]
    pending = [(h,factorial(n),0)]
    while pending:
        a, denominator, depth = pending.pop()
        if max(a)*target.denominator <= denominator*target.numerator:
            continue
        require(depth < 40)
        left, right = [a[0]<<n], [a[-1]<<n]
        for r in range(n-1,-1,-1):
            a = [x+y for x,y in zip(a,a[1:])]
            left.append(a[0]<<r)
            right.append(a[-1]<<r)
        pending.append((left,denominator<<n,depth+1))
        pending.append((right[::-1],denominator<<n,depth+1))


def small(roots,d,refine):
    n = len(roots)
    labels = assign(roots,d)
    num = direct(roots,labels)
    require(num == endpoint_products_sq(roots,labels))
    scores = [direct(roots,trial)
              for trial in all_partitions(tuple(range(n)),n//d)]
    opt = list(map(min,zip(*scores)))
    require(all(x >= y for x,y in zip(num,opt)))
    bounds = certificate(roots,labels,refine)
    for b,(lo,hi) in zip(num,bounds):
        if b:
            require(0 < lo <= hi and hi/lo == Q(2*refine,2*refine-1)**2)
            norm_squared_upper(roots,b/lo)
        else:
            require(lo == hi == 0)
    better = improve(roots,labels)
    after = direct(roots,better)
    require(all(x<=y for x,y in zip(after,num)))
    if n==2*d:
        require(num==opt)
    return (len(scores), len(num), sum(x == y for x,y in zip(num,opt)),
            sum(x == y for x,y in zip(after,opt)))


def cap_trials():
    rng = Random(543)
    for t in range(500):
        n = rng.randrange(2,150)
        ratios = sorted([Q(1+rng.randrange(10**7),1+rng.randrange(10**5))
                         for _ in range(n)],reverse=True)
        product = prod(max(x,1) for x in ratios)
        budget = [Q(1),product,product*2,Q(rng.randrange(300)+1),
                  1+(product-1)*Q(rng.randrange(1,50),50)][t%5]
        clipped = clip_side(ratios,budget)
        require(all(0 < x <= y for x,y in zip(clipped,ratios)))
        observed = prod(ratios)/prod(clipped)
        target = min(product,budget)
        require(target <= observed <= target*Q(n+1,n)**n)
    print("clipping trials",500)


def exceptional_pairs():
    # A finite outward displacement can sort an actual zero after a
    # near-zero occurrence. Test poles, ties, and extreme finite ratios.
    k = 10**15
    options = [(0,0,1),(1,0,1),(1,0,k),(k-1,0,k),(1,1,3),(1,0,2)]
    for d in (2, 3):
        all_pairs = list(all_partitions(tuple(range(2*d)), 2))
        for roots in combinations_with_replacement(options, 2*d):
            target = list(map(min,zip(*(direct(roots,p) for p in all_pairs))))
            require(direct(roots,assign(roots,d)) == target)
    for d, q in [(2, 3), (7, 4)]:
        roots = options[:3]+[(1,0,2)]*(d*q-3)
        require(endpoint_products_sq(roots,assign(roots,d)) == [0]*(d//2))


def main():
    exceptional_pairs()
    cap_trials()
    rng = Random(8970)
    print("d q instances partitions selection_sizes raw_optimal after_exchanges")
    totals = []
    for d,q in [(2,1),(4,1),(2,2),(3,2),(4,2),(2,3),(3,3),(2,4),(5,2)]:
        n = d*q
        cases = [[(0,0,1),(1,0,1)]+[(1,0,2)]*(n-2),
                 [(1,0,2)]*n, [(1,0,10**40)]+[(13,0,19)]*(n-1)]
        for j in range(8):
            roots = [(rng.randrange(1,40),0 if j<4 else rng.randrange(-8,9),41)
                     for _ in range(n)]
            cases.append(roots)
        summary = [small(z,d,3) for z in cases]
        sums = [len(cases)] + list(map(sum,zip(*summary)))
        totals.append(sums)
        print(d,q,*sums)
    print("total",*map(sum,zip(*totals)))
    for d,q in [(7,4),(12,5),(32,4),(16,16)]:
        n = d*q
        roots = [(1,0,3+10*i*i) for i in range(1,d//2+1)]
        roots += [(1,1,3),(2,0,3)] * ((n-len(roots))//2)
        roots += [(2,1,3)]*(n-len(roots))
        groups = assign(roots,d)
        brackets = certificate(roots,groups,2)
        require(all(x>0 and y*9==x*16 for x,y in brackets))
        if d<=12:
            require(direct(roots,groups)==endpoint_products_sq(roots,groups))
        print("larger",d,q,"certified selection sizes",len(brackets))
    print("passed")


if __name__ == "__main__":
    main()
