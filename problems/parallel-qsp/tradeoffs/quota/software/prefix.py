"""Exact finite checks for the one-quota approximation and two-prefix search.

Run python3 -BSO quota220.py. Costs are unnormalized row prices. The full
approximation grid is used on a small case only. The eight-site stress
case exercises the two-threshold search and rounding on a prescribed grid.
"""
from bisect import bisect_left
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, prod


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def values(sites, x):
    return tuple((x-a)**2+h for a,h in sites)


def grid(sites, eta):
    R = 2*ceil(4*len(sites)/eta)
    edges = sorted({Q(-1), Q(1)} | {a for a,h in sites if -1<a<1})
    return tuple(a+(b-a)*Q(k,R)
                 for a,b in zip(edges,edges[1:]) for k in range(1,R))


def rows(n, m):
    return [sum(1 << i for i in row) for row in combinations(range(n),m)]


def chosen(weights, G):
    return prod(x for i,x in enumerate(weights) if G >> i & 1)


def price(X, Y, S):
    return chosen(X,S)*chosen(Y,~S)


def greedy(X, Y, m, G, d):
    """Smallest price for a class, with None denoting an empty class."""
    if X == Y:
        return prod(X) if len(X)-G.bit_count() >= m-d else None
    order = sorted(range(len(X)), key=lambda i:(not Y[i], X[i]/Y[i] if Y[i] else 0))
    S = 0
    for i in order:
        if G >> i & 1:
            if d == 0:
                continue
            d -= 1
        S |= 1 << i
        if S.bit_count() == m:
            return price(X,Y,S)
    return None


def weights(ratios, s, t):
    """Return 2^u from the multiplicative thresholds 2^s, 2^t."""
    return tuple(min(t/s,max(Q(1),t/r)) for r in ratios)


def bucket(U, D):
    P = U**D
    j = P.numerator.bit_length()-P.denominator.bit_length()
    if P.numerator < (P.denominator << j):
        j -= 1
    require(j >= 0 and (1 << j) <= P < (2 << j), "floor")
    return j


def representatives(U, V, D):
    """Integer total -> least product of V and a group realizing it."""
    table = {0:(Q(1),0)}
    for i,(u,v) in enumerate(zip(U,V)):
        increment = bucket(u,D)
        stage = table.copy()
        for z,(value,G) in table.items():
            w = z+increment
            candidate = (value*v, G | (1<<i))
            if w not in stage or candidate < stage[w]:
                stage[w] = candidate
        table = stage
    return table


def duals(samples, m, d, base):
    for X,Y in product(samples,repeat=2):
        ratios = [x/y for x,y in zip(X,Y)]
        for s,t in combinations(sorted(set(ratios)),2):
            U = weights(ratios,s,t)
            C = (prod(Y)*t**m/(t/s)**d /
                 prod(max(Q(1),t/a) for a in ratios))
            # A strict optimum cannot bind at a dual entirely below baseline.
            if C*prod(U) > base:
                yield C*prod(U),X,Y,U,C


def approximate(samples, m, D):
    """Run all dual guesses. The input grid must have strictly positive values."""
    n = len(samples[0])
    all_labels = (1<<n)-1
    base = answer = max(map(prod,samples))
    guesses = 0
    for d in range(m):
        A = sorted(duals(samples,m,d,base),reverse=True)
        B = sorted(duals(samples,m,m-1-d,base),reverse=True)
        for (up,X,Y,U,c),(vp,Z,W,V,e) in product(A,B):
            # If the guessed bounds were tight at an improving optimum,
            # even their independent maxima would beat the incumbent.
            if up<=answer or vp<=answer:
                continue
            guesses += 1
            for _,G in representatives(U,V,D).values():
                a = greedy(X,Y,m,G,d)
                b = greedy(Z,W,m,all_labels^G,m-1-d)
                require(a is None or a >= c*chosen(U,G), "first lower bound")
                require(b is None or b >= e*chosen(V,~G), "second lower bound")
                answer = max(answer, min(x for x in (a,b) if x is not None))
    return answer, guesses


def prefixes(order):
    G = 0
    yield G
    for i in order:
        G |= 1<<i
        yield G


def enumerate_groups(samples, m):
    n = len(samples[0])
    P = set()
    for X,Y in product(samples,repeat=2):
        order = sorted(range(n), key=lambda i:X[i]/Y[i])
        chain = list(prefixes(order))
        P.update((A,C) for j,A in enumerate(chain) for C in chain[:j+1])
    groups = set()
    for (A,C),(B,E) in product(P,repeat=2):
        flex = A & B
        agree = flex & ~(C^E)
        if flex.bit_count() >= m or agree.bit_count()*m >= n:
            continue
        initial = (((1<<n)-1)^B) | (C & flex & ~E)
        subset = agree
        while True:
            groups.add(initial|subset)
            if not subset:
                break
            subset = (subset-1)&agree
    return groups


def exhaustive(samples, m, groups):
    n = len(samples[0])
    masks = rows(n,m)
    table = [[price(X,Y,S) for S in masks] for X,Y in product(samples,repeat=2)]
    best = max(map(prod,samples))
    for G in groups:
        counts = [(S&G).bit_count() for S in masks]
        for d in range(m):
            A = [j for j,x in enumerate(counts) if x<=d]
            B = [j for j,x in enumerate(counts) if x>d]
            def optimum(indices):
                return max(min(row[j] for j in indices) for row in table)
            best = max(best,min(optimum(indices) for indices in (A,B) if indices))
    return best


def zero_check():
    sites = [(Q(x),Q(0)) for x in (-1,-1,0,1)] + [(Q(0),Q(1)), (Q(2),Q(1,4))]
    samples = [values(sites,x) for x in (-1,Q(-1,3),0,Q(1,2),1)]
    count = zeros = empty = 0
    for m in (1,2,3):
        masks = rows(len(sites),m)
        for X,Y in product(samples,repeat=2):
            costs = {S:price(X,Y,S) for S in masks}
            for G,d in product(range(1<<len(sites)),range(m)):
                truth = min((c for S,c in costs.items() if (S&G).bit_count()<=d),
                            default=None)
                require(greedy(X,Y,m,G,d) == truth, "zero-aware filling")
                zeros += truth == 0
                empty += truth is None
                count += 1
    print("Fixed class checks",count,"zero minima",zeros,"empty classes",empty)


def grid_check():
    eta = Q(1,3)
    tiny = Q(1,2**128)
    sites = [(x,Q(0)) for x in (-1,0,tiny,2*tiny,1)] + [(tiny,tiny**3),(Q(2),Q(0))]
    samples = grid(sites,eta)
    R = 2*ceil(4*len(sites)/eta)
    keep = Q(R-2,R)**2
    require(keep**len(sites)>=1-eta/2,"grid factor")
    probes = set(samples) | {-1,0,tiny,2*tiny,1}
    probes.update((a+b)/2 for a,b in zip(sorted(probes),sorted(probes)[1:]))
    for x in probes:
        i = bisect_left(samples,x)
        neighbors = samples[max(0,i-1):i+1]
        require(any(all(a>0 and a>=b*keep for a,b in zip(values(sites,y),values(sites,x)))
                    for y in neighbors), "grid move")
    print("Close-root grid checks",len(probes),"grid nodes",len(samples))


def full_grid_check():
    # The exact optimum is 16, attained by asking about the root -1 and
    # choosing the corresponding opposite endpoint for each label.
    sites = [(Q(-1),Q(0)),(Q(1),Q(0))]
    eta = Q(4,5)
    nodes = grid(sites,eta)
    samples = [values(sites,x) for x in nodes]
    best = exhaustive(samples,1,range(4))
    got,guesses = approximate(samples,1,ceil(4/eta))
    require(got<=best<=16 and got>=(1-eta)*16, "full-grid bound")
    print("Full grid",len(samples),"threshold pairs",guesses,"price",got,"optimum",16)


def stress():
    # For each pair of rational ratios r,s find Q_i with
    # Q_i(1)/Q_i(0)=r, Q_i(-1)/Q_i(0)=s.
    pairs = [(Q(1,8),Q(4))]*3 + [(Q(4),Q(1,8))]*3
    pairs += [(Q(27,10),Q(11,4)), (Q(2708,1000),Q(57,20))]
    sites = []
    for r,s in pairs:
        c = 2/(r+s-2)
        a = c*(s-r)/4
        require(c>a*a, "nonpositive height")
        sites.append((a,c-a*a))
    samples = [values(sites,x) for x in (-1,0,1)]
    base = prod(samples[1])
    require(base == max(map(prod,samples)), "baseline")
    m = 3
    U,V = [weights(u,Q(1,8),Q(4)) for u in zip(*pairs)]
    D = 80
    bins = [bucket(u,D) for u in U]
    require(bins[-2]==bins[-1] and U[-2]!=U[-1], "nontrivial collision")
    table = representatives(U,V,D)
    all_groups = range(256)
    reference = {}
    for G in all_groups:
        z = sum(j for i,j in enumerate(bins) if G>>i & 1)
        candidate = (chosen(V,G),G)
        if z not in reference or candidate < reference[z]:
            reference[z] = candidate
    require(reference == table, "dynamic program")
    # At this pair of threshold guesses, a collision trades a strict
    # loss on the first side for a strict improvement on the second.
    original = 0b01000111
    representative = table[sum(bins[i] for i in (0,1,2,6))][1]
    def price_pair(G):
        return (greedy(samples[2],samples[1],m,G,1)/base,
                greedy(samples[0],samples[1],m,255^G,1)/base)
    first,second = price_pair(original)
    a,b = price_pair(representative)
    require(representative==0b10000111 and a<first<second<b, "merged choice")
    require(a**D*2**len(sites)>=first**D, "rounding at the merged state")
    print("One merged price pair",first,second,"becomes",a,b)
    exact = exhaustive(samples,m,all_groups)
    require(exact==first*base, "original group optimality")
    short = enumerate_groups(samples,m)
    require(exhaustive(samples,m,short)==exact,"short enumeration")
    approx,guesses = approximate(samples,m,D)
    require(approx<=exact and approx**D*2**len(sites)>=exact**D, "log guarantee")
    print("Rational three-point grid",len(short),"prefix groups against 256")
    print("Distinct DP sums",len(table),"threshold pairs",guesses)
    print("Prices relative to grid diagonal",exact/base,approx/base)


if __name__ == "__main__":
    zero_check()
    grid_check()
    full_grid_check()
    stress()
