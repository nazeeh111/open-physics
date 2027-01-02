"""Generate the short list in Section 7 for one to three sites.

Rows index sites in the given order. Columns index the prescribed loads.
The list includes no infeasible matrices. It need not contain an optimizer.
At most three candidates suffice for the uniform upper bound.
"""


def candidates(counts, loads, b0=1):
    """Return a tuple of possible count matrices. Repeated matrices are removed."""
    counts, loads = tuple(counts), tuple(loads)
    if any(type(v) is not int or v < 1 for v in counts):
        raise ValueError("site multiplicities must be positive integers")
    n, k = sum(counts), len(loads)
    if not 1 <= len(counts) <= 3 or not 2 <= k <= n:
        raise ValueError("require one to three sites and 2 <= width <= degree")
    if any(type(v) is not int or v < 0 for v in loads) or sum(loads) != n:
        raise ValueError("loads must be nonnegative integers with the given sum")
    if type(b0) is not int or b0 < 1 or any(abs(k*v-n) > k*b0 for v in loads):
        raise ValueError("load discrepancy exceeds b0")

    def prefix(m):
        q, r = divmod(m,k)
        return tuple(q+(i<r) for i in range(k))

    def difference(x,y):
        return tuple(a-b for a,b in zip(x,y))

    def subtract(x,seq):
        for y in seq:
            x = difference(x,y)
        return x

    if n <= 3*k*(b0+4):
        # Any one feasible assignment in the bounded-degree regime.
        out = []
        left = list(loads)
        for v in counts:
            row = []
            for j in range(k):
                step = min(left[j],v)
                left[j] -= step
                v -= step
                row.append(step)
            out.append(tuple(row))
        return (tuple(out),)

    out = set()
    # First maximizer and a stable sort break ties by the input order.
    pivot = max(range(len(counts)), key=counts.__getitem__)
    rest = sorted((i for i in range(len(counts)) if i != pivot),
                  key=counts.__getitem__)

    def emit(rows):
        ordered = list(rows)
        ordered[pivot] = subtract(loads,(rows[j] for j in rest))
        if all(x>=0 for row in ordered for x in row):
            out.add(tuple(ordered))

    base = [prefix(v) for v in counts]
    emit(base)
    if len(rest) == 2:
        j, i = rest
        combined = counts[i] + counts[j]
        x = list(base)
        x[i] = difference(prefix(combined), x[j])
        emit(x)
        q, a = divmod(combined, k)
        c = counts[j] % k
        total = tuple(q + ((label - c) % k < a) for label in range(k))
        x[i] = difference(total, x[j])
        emit(x)
    if not out:
        raise ArithmeticError("no feasible allocation")
    return tuple(sorted(out))


def checks():
    from random import Random
    rng = Random(231021)
    from fractions import Fraction as Q

    tests = 0
    maxseen = 0
    for bits in (3, 8, 32, 100, 1200):
        for k in range(2,42):
            for sites in (1,2,3):
                for b0 in (1,4):
                    q = rng.getrandbits(bits)+1
                    rem = rng.randrange(k)
                    n=k*q+rem
                    if n<sites:
                        continue
                    marks={0,n}
                    while len(marks)<sites+1:
                        marks.add(rng.randrange(1,n))
                    marks=sorted(marks)
                    counts=tuple(v-u for u,v in zip(marks,marks[1:]))
                    loads = [q+(j<rem) for j in range(k)]
                    if b0>1 and q>4:
                        loads[0]-=3
                        loads[-1]+=3
                    ans=candidates(counts,loads,b0)
                    tests+=1
                    maxseen=max(maxseen,len(ans))
                    if not 1<=len(ans)<=3:
                        raise ArithmeticError("list length")
                    for z in ans:
                        if tuple(map(sum,z))!=counts or list(map(sum,zip(*z)))!=loads:
                            raise ArithmeticError("margins")
                        if min(min(row) for row in z)<0:
                            raise ArithmeticError("negative count")
                        if n>3*k*(b0+4):
                            if any(abs(k*v-x)>k*(b0+4)
                                   for row,x in zip(z,counts) for v in row):
                                raise ArithmeticError("count bound")
    print("validated allocation lists",tests,"largest deduplicated list",maxseen)
    for q, m, u in ((10**4,300,100),(10**8,30000,9999)):
        ans=candidates((m,1,3*q-1-m),(q,q,q))
        # Use the continuous-norm certificate for the optimal marker count.
        ok = False
        for z in ans:
            j = z[1].index(1)
            pair = [x for i,x in enumerate(z[0]) if i!=j]
            if z[0][j]==u and abs(pair[0]-pair[1])<=1:
                ok = True
        if not ok:
            raise ArithmeticError("certificate split absent")
        print("optimal split present at q",q,"marker-column count",u)


    # All linear log moduli in this fixture are convex on [-1,1].
    # Their squared endpoint ratios are (7/6)^weights[i].
    sites = ((1,Q(144,13)), (1,Q(24)), (-1,Q(5184,1105)))
    multiplicities = (13,10,9)
    weights = (-2,-1,4)
    for (x, h), w in zip(sites,weights):
        ratio = (h+(1-x)**2)/(h+(1+x)**2)
        if h <= 4 or ratio != Q(7,6)**w:
            raise ArithmeticError("endpoint convexity or squared ratio")

    def power(u):
        return sum(w*x for w,x in zip(weights,u))

    exact = (4,8,4)
    if sum(exact) != 16 or any(a < 0 or a > b for a,b in zip(exact,multiplicities)):
        raise ArithmeticError("inadmissible exact split")
    if power(multiplicities) != 0 or power(exact) != 0:
        raise ArithmeticError("product and exact split endpoint balance")
    choices = candidates(multiplicities,(16,16))
    charges = sorted(abs(power(tuple(row[0] for row in c))) for c in choices)
    if charges != [2,3]:
        raise ArithmeticError("contrast example")
    print("clearance-one example: endpoint powers", charges,
          "best listed cost", Q(7,6)**(min(charges)//2), "optimum", 1)


if __name__ == "__main__":
    checks()
