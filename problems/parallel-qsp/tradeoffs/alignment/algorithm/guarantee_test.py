"""Exact finite controls for guarantee.py. Run with python3 -BSO guarantee_test.py."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
from random import Random

from guarantee import _enough, _lower_deficit, allocate
from packet_io import problem, require


def check_layout(data):
    k, n, sites = problem(data)
    rows, meta = allocate(data)
    require(allocate(data) == (rows, meta), "changed on repeat")
    require(len(rows) == k and all(len(row) == len(sites) for row in rows), "dimensions")
    require(all(type(x) is int and x >= 0 for row in rows for x in row), "bad count")
    require([sum(row) for row in rows] == [n//k + (i < n % k) for i in range(k)],
            "incorrect balanced sizes")
    require(list(map(sum, zip(*rows))) == [m for _, _, m in sites], "lost roots")
    return rows, meta


def rational_tests():
    # Exercise exact grid points, immediately adjacent rationals and both ends.
    tiny = Q(1, 2**500)
    count = 0
    for j in (0, 1, 2, 63, 511, 1024, 2048, 4001, 4095, 4096):
        for dy in (-tiny, Q(0), tiny):
            R = Q(j*j, 4096**2)+dy
            if not 0 <= R <= 1:
                continue
            low = _lower_deficit(R)
            high = low*Q(4097, 4096)
            require(0 <= low <= 1 and (1-low)**2 >= R, "not an underestimate")
            require(high >= 1 or (1-high)**2 <= R, "relative error exceeded")
            count += 1
        threshold = Q(5, 6)*(1-Q(j, 4096))
        R = Q(j*j, 4096**2)
        for dy in (-tiny, Q(0), tiny):
            require(_enough(threshold+dy, R) == (dy >= 0), "threshold tie")
    require(_enough(Q(10), Q(0)), "negative left side before squaring")
    print("Deficit grid and adjacent rationals", count, "threshold comparisons", 31)


def expanded(data):
    # Literal oracle for small inputs only. Do not use on compressed stress cases.
    k, n, sites = problem(data)
    ids = [i for i, (_, _, c) in enumerate(sites) for _ in range(c)]
    ends, ratios, low = [], [], []
    for a, h, _ in sites:
        left, right = (1+a)**2+h, (1-a)**2+h
        ends.append((left > right)-(left < right))
        v = min(left, right)/max(left, right)
        ratios.append(v)
        l, r = -1, 4096
        while r-l > 1:
            m = (r+l)//2
            if m*m >= 4096**2*v:
                r = m
            else:
                l = m
        low.append((1-v)/(1+Q(r, 4096)))
    pop = Counter(ends[i] for i in ids)
    positive = None
    anchor = None
    if n == k or not pop[-1] or not pop[1]:
        packets = [ids[j::k] for j in range(k)]
        path = "singletons" if k == n else "common"
    else:
        pivot = min(ids, key=ratios.__getitem__)
        path = "short"
        if n >= 2*k:
            positive = -1
            if k == 2 and not pop[0] and n % 2:
                positive = 1 if pop[1] % 2 == 0 else -1
            elif k >= 3:
                positive = max((-1, 1), key=pop.__getitem__)
            masses = {e: sum(low[i] for i in ids if ends[i] == e) for e in (-1, 1)}
            common = min(masses.values())
            weights = [low[i]*common/masses[e] * (1 if e == positive else -1)
                       if e else Q(0) for i, e in enumerate(ends)]
            order = sorted(ids, key=lambda i: -weights[i])
            packets = [[] for _ in range(k)]
            for start in range(0, n, k):
                batch = order[start:start+k]
                batch.extend([None]*(k-len(batch)))
                batch.sort(key=lambda i: -weights[i] if i is not None else 0)
                labels = sorted(range(k), key=lambda j: sum(weights[i] for i in packets[j]))
                for j, i in zip(labels, batch, strict=True):
                    if i is not None:
                        packets[j].append(i)
            packets.sort(key=len, reverse=True)
            # Sum both signs independently instead of using the zero-sum identity.
            S = sum(min(sum(abs(weights[i]) for i in packet if ends[i] == side)
                        for side in (-1, 1)) for packet in packets)
            path = "signed" if max(0, 5-6*S)**2 <= 25*ratios[pivot] else "large"
        if path != "signed":
            anchor = pivot
            ids.remove(pivot)
            chosen = sorted(range(n-1), key=lambda j: ratios[ids[j]]
                            if ends[ids[j]] == -ends[pivot] else 1)[:(n-1)//k]
            extra = set(chosen)
            rest = [i for j, i in enumerate(ids) if j not in extra]
            packets = [[pivot]+[ids[j] for j in chosen]]+[rest[j::k-1] for j in range(k-1)]
    rows = [[p.count(i) for i in range(len(sites))] for p in packets]
    return rows, {"path": path, "anchor": anchor, "positive_end": positive}


def allocation_tests():
    cases = [
        {"k": 2, "roots": [[-1, 0], [1, 0]]},
        {"k": 2, "sites": [[0, 4], [1, 1]]},
        {"k": 3, "sites": [[-1, 2], [1, 2]]},
        {"k": 4, "sites": [[-1, 1], [1, 2], [0, 7]]},
        {"k": 3, "sites": [[-1, 10], [1, 9]]},
        {"k": 2, "sites": [[-1, 3], [1, 3]]},
        {"k": 2, "sites": [[-1, 3], [1, 4]]},
        {"k": 2, "sites": [[-1, 4], [1, 3]]},
        {"k": 2, "sites": [[-1, 3], [0, 1], [1, 3]]},
        {"k": 5, "sites": [[-1, 1], [1, 1], ["1/10000", 12]]},
    ]
    rng = Random(242)
    for _ in range(225):
        k = rng.randrange(2, 10)
        entries = []
        for _ in range(rng.randrange(2, 10)):
            a = rng.choice([-1, 0, 1, Q(rng.randint(-35, 35), 23)])
            h = rng.choice([0, 0, Q(1, 31), Q(rng.randint(0, 6), 17)])
            entries.append([str(a), str(h), rng.randrange(1, k+5)])
        if sum(c for _, _, c in entries) >= k:
            cases.append({"k": k, "quadratics": entries})
    paths = Counter()
    for data in cases:
        rows, meta = check_layout(data)
        require((rows, meta) == expanded(data), "literal allocation disagrees")
        paths[meta["path"]] += 1
    require(set(paths) == {"singletons","common","short","large","signed"}, "branch coverage")
    print("Expanded comparisons", sum(paths.values()), *sorted(paths.items()))


def compressed_tests():
    n = 2**4096+117
    tiny = "1/"+str(2**255)
    for k in (2, 3, 11, 30):
        cases = [
            [[1, n]],
            [[-1, 1], [1, n]],
            [[-1, n], [1, n+1]],
            [[0, n], [-1, n+5], [1, 2*n+7]],
            [[tiny, "-3/5", 3*n], ["-"+tiny, "3/5", 3*n+1], [1, k+1]],
        ]
        for sites in cases:
            check_layout({"k": k, "sites": sites})
    print("Compressed inventories", 20, "largest count bits", (3*n+1).bit_length())


# A sufficient rational upper bound on exp(7/10), using the Taylor
# expansion through degree 20 and twice the first omitted term.
def saving(full2, packets2, k, n):
    # The arguments are exp(2L) and exp(2 sum L_i), both exact rationals.
    if packets2**(n-1) >= full2**((n-1)//k):
        return
    x = term = Q(1)
    for j in range(1, 21):
        term *= Q(7, 10*j)
        x += term
    require(packets2 >= x+2*term*Q(7, 210), "constant saving failed")


def zeros():
    # The peak of s^a (1-s)^b on [0,1] is explicit, including a=0 or b=0.
    def loss2(a, b):
        return Q((a+b)**(2*(a+b)), a**(2*a)*b**(2*b))
    runs = 0
    for n in range(2, 17):
        for k in range(2, n+1):
            for a in range(1, n):
                rows, _ = check_layout({"k":k, "sites":[[-1,a],[1,n-a]]})
                saving(loss2(a,n-a), prod(loss2(i,j) for i,j in rows), k, n)
                runs += 1
    print("Exact continuous checks with endpoint zeros", runs)


def markers():
    # One root at -1/3, N at 1/(8N). All products peak at an endpoint.
    # The marked product prefers +1 since (1+2/(8N-1))**N < 2.
    # Loss L <= 2/7, so the guarantee forces an optimal largest marked packet.
    runs = 0
    for k in range(2, 23):
        for n in [*range(k, 3*k+2), 2**4096+117]:
            N = n-1
            rows, _ = check_layout({"k": k, "sites": [["-1/3", 1], [str(Q(1, 8*N)), N]]})
            found = next(b for a, b in rows if a)
            require(found == N//k, "marked packet too short")
            if n < 100:
                r = Q(8*N+1, 8*N-1)
                cost = prod(max(2**a, r**b) for a, b in rows)/2
                require(r**N < 2 and cost == r**(N-N//k), "marker cost")
            runs += 1
    print("Sharp one-marker examples", runs)


def partitions(ids, q):
    if not ids:
        yield ()
        return
    for partners in combinations(ids[1:], q-1):
        block = (ids[0],)+partners
        for rest in partitions(tuple(i for i in ids if i not in block), q):
            yield (block,)+rest


def small_benchmark():
    # Original 60 inventories from polish_tests.py. See the guide for provenance.
    rng = Random(19043)
    optimal, total, worst = Counter(), 0, Q(1)
    for j in range(60):
        k,q = ((2,4), (3,3), (4,2))[j%3]
        coords = rng.sample(range(-20,21), k*q)
        roots = [[str(Q(x,60)), str(Q(rng.randrange(8) if i%2 else 0,70)), 1]
                 for i,x in enumerate(coords)]
        data = {"k": k, "q": q, "quadratics": roots}
        rows, _ = check_layout(data)
        _, n, sites = problem(data)
        # Every subproduct peaks at an endpoint because |a| <= 1/3.
        ratios = [((1-x)**2+h)/((1+x)**2+h) for x,h,_ in sites]
        denominator = max(Q(1),prod(ratios))
        def numerator(blocks):
            return prod(max(Q(1),prod(ratios[i] for i in block)) for block in blocks)
        parts = [tuple(i for i,v in enumerate(row) if v) for row in rows]
        observed = numerator(parts)
        cap = prod(max(Q(1),v) for v in ratios)
        saving(cap/denominator,cap/observed,k,n)
        best = observed
        for blocks in partitions(tuple(range(n)),q):
            best = min(best,numerator(blocks))
            total += 1
        optimal[k] += int(observed == best)
        worst = max(worst, observed/best)
    upper = isqrt(worst.numerator*10**12//worst.denominator)
    upper += upper*upper*worst.denominator < worst.numerator*10**12
    require(total == 8400, "lost partitions")
    print("Small examples 60, partitions", total, "optima k=2,3,4", *(optimal[k] for k in (2,3,4)))
    print("Worst amplitude ratio to optimum, rounded up", f"{upper//10**6}.{upper%10**6:06d}")


def rejected():
    for item in [
        {"k":1,"sites":[[1,3]]}, {"k":3,"sites":[[1,2]]},
        {"k":2,"q":3,"sites":[[-1,2],[1,2]]}, {"k":2,"sites":[[0,False]]},
        {"k":2,"quadratics":[[1,-1,3]]}, {"k":2,"roots":[[1.25,0],[0,0]]},
    ]:
        try:
            allocate(item)
        except ValueError:
            continue
        raise ArithmeticError("invalid input accepted")
    print("Rejected malformed inventories", 6)


if __name__ == "__main__":
    rational_tests()
    allocation_tests()
    compressed_tests()
    zeros()
    markers()
    small_benchmark()
    rejected()
