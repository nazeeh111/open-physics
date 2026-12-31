"""Small exact checks for investigations/crossover.md, no third-party imports.

Run python3 -IB checks/crossover.py from the research directory.
Optional --prior PATH checks the cited earlier article files by Git object ID.
The finite calculations are not a proof of the asymptotic or continuum estimates.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path


def require(test, what):
    if not test:
        raise AssertionError(what)


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x,y in zip(row, col)) for col in cols] for row in a]


def power(a, n):
    out = [[int(i == j) for j in range(len(a))] for i in range(len(a))]
    while n:
        if n & 1:
            out = multiply(out, a)
        n //= 2
        if n:
            a = multiply(a, a)
    return out


def trace(a):
    return sum(row[j] for j,row in enumerate(a))


def sandwich_trace(a, b, c, d):
    x, y = multiply(a, b), multiply(c, d)
    return sum(x[i][j]*y[j][i] for i in range(len(x)) for j in range(len(x)))


def determinant(a):
    # Fraction-free Gaussian elimination, including checks of exact division.
    a = [row[:] for row in a]
    sign = prev = 1
    for i in range(len(a)-1):
        if not a[i][i]:
            k = next((j for j in range(i+1, len(a)) if a[j][i]), None)
            if k is None:
                return 0
            a[i],a[k] = a[k],a[i]
            sign = -sign
        piv = a[i][i]
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                term = piv*a[j][k]-a[j][i]*a[i][k]
                q, r = divmod(term, prev)
                require(r == 0, "nonintegral division")
                a[j][k] = q
        prev = piv
    return sign*a[-1][-1]


def cylinder_precision(shape, u, sign, beta_s, hold_root=True):
    # One Lie algebra coordinate. On a disconnected O(2) group a reflection
    # holonomy acts by sign -1. The same block tests a rotated SO(3) color.
    vertices = list(product(*(range(n) for n in shape)))
    root = vertices[0]
    def step(x,j):
        return x[:j]+(x[j]+1,)+x[j+1:]
    edges = [(x,j) for x in vertices for j in range(3) if x[j]+1 < shape[j]]
    tree = set()
    for x in vertices[1:]:
        j = max(i for i in range(3) if x[i])
        tree.add((x[:j]+(x[j]-1,)+x[j+1:], j))
    basis = [(t,e) for t in range(u) for e in edges if t or e not in tree]
    basis += [('b',x) for x in vertices if not hold_root or x != root]
    index = {item:i for i,item in enumerate(basis)}
    matrix = [[0]*len(index) for _ in index]

    def add(weight, terms):
        for j,v in terms:
            if j in index:
                for k,w in terms:
                    if k in index:
                        matrix[index[j]][index[k]] += weight*v*w
    for t in range(u):
        for x in vertices:
            for j,k in combinations(range(3),2):
                if x[j]+1 < shape[j] and x[k]+1 < shape[k]:
                    add(beta_s,[((t,(x,j)),1), ((t,(step(x,j),k)),1),
                                ((t,(step(x,k),j)),-1), ((t,(x,k)),-1)])
        for e in edges:
            if t+1 < u:
                add(1,[((t,e),1),((t+1,e),-1)])
            else:
                x,j = e
                add(1,[((t,e),1),((0,e),-sign),
                       (('b',step(x,j)),1),(('b',x),-1)])
    return matrix


def cylinder_formula(shape, u, sign, beta_s):
    # Path Laplacians for two and three vertices have integral eigenvalues.
    spectrum = {2:(0,2), 3:(0,1,3)}
    result = 1
    for k in product(*(spectrum[n] for n in shape)):
        multiplicity = max(0, sum(bool(x) for x in k)-1)
        z = 2+beta_s*sum(k)
        # Twice the hyperbolic cosine of u times the dispersion.
        older,newer = 2,z
        for _ in range(1,u):
            older,newer = newer, z*newer-older
        result *= (newer-2*sign)**multiplicity
    return result


def determinant_check():
    count = 0
    for shape,u,beta_s in [((2,2,2),2,1),((2,2,2),3,3),((2,2,2),5,2),
                            ((2,2,3),2,2),((2,2,3),3,1)]:
        results = []
        for sign in (1,-1):
            matrix = cylinder_precision(shape,u,sign,beta_s)
            det = determinant(matrix)
            require(det > 0 and det == cylinder_formula(shape,u,sign,beta_s),
                    (shape,u,sign,beta_s))
            count += 1
            results.append(det)
        require(results[1] > results[0], "loss from nontrivial twist")
    singular = cylinder_precision((2,2,2),2,1,1,hold_root=False)
    require(determinant(singular) == 0, "unremoved temporal zero mode")
    print(f"Open Wilson cylinders — {count} exact twisted determinants and one zero-mode control")


def nonabelian_score():
    # All 3 spatial loops at one vertex, every spatial commutator retained.
    # S3 with normalized permutation trace, beta=6 log 2. The constant one-step
    # factors, including Haar denominators, cancel in the comparison.
    group = list(permutations(range(3)))
    mul = {(g,h):tuple(g[h[i]] for i in range(3)) for g,h in product(group,repeat=2)}
    inv = {g:tuple(g.index(i) for i in range(3)) for g in group}
    conj = {(g,h):mul[mul[g,h],inv[g]] for g,h in product(group,repeat=2)}
    fix = {g:sum(g[i]==i for i in range(3)) for g in group}

    def representative(links):
        return min(tuple(conj[h,x] for x in links) for h in group)

    sizes = Counter(representative(x) for x in product(group,repeat=3))
    reps = sorted(sizes)
    d = len(reps)
    require(d == 49 and sum(sizes.values()) == 216, "orbit decomposition")
    magnetic = [sum(fix[mul[conj[x,y],inv[y]]] for x,y in combinations(r,2)) for r in reps]
    def entry(i,j):
        x,y = reps[i],reps[j]
        middle = sum(4**sum(fix[mul[a,inv[conj[z,b]]]] for a,b in zip(x,y)) for z in group)
        return sizes[y]*(2**(magnetic[i]+magnetic[j]))*middle
    t = [[entry(i,j) for j in range(d)] for i in range(d)]

    def adj(a):
        out = [[0]*d for _ in range(d)]
        for i,j in product(range(d),repeat=2):
            out[i][j],rem = divmod(a[j][i]*sizes[reps[j]],sizes[reps[i]])
            require(not rem,"adjoint integral")
        return out

    require(adj(t)==t, "gauge weight symmetry")
    # One two-step interval with three asymmetric outcomes and ignored events.
    weights = (Q(1,23), Q(3,29), Q(2,9))
    def outcome(i,j):
        a,b = magnetic[i],magnetic[j]
        return 0 if a==9 and b==9 else 1 if a==9 and b<9 else 2 if a<b else -1

    t2,t4,t7,t10,t16 = [power(t,j) for j in (2,4,7,10,16)]
    # Opposite gaps P/2 - w = 6 with P=16, w=2.
    t6 = multiply(t2,t4)
    raw = trace(t16)
    score, maximum = 0, 0
    for k,w in enumerate(weights):
        ins = [[t[i][j] if outcome(i,j)==k else 0 for j in range(d)] for i in range(d)]
        kernel = multiply(ins,t)
        rev = adj(kernel)
        direct = sandwich_trace(kernel,t2,rev,t10)
        opposite = sandwich_trace(kernel,t6,rev,t6)
        score += Q(direct,raw)/w
        maximum = max(maximum, Q(opposite,raw)/w**2)
    # h=2, q=2. Residual Perron factor in (35) is lambda^2.
    v = [sum(row) for row in t7]
    tv = [sum(x*y for x,y in zip(row,v)) for row in t]
    lower = min(Q(y,x) for x,y in zip(v,tv))
    rhs2 = Q((trace(t2)*trace(t4))**2,raw)*lower**4*maximum
    require(0 < score**2 <= rhs2, "rare-match inequality")
    require(any(m < 9 for m in magnetic), "spatial action is nonconstant")
    print("Rare agreement — exact S3 transfer, 49 orbits, three designated outcomes, Perron lower bound")


def reflection_checks():
    # Reflection through a vertex plane. The single event need not be even.
    slab = [[4,2,1],[2,5,2],[1,2,3]]
    require(determinant(slab)>0 and 4*5>4,"positive matrix")
    event = [[4,1,0],[0,1,1],[1,0,2]]
    flip = [list(row) for row in zip(*event)]
    count, asym, wrong = 0, 0, 0
    for p,D in [(34,4),(48,6),(60,4),(96,10)]:
        k = power(slab, D//2-1)
        cell = multiply(multiply(k,event),slab)
        cell = multiply(cell,k)
        mirror = multiply(multiply(k,slab),flip)
        mirror = multiply(mirror,k)
        z = trace(power(slab,p))
        one = Q(trace(multiply(cell,power(slab,p-D))),z)
        n = p//(2*D)
        vals = {}
        for j in range(n+1):
            for i,(a,b) in enumerate(((cell,mirror),(mirror,cell))):
                prob = Q(trace(multiply(power(multiply(a,b),j),power(slab,p-2*j*D))),z)
                vals[i,j] = prob
                require(prob >= one**(2*j), "reflection lower")
                count += 1
            asym += int(vals[0,j] != vals[1,j])
        for j in range(1,n):
            for i in (0,1):
                wrong += int(vals[i,j]**2 > vals[1-i,j-1]*vals[1-i,j+1])
                require(vals[i,j]**2 <= vals[i,j-1]*vals[i,j+1], "fixed starting orientation")
    require(asym > 0 and wrong > 0,"orientation dependence")
    print(f"Reflection — {count} repetitions, {asym} unequal orientation pairs, {wrong} failed toggled comparisons")


def reconnect(s,p):
    # Return whole segments with their row, column, and length.
    require(p >= 4*s, "period ratio")
    taken = set()
    rows = []
    for j in range(1,s):
        i,r = divmod(j*p,s)
        if not r:
            continue
        for k in range(3):
            row = i+k-1
            require(row not in taken, "disjoint adjustment triples")
            taken.add(row)
            part = (s+r+k)//3
            rows += [(row,j-1,part),(row,j,s-part)]
    rows.extend((i,i*s//p,s) for i in range(p) if i not in taken)
    return rows


def cycle_rewiring():
    total, n_seg, singletons = 0,0,0
    for s in range(8,33):
        for p in range(4*s,5*s+1):
            pieces = reconnect(s,p)
            require(min(w for _,_,w in pieces)*4>=s, "small segment")
            nexts = []
            for axis,num,size in ((0,p,s),(1,s,p)):
                groups = defaultdict(list)
                for i,record in enumerate(pieces):
                    groups[record[axis]].append(i)
                require(len(groups)==num and min(groups)==0 and max(groups)==num-1, "cycle counts")
                require(all(sum(pieces[i][2] for i in group)==size for group in groups.values()),
                        "length totals")
                nexts.append({key:val for group in groups.values()
                              for key,val in zip(group,group[1:]+group[:1])})
            perm = {nexts[0][k]:nexts[1][k] for k in nexts[0]}
            f,g = {},{}
            for start in perm:
                if start in f:
                    continue
                cyc = [start]
                while perm[cyc[-1]] != start:
                    cyc.append(perm[cyc[-1]])
                for j,x in enumerate(cyc):
                    f[x] = cyc[-j]
                    g[x] = cyc[(1-j)%len(cyc)]
            require(all(f[f[x]]==g[g[x]]==x and g[f[x]]==perm[x] for x in perm),
                    "two involutions")
            singletons += int(any((i*p)%s==1 for i in range(1,s)))
            total += 1
            n_seg += len(pieces)
    require(singletons>0,"unadjusted cuts too short")
    print(f"Temporal reconnection — {total} period pairs, {n_seg} segments, {singletons} naive one-step seams")


def prior_files(base):
    pins = {
        "mesoscopic-plaquettes": "3bdc480b1778296433ab1c74999882dc00c7f559",
        "crossing-pressure": "7d3eaa6f98fc3d4ea718e38ef88cbad7afd0cd54",
        "thermal-window": "b3164b51c833bc3fb5ce47d8540c30ccc95a55ae",
        "wilson-circles": "408cc0fdce8c092407331eb8a23124ae191d6b8c",
        "uv-windows": "4efa5e09489052dccc6dfc809a87680410f34220",
        "wilson-counts": "c7e2d059f16827684cd309c588d3f99ebf8f038b",
    }
    from hashlib import sha1
    for name, expected in pins.items():
        p = base / (name + ".tex")
        body = p.read_bytes()
        actual = sha1(b"blob " + str(len(body)).encode("ascii") + b"\0" + body).hexdigest()
        require(actual == expected, "different prior file: "+str(p))
    print("All six source files agree with the cited Git objects")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--prior",type=Path)
    args=parser.parse_args()
    determinant_check()
    nonabelian_score()
    reflection_checks()
    cycle_rewiring()
    if args.prior:
        prior_files(args.prior)
