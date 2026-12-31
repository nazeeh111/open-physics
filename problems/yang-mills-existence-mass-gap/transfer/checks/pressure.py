"""Exact finite tests and an optional source audit for investigations/pressure.md.

Run python3 -IB checks/pressure.py for the tests, or append --sources tmp to
include the two unpacked original submissions. The script only reads files.
No imported or downloaded source is executed.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import re


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def subsets(items):
    values = tuple(items)
    for n in range(len(values) + 1):
        yield from combinations(values, n)


def markup_geometry():
    # Touching closed boxes, with larger boxes swallowing previously separate cells.
    # Coordinates are in cell units. No winding is permitted in a lifted chart.
    def box(sites):
        return tuple((min(column), max(column) + 1) for column in zip(*sites))

    def intersect(left, right):
        return all(b >= c and d >= a for (a, b), (c, d) in zip(left, right))

    def merge(points, reverse):
        active = [(p,) for p in points]
        if reverse:
            active.reverse()
        while True:
            for i, j in combinations(range(len(active)), 2):
                if intersect(box(active[i]), box(active[j])):
                    active[i] += active.pop(j)
                    check(all(b - a <= len(active[i]) for a, b in box(active[i])), "size")
                    break
            else:
                break
        check(all(not intersect(box(i), box(j)) for i, j in combinations(active, 2)), "touch")
        check(sorted(sum(active, ())) == sorted(points), "assignment")
        return sorted(box(v) for v in active)

    grid = [(i,j,(i+j) % 2,(i*j) % 2) for i in range(3) for j in range(3)]
    for points in subsets(grid):
        check(merge(points, False) == merge(points, True), "order on finite family")
    # The inequality actually used does not need uniqueness between merge orders.
    print("Closed rectangular enclosures: 512 subsets, two merge orders")


def boundary_cohomology():
    # Cellular chains over F2 of the boundaries of a cube and a 4-cube.
    # -1 means an interval, and a 0 or 1 means a fixed endpoint.
    def betti(d):
        faces = [[v for v in product((-1,0,1), repeat=d) if v.count(-1)==k]
                 for k in range(d)]
        ranks = [0]
        for k in range(1,d):
            idx = {v:i for i,v in enumerate(faces[k-1])}
            pivots = {}
            for v in faces[k]:
                column = 0
                for j,t in enumerate(v):
                    if t == -1:
                        for x in (0,1):
                            column ^= 1 << idx[v[:j]+(x,)+v[j+1:]]
                while column:
                    lead = column.bit_length()-1
                    if lead not in pivots:
                        pivots[lead] = column
                        break
                    column ^= pivots[lead]
            ranks.append(len(pivots))
        ranks.append(0)
        return [len(faces[k])-ranks[k]-ranks[k+1] for k in range(d)]
    check(betti(4)==[1,0,0,1], "4-cell boundary")
    check(betti(3)==[1,0,1], "3-cell boundary obstruction")
    print("Cubical boundary cohomology over F2: 3-cell and 4-cell distinguished")


def signed_factors():
    # Three separated groups of two flags. Short terms have severe cancellation.
    # One extra non-flag site at each group can be read by another term.
    clusters = tuple((3*i, 3*i+1) for i in range(3))
    flags = frozenset(sum(clusters, ()))
    neighborhoods = [frozenset((a,b,b+1)) for a,b in clusters]
    short = []
    for i,(a,b) in enumerate(clusters):
        short.extend([(frozenset([a]), Q(1,4)),
                      (frozenset([b]), Q(1,4)),
                      (frozenset([a,b,b+1]), -Q(1,16)+Q(1,2**(8+i)))])
    # Pairs in distinct groups, overlaps not taking a flag, and long supports
    # touching the same cluster but with disjoint inventories.
    long_supports = ((0,3), (1,4), (2,6), (5,7), (0,7), (3,8), (2,4,8), (0,6,9), (1,7,9))
    long = [(frozenset(s), (-1)**j * Q(1, 2**(40+j))) for j,s in enumerate(long_supports)]
    all_long = tuple(range(len(long)))

    @lru_cache(None)
    def solve(remaining, forbidden, allow_long):
        if not remaining:
            return Q(1)
        x = min(remaining)
        result = Q(0)
        for sites, weight in short + (long if allow_long else []):
            if x in sites and sites.isdisjoint(forbidden) and (sites & flags) <= remaining:
                result += weight * solve(remaining-sites, forbidden | sites, allow_long)
        return result

    one = frozenset()
    base = [solve(frozenset(pair), one, False) for pair in clusters]
    check(base == [Q(1,2**j) for j in range(8,11)], "cancellation")
    target = solve(flags, one, True) / prod(base)
    check(target != 1 and abs(target - 1) < Q(1,100000), "relative correction")

    def union(parts):
        return frozenset().union(*parts)

    affected = [frozenset(j for j,n in enumerate(neighborhoods) if n & a) for a,_ in long]
    extended = [a | union(neighborhoods[j] for j in affected[i]) for i,(a,_) in enumerate(long)]

    def connected(indices):
        reached = {indices[0]}
        while True:
            more = {i for i in indices if i not in reached and any(extended[i] & extended[j] for j in reached)}
            if not more:
                return len(reached) == len(indices)
            reached |= more

    polymers = []
    for indices in subsets(all_long):
        if not indices or not connected(indices):
            continue
        if any(long[i][0] & long[j][0] for i,j in combinations(indices,2)):
            continue
        occupied = union(long[i][0] for i in indices)
        z = prod(long[i][1] for i in indices)
        for c in union(affected[i] for i in indices):
            z *= solve(frozenset(clusters[c])-occupied, occupied, False) / base[c]
        polymers.append((union(extended[i] for i in indices), z))

    @lru_cache(None)
    def xi(sites):
        if not sites:
            return Q(1)
        x = min(sites)
        return xi(sites-{x}) + sum(z*xi(sites-support) for support,z in polymers
                                   if x in support and support <= sites)

    vertices = frozenset(range(10))
    check(xi(vertices) == target, "factorization against direct sum")
    epsilon = Q(1,100000)
    for x in vertices:
        check(sum(abs(z) * (1-epsilon)**(1-len(s)) for s,z in polymers if x in s) < epsilon,
              "deletion budget")
    ratios = 0
    for s in map(frozenset, subsets(vertices)):
        for x in s:
            check(abs(xi(s) / xi(s-{x}) - 1) <= epsilon, "deletion estimate")
            ratios += 1
    # Negative control. Treating groups as independent ignores the relative
    # amplification by a short partition factor close to zero.
    check(abs(target-1) > sum(abs(z) for _,z in long), "absolute versus relative")
    print(f"Signed covers: {len(polymers)} connected families, {ratios} deletion ratios")


def diagonal():
    # Probability Haar on three points. Densities below are taken w.r.t. that
    # measure. Test all crossed inequalities against a product with weak couplings.
    alphabet = (-1,0,1)
    def root_bounds(x,m):
        if m==1:
            return x,x
        scale = 10**20
        lo,hi = 0, scale*(1+int(x))
        while hi-lo>1:
            mid = (lo+hi)//2
            if x.denominator * mid**m <= x.numerator * scale**m:
                lo = mid
            else:
                hi = mid
        return Q(lo,scale),Q(hi,scale)

    for m in (1,2,3,4,5):
        def original(word):
            return prod((3+x for x in word), start=Q(1)) * prod(
                (1+Q(x*y,40) for x,y in zip(word,word[1:])), start=Q(1))

        q = {word:original(word) for word in product(alphabet, repeat=m)}
        bounds = [root_bounds(q[(i,)*m],m) for i in alphabet]
        lo,hi = (sum(col)/3 for col in zip(*bounds))
        cost = Q(1)
        for j in range(m):
            args = tuple(product(alphabet, repeat=m-j-1))
            grouped = {u:sum(q[(a,)+u] for a in alphabet)/3 for u in args}
            for a,b in product(alphabet, repeat=2):
                ratios = [q[(a,)+u] / q[(b,)+u] for u in args]
                # The maximum of r(u)/r(v) over independent u,v is max r/min r.
                cost = max(cost, max(ratios)/min(ratios))
            q = grouped
        check(hi**(2*m) <= cost**m * q[()]**2, "diagonal bound")
        if m == 2:
            check(lo**m > q[()], "need crossed control")
    print("Diagonal inequality: five sizes, maximum crossed ratios, rational root enclosures")

    # One more application with interacting hidden coordinates. Each of
    # three distant windows carries an exposed symbol and a hidden bit.
    # Relax its mark count when the exposed symbol is exchanged.
    m = 3
    letters = (0,1,2)
    marks = (0,1,4)
    hidden = list(product((0,1), repeat=m))
    weight = {b:3**sum(b[i]*b[i-1] for i in range(m)) for b in hidden}

    def integrate(j, relax):
        # Densities w.r.t. the uniform measures. Sum hidden bits and the
        # first j exposed symbols with the first relax windows relaxed.
        out = {u:Q(0) for u in product(letters, repeat=m-j)}
        for a in product(letters, repeat=m):
            for b in hidden:
                if all(marks[a[i]] + b[i] < (4 if i < relax else 2) for i in range(m)):
                    out[a[j:]] += Q(weight[b], 2**m * 3**j)
        return out

    q = integrate(0,0)
    upper = sum(root_bounds(q[(a,)*m],m)[1] for a in letters)/3
    failures, empty, count = 0,0,0
    for j in range(1,m+1):
        expanded = integrate(j-1,j)
        marginal = integrate(j,j)
        for u in marginal:
            check(sum(expanded[(a,)+u] for a in letters)/3 == marginal[u], "marginal")
            if not marginal[u]:
                empty += 1
                check(all(expanded[(a,)+u] == 0 for a in letters), "empty fiber")
        for a,b in product(letters, repeat=2):
            for u,v in product(marginal, repeat=2):
                left = q[(a,)+u] * q[(b,)+v]
                check(left <= expanded[(b,)+u] * expanded[(a,)+v], "relaxed exchange")
                count += 1
                if left > q[(b,)+u] * q[(a,)+v]:
                    failures += 1
        q = marginal
    check(empty > 0 and failures > 0, "empty and failed strict comparisons exercised")
    check(upper**m <= q[()], "relaxed diagonal")
    print(f"Restricted diagonal: {count} exchanges, {empty} empty fibers, {failures} losses without relaxation")


def physical_trace():
    # A one-site spatial torus with three loops. G=S3 in its faithful
    # permutation representation. Coupling 6 log 2 gives integer weights
    # after a fixed common per-step rescaling. Gauge invariants are functions
    # of simultaneous conjugacy orbits. Exact positive noncommuting input.
    group = tuple(permutations(range(3)))
    mul = {(g,h):tuple(g[h[i]] for i in range(3)) for g,h in product(group, repeat=2)}
    inv = {g:tuple(g.index(i) for i in range(3)) for g in group}
    conj = {(g,h):mul[mul[g,h],inv[g]] for g,h in product(group, repeat=2)}
    fixed = {g:sum(g[i] == i for i in range(3)) for g in group}

    def orbit(x):
        return sorted({tuple(conj[h,g] for g in x) for h in group})

    reps = sorted({orbit(x)[0] for x in product(group, repeat=3)})
    sizes = [len(orbit(x)) for x in reps]
    check(sum(sizes) == 216, "orbits")
    spatial = {x:2**sum(fixed[mul[conj[g,h],inv[h]]] for g,h in combinations(x,2)) for x in reps}

    def kernel(x,y):
        return spatial[x]*spatial[y]*sum(
            4**sum(fixed[mul[g,inv[conj[h,j]]]] for g,j in zip(x,y)) for h in group)

    t = [[kernel(x,y)*s for y,s in zip(reps,sizes)] for x in reps]
    n = len(reps)
    check(all(t[i][j]*sizes[i] == t[j][i]*sizes[j] for i,j in product(range(n), repeat=2)),
          "reversibility")
    def square(a):
        columns = list(zip(*a))
        return [[sum(v*w for v,w in zip(row,col)) for col in columns] for row in a]
    def trace(a):
        return sum(row[i] for i,row in enumerate(a))
    t2 = square(t)
    t4 = square(t2)
    t8 = square(t4)
    z2,z4,z8 = trace(t2),trace(t4),trace(t8)
    check(z2**2 > z4 and z4**2 > z8, "pressure monotonicity")
    check(z4**3 <= z2**2*z8, "log convexity")
    # Rigorous Perron root interval by positive test vectors.
    v = [1]*n
    for _ in range(4):
        w = [sum(x*y for x,y in zip(row,v)) for row in t]
        lower = min(Q(x,y) for x,y in zip(w,v))
        upper = max(Q(x,y) for x,y in zip(w,v))
        v = w
    check(lower <= upper and lower**6 * z2 >= z8, "normalized trace absorption")
    check(upper**2 < z2, "nontrivial trace")
    print(f"S3 Wilson transfer: {n} simultaneous orbits, strict moment comparisons at 2,4,8")


def source_audit(base):
    root = Path(__file__).resolve().parents[1]
    expected = dict(october="319ecd5274241200b27bb5b143a59133fd670ea6",
                    november="c1bb5a5566b2bad9d593980d470439f815895317")
    pins = {x[0]:x[2] for x in map(str.split, (root/'sources/PINS').read_text().splitlines())}
    check(all(pins[k] == v for k,v in expected.items()), "check archive revisions")
    cores = {"october":base/"october/submissions/openai-20261028/submission",
             "november":base/"november/lean"}
    entries = {}
    for k,path in cores.items():
        manifest = (path if k=="october" else path.parent)/"SOURCES.sha256"
        data = {p:h for h,p in (r.split(maxsplit=1) for r in manifest.read_text().splitlines() if r.strip())}
        entries[k] = data
    read = {}
    def take(k,f):
        if (k,f) not in read:
            target = cores[k]/f
            check(target.resolve().is_relative_to(cores[k].resolve()), "relative source")
            raw = target.read_bytes()
            key = ("lean/" if k=="november" else "") + f
            check(sha256(raw).hexdigest() == entries[k][key], (k,f))
            read[k,f] = raw.decode()
        return read[k,f]
    # A textual drift check, not a Lean parser or proof validator.
    def clean(s):
        s = re.sub(r"/-.*?-/", "", s, flags=re.S)
        s = re.sub(r"--.*", "", s)
        return [x.strip() for x in s.splitlines() if x.strip() and not x.startswith("#print axioms")]
    names = ["Gauge/MatrixGroup","Gauge/Lie","Gauge/Colors","Gauge/Curvature","Gauge/Casimir",
             "Lattice/Scale","Lattice/Site","Lattice/Support","Lattice/Path","Source/Construction",
             "FullVolume/Cross","Org/Input","Extra/SOURCE_HISTORIES/Issue","PCalc/Band","Shoot/Race",
             "RG/Block","RG/Patch","RG/Masks","RG/Activities","RG/ActivityBounds","RG/History",
             "RG/PathActions","RG/Push","OPE/Therm/Request","Independent/ConstructionRun",
             "R2I/Campaign/Accepted","Wilson/Law"]
    for name in names:
        f = "YM/"+name+".lean"
        check(clean(take("october",f))==clean(take("november",f)), "source drift at "+name)
    declarations = {
        "YM/FullVolume/Cross":("structure Run (G : Gauge)", "makes :", "def family"),
        "YM/Shoot/Race":("def Recipe.make", "⟨a,T⟩"),
        "YM/Source/Construction":("wilson : C.path.Selected",),
        "YM/R2I/Campaign/Accepted":("supportExponent=100", "stoves : OPE.Therm.Poetry", "paid : Funded"),
        "YM/RG/History":("structure Selected", "A.Transfer N p m", "def Running", "def forcedAllowance",
          "columns_ge : 1 ≤ columns","deep : Tendsto S.J atTop atTop", "logCost m",
          "Real.log (1 + p.paths + p.width⁻¹ + p.columns + p.clip.relaxation + p.supportExponent)",
          "Real.log (S.schedule.block m).val"),
        "YM/Lattice/Scale":("def side (m p : ℕ) : Side := (S.period p) * S.denominator m",
          "theorem side_four (m p) : 4 ∣ (S.side m p).val",
          "def a (m : ℕ) : ℝ := ((S.denominator m).val : ℝ)⁻¹"),
        "YM/RG/Activities":("structure ForcedFamily", "UsesFinal", "def gasOccurrence"),
        "YM/OPE/Therm/Request":("structure Offstage", "structure Poetry"),
    }
    def contains(k, files):
        for stem,tokens in files.items():
            code = take(k,stem+".lean")
            for t in tokens:
                check(t in code, (stem,t))
    for k in expected:
        contains(k, declarations)
    contains("october", {
        "WilsonBridge":("beta := C.beta","period := C.S.period"),
        "YM/Nonperturbative/Continuum":("let R := fundedRun", "constructionRun hG hb).choose_spec"),
        "YM/Nonperturbative/Headlines":("Independent.fundedRun",),
        "Construction":("Nonperturbative.existence",),
    })
    contains("november", {
        "Comparators/Existence/Solution":("YM.Independent.fundedRun", "constructionRun nativeSimple one).choose_spec"),
        "Comparators/Matching/Solution":("WilsonProof.publishedRun",),
        "YangMills/WilsonProof/PublishedLattice":("WilsonGraphPaperPublication.issued",),
        "YM/Integration/WilsonGraphPaperCorrelations":("PreElectedPublication.publication",),
        "YangMills/WilsonProof/NativeSupport/ContinuumConstruction/PreElectedPublication":("family := YangMills.wilsonFamily E.paths.family",),
        "YM/SignedWilsonExpansion/Public/World":("receipts : PaidP",),
        "YM/SignedWilsonExpansion/Public/Elected":("original_selected","chargedPenalty","support_exponent_original"),
        "YM/SignedWilsonExpansion/Warehouse/Election":("lemma way : R2IGoals.Broad",),
        "YangMills/PerturbativeMatching/NativeLattice":("beta := C.beta",),
    })
    s = (root/"investigations/pressure.md").read_text()
    anchors = re.findall(r"/blob/([a-f0-9]{40})/(.+?\.lean)#L(\d+)(?:-L(\d+))?\)",s)
    check(len(anchors)>=20, "source anchors")
    for sha,f,start,end in anchors:
        k = next(k for k,v in expected.items() if sha==v)
        prefix = "submissions/openai-20261028/submission/" if k=="october" else "lean/"
        check(f.startswith(prefix), "submission path")
        n = len(take(k,f[len(prefix):]).splitlines())
        check(1<=int(start)<=int(end or start)<=n, (f,start,end,n))
    print(f"Source audit: {len(read)} manifest checks, {len(names)} paired files, {len(anchors)} line ranges")


def earlier_articles(base):
    article_digests = {
        "periodic-pressure": "94c905fa2bc0fd0f3b6cccc080b5a95d201a693eccef85c96c647fa8095d513c",
        "posterior-information": "2e35c2b25c44dfb0f360a056cb0e9d6e5a4f4377c55a20ce50370bb8be9e3385",
        "conditional-locality": "1d35da6d7dec878c5eaca3dbd78752d5fdf6f3a57188c7ff107030fda94c7507",
    }
    for name,digest in article_digests.items():
        p = base/(name+".tex")
        check(p.resolve().is_relative_to(base.resolve()), "relative article")
        check(sha256(p.read_bytes()).hexdigest() == digest, "source drift at "+name)
    print("Earlier article hashes: 3")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path)
    parser.add_argument("--prior", type=Path, help="Directory with earlier TeX sources")
    args = parser.parse_args()
    markup_geometry()
    boundary_cohomology()
    signed_factors()
    diagonal()
    physical_trace()
    if args.sources:
        source_audit(args.sources)
    if args.prior:
        earlier_articles(args.prior)
