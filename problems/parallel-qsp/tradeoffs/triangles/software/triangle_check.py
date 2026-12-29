"""Read a short certificate for polynomial roots at up to three sites.

The certificate gives the vertices of one lattice triangle. Its integer
weights and up to three neighboring tests are recovered from the input.
No search, linear optimizer or list of individual root copies is used.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor, gcd

from counts_data import cli_limits, coordinate, dump, need, read, report_text, vector
from peak import Peak

FORMAT = "count-triangle-2"
BEND = 4


def difference(a, b):
    return (a[0] - b[0], a[1] - b[1])


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def weights(points, totals, k):
    """Integer multiplicities from the inventory. Allow a zero-weight vertex."""
    a, b, c = points
    v, w = difference(b, a), difference(c, a)
    d = det(v, w)
    need(abs(d) == 1, "the triangle must have lattice area one half")
    r = difference(totals, (a[0] * k, a[1] * k))
    j = det(r, w) * d
    h = det(v, r) * d
    return k - j - h, j, h


def flips(points):
    """a,b form the diagonal and c,d the alternate diagonal."""
    for i in range(3):
        a, b, c = points[i], points[(i + 1) % 3], points[(i + 2) % 3]
        yield a, b, c, (a[0] + b[0] - c[0], a[1] + b[1] - c[1])


def add_ratio(terms, x, t):
    need(x > 0, "need a positive ratio")
    terms[x.numerator] += t
    terms[x.denominator] -= t


def equal_product(terms):
    """Test a product of integer powers for equality to one by gcd splits."""
    powers = {b: t for b, t in terms.items() if t and b > 1}
    while powers:
        a = next((v for v, t in powers.items() if t > 0), None)
        if a is None:
            return False
        for b, t in powers.items():
            if t < 0 and (g := gcd(a, b)) > 1:
                break
        else:
            return False
        i, j = powers.pop(a), powers.pop(b)
        for c, e in ((a // g, i), (b // g, j), (g, i + j)):
            if c > 1 and e:
                v = powers.get(c, 0) + e
                if v:
                    powers[c] = v
                else:
                    powers.pop(c, None)
    return True


class Problem:
    def __init__(self, data, bits):
        need(type(data) is dict and {"k", "q"} <= set(data), "need k, q and sites")
        squared = "quadratics" in data
        key = "quadratics" if squared else "sites"
        need(set(data) - {"radius"} == {"k", "q", key}, "unexpected problem keys")
        k, q = data["k"], data["q"]
        need(type(k) is type(q) is int and k >= 2 and q >= 1, "bad width or degree")
        need(type(bits) is int and 8 <= bits <= 4096, "use 8 to 4096 bits")
        raw = data[key]
        need(type(raw) is list and 1 <= len(raw) <= 3, "supply one to three sites")
        sites = []
        counts = []
        for item in raw:
            need(type(item) is list and len(item) in (2, 3), "bad site data")
            a = coordinate(item[0])
            y = coordinate(item[1]) if len(item) == 3 else Q(0)
            h = y if squared else y * y
            n = item[-1]
            need(h >= 0 and type(n) is int and n > 0, "invalid squared height or count")
            sites.append((a, h))
            counts.append(n)
        need(len(set(sites)) == len(sites), "combine coincident or conjugate sites")
        slack = k * q - sum(counts)
        need(slack >= 0, "insufficient capacity")
        need(not slack or len(counts) <= 2, "unused capacity needs a third location")
        self.s = len(sites)
        if self.s < 3:
            counts += [slack] + [0] * (2 - self.s)
        radius = coordinate(data.get("radius", q))
        need(radius >= 0, "negative radius")
        self.box = []
        for i, n in enumerate(counts):
            mean = Q(n, k)
            r = radius if i < self.s else q
            lo = max(0, ceil(mean - r))
            hi = min(q, n, floor(mean + r))
            need(lo <= mean <= hi, "no allocation satisfies the radius")
            self.box.append((lo, hi))
        self.k = k
        self.q = q
        self.m = tuple(counts)
        self.bits = bits
        self.data = data
        self.b = bits + k.bit_length() + 2 * q.bit_length() + 4
        self.peak = Peak(sites, self.b, squared=True)
        self.get = lru_cache(maxsize=None)(self._get)
        self.ends = lru_cache(maxsize=None)(self._ends)

    def counts(self, u):
        return (*u, self.q - sum(u))

    def real_row(self, u):
        return self.counts(u)[: self.s]

    def inside(self, u):
        return all(lo <= n <= hi for n, (lo, hi) in zip(self.counts(u), self.box, strict=True))

    def trivial(self):
        """One point, or a forced line with consecutive integer counts."""
        m, k = self.m, self.k
        if all(t % k == 0 for t in m):
            return [(m[0] // k, m[1] // k)], [k]
        if not any(t == k * l or t == k * h for t, (l, h) in zip(m, self.box, strict=True)):
            return None
        i, j = (i for i, t in enumerate(m) if t % k)
        row = [t // k for t in m]
        row[j] += 1
        a = tuple(row[:2])
        row[j] -= 1
        row[i] += 1
        b = tuple(row[:2])
        r = m[i] % k
        return [a, b], [k - r, r]

    def _get(self, u):
        need(self.inside(u), "row outside the polygon")
        lo, hi, _ = self.peak.row(self.real_row(u))
        return lo, hi, hi + BEND * (u[0] ** 2 + u[1] ** 2)

    def _ends(self, u):
        """A certified subset of endpoint maximizers, possibly empty."""
        row = self.real_row(u)
        sites = self.peak.sites
        easy = {
            e
            for e in (-1, 1)
            if all(not t or e * a <= 0 for t, (a, h) in zip(row, sites, strict=True))
        }
        if easy:
            return easy
        end = self.peak.endpoint(row)
        if end is not None:
            return {end}
        if any(t and not h and abs(a) == 1 for t, (a, h) in zip(row, sites, strict=True)):
            return set()
        peak = self.peak
        if any(not h and abs(a) == 1 for a, h in sites):
            # Inactive endpoint sites do not change the product. Omit
            # them to evaluate the endpoint logs without log(0).
            active = [(t, z) for t, z in zip(row, sites, strict=True) if t]
            row, sites = map(tuple, zip(*active, strict=True))
            peak = Peak(sites, self.b, squared=True)
        powers = Counter()
        for t, (a, h) in zip(row, sites, strict=True):
            if t:
                add_ratio(powers, ((1 + a) ** 2 + h) / ((1 - a) ** 2 + h), t)
        if not equal_product(powers):
            return set()
        # The two endpoint values agree. Bound every other local maximum.
        n = sum(row)
        extra = n.bit_length() + 2

        def score(x):
            return sum(t * v for t, v in zip(row, peak.values(x, self.b + extra), strict=True))

        bound = score(1) - 2 * n - (1 << (extra - 3))
        if all(abs(x) == 1 or score(x) <= bound for x in peak.probes(row)):
            return {-1, 1}
        return set()

    def signature(self, u, sign, powers, shapes):
        """Cancel rational endpoint values, common powers and reflections."""
        row = self.real_row(u)
        sites = self.peak.sites
        ends = self.ends(u)
        if ends:
            s = min(ends)
            for t, (a, h) in zip(row, sites, strict=True):
                if t:
                    add_ratio(powers, (s - a) ** 2 + h, t * sign)
            return
        d = gcd(*row)
        shape = min(
            tuple(sorted((s * a, h, t // d) for t, (a, h) in zip(row, sites, strict=True) if t))
            for s in (-1, 1)
        )
        shapes[shape] += d * sign

    def exact_flip(self, a, b, c, d):
        if self.get(c)[0] + self.get(d)[0] >= self.get(a)[1] + self.get(b)[1]:
            return "separated"
        if self.ends(a) & self.ends(b):
            return "common peak"
        powers = Counter()
        shapes = Counter()
        for u, sign in ((a, -1), (b, -1), (c, 1), (d, 1)):
            self.signature(u, sign, powers, shapes)
        if not any(shapes.values()) and equal_product(powers):
            return "equal products"
        return None


def verify(data, doc, *, bits=None, exact=False):
    keys = {"format", "input", "bits", "vertices"}
    need(
        type(doc) is dict and set(doc) == keys and doc["format"] == FORMAT,
        "unknown proof format",
    )
    need(dump(data) == dump(doc["input"]), "proof for a different input")
    m = Problem(data, doc["bits"])
    need(bits is None or type(bits) is int and m.bits >= bits, "insufficient precision")
    raw = doc["vertices"]
    need(type(raw) is list and 1 <= len(raw) <= 3, "need one to three vertices")
    pts = [vector(u, 2) for u in raw]
    need(all(m.inside(u) for u in pts), "infeasible vertex")
    easy = m.trivial()
    if easy:
        basis, reps = easy
        need(basis == pts, "use the canonical point or edge")
    else:
        need(len(pts) == 3, "missing triangle")
        reps = weights(pts, m.m, m.k)
        need(min(reps) >= 0, "inventory is outside the triangle")
    need(
        sum(reps) == m.k
        and all(
            sum(t * m.counts(u)[i] for u, t in zip(pts, reps, strict=True)) == m.m[i]
            for i in range(3)
        ),
        "wrong inventory",
    )

    shown = []
    low = high = height = 0
    for u, t in zip(pts, reps, strict=True):
        if t:
            l, h, g = m.get(u)
            low += t * l
            high += t * h
            height += t * g
            shown.append({"times": t, "counts": list(m.real_row(u)), "log_norm": [l, h]})
    unit = len(shown) == 1 or bool(
        set.intersection(*(m.ends(u) for u, t in zip(pts, reps, strict=True) if t))
    )
    checks = []
    defect = 0
    if unit:
        kind = "unit"
    elif easy:
        kind = "edge"
    else:
        lifted_ok = real_ok = True
        for a, b, c, d in flips(pts):
            if not m.inside(d):
                continue
            good = m.get(a)[2] + m.get(b)[2] <= m.get(c)[2] + m.get(d)[2]
            sign = m.exact_flip(a, b, c, d)
            upper = m.get(a)[1] + m.get(b)[1] - m.get(c)[0] - m.get(d)[0]
            if sign is None:
                defect = max(defect, upper)
            checks.append(dict(neighbor=list(d), lifted=good, exact=sign, upper_defect=upper))
            lifted_ok &= good
            real_ok &= sign is not None
        need(real_ok or lifted_ok or defect <= 8, "flip inequalities failed")
        kind = "exact" if real_ok else "interval"
    proved = kind != "interval"
    need(not exact or proved, "exact optimality has not been established")
    full = m.peak.row(m.m[: m.s])
    lo, hi = max(0, low - full[1]), high - full[0]
    if unit:
        lo = hi = 0
    lower = lo
    if not proved:
        # |lambda_i| is a determinant in the square, hence <=q**2.
        lower = max(0, lo - m.k * m.q * m.q * defect)
        if lifted_ok:
            lower = max(lower, height - m.k * (BEND * m.q * m.q + 2) - full[1])
    need(0 <= lower <= lo <= hi and hi - lower <= 1 << (m.b - m.bits), "invalid interval")
    return dict(
        rows=shown,
        log_full=list(full[:2]),
        log_K={"denominator_power": m.b, "chosen": [lo, hi], "minimum": [lower, hi]},
        complete=True,
        exact_choice=proved,
        criterion=kind,
        checks=checks,
        row_norms=m.get.cache_info().currsize,
    )


if __name__ == "__main__":
    cli_limits()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("proof")
    parser.add_argument("--exact", action="store_true")
    parser.add_argument("--bits", type=int)
    args = parser.parse_args()
    try:
        status = verify(read(args.input), read(args.proof), exact=args.exact, bits=args.bits)
        msg = report_text(status)
    except (ValueError, OSError) as error:
        raise SystemExit(str(error)) from error
    print(
        msg,
        end="",
    )
