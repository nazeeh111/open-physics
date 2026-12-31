"""Propose a split, certify three norms and separate the competitors by count.
Use --steps for additional binary count cuts. Existing outputs require --resume.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import prod
from contextlib import contextmanager
import json
import os
from pathlib import Path
from tempfile import NamedTemporaryFile

from lift_check import fingerprint, need, norm, parse, read, show, verify


def evaluate(z, m, x):
    stack = [((x-a)**2+b)**k for (a, b, _), k in zip(z, m, strict=True) if k]
    while len(stack) > 1:
        stack = [stack[j]*stack[j+1] for j in range(0, len(stack)-1, 2)] + (
            [stack[-1]] if len(stack) % 2 else [])
    return stack[0] if stack else Q(1)


def support(lines, m, t, u, v):
    val, slope = Q(1), Q()
    n = sum(m)
    for (a, b), count in zip(lines, m, strict=True):
        if not count:
            continue
        y = a*t+b
        if y <= 0:
            return None
        val *= y**count
        slope += count*a/y
    if slope == 0:
        return val
    excess = max((v-t)*slope, (u-t)*slope)
    return val*(1+excess/n)**n


def enclose(z, m, bits=32):
    """Use a nonnegative affine upper lift of each squared distance."""
    seen = {}

    def test(x):
        if x not in seen:
            seen[x] = evaluate(z, m, x)
        return seen[x]

    one = Q(1)
    at = max((-one, one), key=test)
    if all(not j or abs(a) <= Q(1, 2) for (a, _, _), j in zip(z, m, strict=True)):
        return [str(at), -1, "E"], test(at), test(at)
    tolerance = 1+Q(1, 1 << bits)
    pending = [(-one, one)]
    tree = []
    high = Q()
    # Seed large lobes before a depth-first traversal.
    at = max([at]+[Q(i, 8) for i in range(-7, 8)], key=test)
    while pending:
        u, v = pending.pop()
        t = (u+v)/2
        at = max((at, t), key=test)
        lines = [(u+v-2*a, a*a+b-u*v) for a, b, _ in z]
        for code, x in sorted(zip("LMR", (u, t, v)), key=lambda e: -test(e[1])):
            cap = support(lines, m, x, u, v)
            if cap is not None and cap <= test(at)*tolerance:
                tree.append(code)
                high = max(high, cap)
                break
        else:
            tree.append("S")
            need(len(tree) < 30000 and v-u > Q(1, 1 << 250), "peak proof budget")
            pending.extend(((t, v), (u, t)))
    lo = test(at)
    need(0 < lo <= high, "invalid peak enclosure")
    return ([str(at), -1 if high == lo else bits, "".join(tree)],
            lo, lo if high == lo else lo*tolerance)


def geometry(z, theta, whole):
    edge = max(abs(a) for a, _, _ in z)
    if edge <= Q(1, 3) and all(h <= theta**2*(1-3*edge)**2 for _, h, _ in z):
        return {"theta": str(theta), "tests": "central"}
    m = tuple(r[2] for r in z)
    tests = []
    for a, h, _ in z:
        d = h/theta**2
        near = max(Q(0), abs(a)-1)**2
        if d <= near:
            tests.append("auto")
            continue
        if d > near+4:
            tests.append("cap")
            continue
        lines = [(2*(a-x), x*x+b+d-a*a) for x, b, _ in z]
        # The positive part relevant to the maximum is an interval.
        low = max([Q(-1)]+[-c/l for l, c in lines if l > 0])
        high = min([Q(1)]+[-c/l for l, c in lines if l < 0])
        witness = "?"
        x = max(low, min(a, high))
        for _ in range(62):
            nums = [l*x+c for l, c in lines]
            need(min(nums) > 0, "intersection of positive affine factors")
            score = prod(f**k for f, k in zip(nums, m, strict=True))
            if score*5 > 37*whole[2] and d > (x-a)**2:
                witness = ["lower", str(x)]
                break
            if score <= 7*whole[1] and support(lines, m, x, Q(-1), Q(1)) <= 7*whole[1]:
                witness = ["upper", str(x)]
                break
            slope = sum(j*l/f for (l, _), j, f in zip(lines, m, nums, strict=True))
            if slope > 0:
                low = x
            else:
                high = x
            if low == high or not slope:
                break
            x = (low+high)/2
        tests.append(witness)
    return {"theta": str(theta), "tests": tests}


def opposite(m, row):
    return tuple(v-c for v, c in zip(m, row, strict=True))


def minimize(z, box, group, allowed, x, y):
    """Unconstrained order statistic, then clamp its group count to the quota."""
    target = sum(t[2] for t in z)//2
    base = tuple(l for l, _ in box)
    k = target-sum(base)
    free = [u-l for l, u in box]
    maximum = min(allowed-sum(base[j] for j in group),
                  sum(free[j] for j in group), k)
    outside = sum(free[j] for j in range(len(z)) if j not in group)
    if maximum < max(0, k-outside):
        return None
    if x is None:
        return True
    quot = [((a-x)**2+b)/((a-y)**2+b) for a, b, _ in z]
    order = sorted(range(len(z)), key=quot.__getitem__)
    want = 0
    need_k = k
    for i in order:
        d = min(need_k, free[i])
        want += d*(i in group)
        need_k -= d
    take = min(maximum, want)
    counts = list(base)
    other = k-take
    for i in order:
        if i in group:
            d = min(take, free[i])
            take -= d
        else:
            d = min(other, free[i])
            other -= d
        counts[i] += d
    need(other == take == 0, "unfilled assignment")
    return tuple(counts)


def cyclic(z):
    before = 0
    row = [0]*len(z)
    for i in sorted(range(len(z)), key=z.__getitem__):
        after = before+z[i][2]
        row[i] = after//2-before//2
        before = after
    return tuple(row)


def bounds(z, counts, x, y):
    return evaluate(z, counts, x)*evaluate(z, opposite(tuple(t[2] for t in z), counts), y)


class Run:
    def __init__(self, doc, theta=Q(1, 2), bits=32, proof=None):
        self.z = z = parse(doc)
        self.m = tuple(t[2] for t in z)
        self.k = sum(self.m)//2
        self.bits = bits
        self.cache = {}
        self.pool = set()
        self.zeros = {a for a, h, _ in z if h == 0}
        self.claim = None

        if proof is None:
            g = [i for i, (a, _, _) in enumerate(z) if a < 0]
            cut = sum(self.m[i] for i in g)*self.k//sum(self.m)
            self.claim = {"input": fingerprint(doc), "rounds": 0, "bits": bits,
                          "cover": {"group": g, "cut": cut, "trees": [[], []]}}
            self.whole = self.peak(self.m)
            self.claim["geometry"] = geometry(z, theta, self.whole)
            self.best = None
            self.try_row(cyclic(z))
        else:
            previous = verify(doc, proof)
            self.claim = proof
            need(Q(proof["geometry"]["theta"]) == theta and proof["bits"] == bits,
                 "different theta or norm precision")
            old_peak = proof["peaks"][0]
            self.whole = (old_peak, *norm(z, self.m, old_peak))
            self.best = previous["hi"]*self.whole[1]
            self.try_row(tuple(proof["row"]))
            for parent, index, *_ in self.collect():
                if parent[index]:
                    pair = tuple(map(Q, parent[index]))
                    if not self.zeros.intersection(pair):
                        self.pool.update((pair, pair[::-1]))
        self.refresh()

    def peak(self, row):
        if row not in self.cache:
            self.cache[row] = enclose(self.z, row, self.bits)
        return self.cache[row]

    def safe(self, t):
        if t not in self.zeros:
            return t
        # At most one of these dyadic offsets can hit each other zero.
        delta = Q(-1 if t > 0 else 1, 1 << (self.bits+2))
        while t+delta in self.zeros:
            delta /= 2
        return t+delta

    def try_row(self, row):
        a, b = self.peak(row), self.peak(opposite(self.m, row))
        probes = tuple(self.safe(Q(t[0][0])) for t in (a, b))
        self.pool.add(probes)
        self.pool.add(probes[::-1])
        if self.best is None or a[2]*b[2] < self.best:
            self.best = a[2]*b[2]
            self.claim["row"] = list(row)
            self.claim["peaks"] = [self.whole[0], a[0], b[0]]

    def sides(self):
        cover = self.claim["cover"]
        grp = frozenset(cover["group"])
        yield grp, cover["cut"], 0
        yield frozenset(range(len(self.z)))-grp, self.k-cover["cut"]-1, 1

    def collect(self):
        for g, limit, i in self.sides():
            tree = self.claim["cover"]["trees"]
            pending = [(tree, i, tuple((0, j) for j in self.m))]
            while pending:
                parent, index, box = pending.pop()
                rule = parent[index]
                if not minimize(self.z, box, g, limit, None, None):
                    parent[index] = "empty"
                elif len(rule) == 4:
                    j, cut = rule[:2]
                    l, u = box[j]
                    for key, b in ((2, (l, cut)), (3, (cut+1, u))):
                        pending.append((rule, key, box[:j]+(b,)+box[j+1:]))
                else:
                    yield parent, index, box, g, limit

    def refresh(self):
        self.undecided = []
        ends = (self.safe(Q(1)), self.safe(Q(-1)))
        base = [ends, ends[::-1]]
        for parent, index, box, g, limit in self.collect():
            prior = parent[index]
            if all(l == h for l, h in box):
                fixed = tuple(v for v, _ in box)
                self.try_row(fixed)
                x = self.peak(fixed)[0][0]
                y = self.peak(opposite(self.m, fixed))[0][0]
                if not prior or bounds(self.z, fixed, Q(x), Q(y)) >= bounds(
                        self.z, fixed, *map(Q, prior)):
                    parent[index] = [x, y]
                continue
            probes = list(base)+sorted(self.pool)
            if prior:
                probes.insert(0, tuple(map(Q, prior)))
            best = self.whole[1]
            witness = []
            guess = None
            for x, y in dict.fromkeys(probes):
                row = minimize(self.z, box, g, limit, x, y)
                price = bounds(self.z, row, x, y)
                if price > best:
                    witness = [str(x), str(y)]
                    best = price
                    guess = row
            if guess is None:
                guess = minimize(self.z, box, g, limit, Q(0), Q(0)) if all(
                    a or h for a, h, _ in self.z) else neutral_row(self.z, box, g, limit)
            self.try_row(guess)
            parent[index] = witness
            if any(l < u for l, u in box):
                self.undecided.append((best, parent, index, box))

    def step(self):
        if not self.undecided:
            return False
        lower, parent, index, box = min(self.undecided, key=lambda v: v[0])
        if lower >= self.best:
            return False
        j = max(range(len(box)), key=lambda i: box[i][1]-box[i][0])
        l, u = box[j]
        # Both sub-boxes inherit their parent's valid probe. This makes the
        # lower bound monotone even if a resumed search proposes other pairs.
        previous = parent[index]
        parent[index] = [j, (l+u)//2, previous.copy(), previous.copy()]
        self.claim["rounds"] += 1
        self.refresh()
        return True


def neutral_row(z, box, g, limit):
    t = Q(1, 3)
    while any(not h and a == t for a, h, _ in z):
        t /= 2
    return minimize(z, box, g, limit, t, t)


@contextmanager
def commit_lock(directory):
    """Serialize same-directory commits by cooperating writers on local POSIX filesystems."""
    if os.name == "posix":
        import fcntl
        fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            yield
        finally:
            os.close(fd)
    else:
        # Other platforms require a single writer for each checkpoint.
        yield


def save(doc, target, claim, original, previous=None):
    verdict = verify(doc, claim)
    if previous is not None:
        need(verdict["lo"] >= previous["lo"] and verdict["hi"] <= previous["hi"],
             "checkpoint would lose a certified bound")
    data = (json.dumps(claim, separators=(",", ":"), sort_keys=True)+"\n").encode()
    with NamedTemporaryFile(dir=target.parent, prefix=".lift-", delete=False) as stream:
        temporary = Path(stream.name)
        stream.write(data)
    try:
        need(read(temporary) == claim, "staging changed")
        with commit_lock(target.parent):
            if original is None:
                os.link(temporary, target)
            else:
                need(not target.is_symlink() and target.read_bytes() == original, "checkpoint changed")
                os.replace(temporary, target)
            need(target.read_bytes() == data, "readback")
    finally:
        temporary.unlink(missing_ok=True)
    return verdict, data


def run(path, output, theta=Q(1, 2), bits=32, steps=0, resume=False):
    need(path.resolve() != output.resolve(), "different paths required")
    need(1 <= bits <= 128 and 0 < theta < 1 and steps >= 0, "parameters")
    doc = read(path)
    old = None
    if resume:
        old = output.read_bytes()
        proof = read(output)
        report = verify(doc, proof)
        need(Q(proof["geometry"]["theta"]) == theta and proof["bits"] == bits,
             "different theta or norm precision")
        if report["optimal"] or not steps:
            return report
    else:
        need(not output.exists(), "existing output, use --resume")
        proof = None
    state = Run(doc, theta, bits, proof)
    # A refresh can prove optimality without a further split.
    if not resume or state.claim != json.loads(old):
        report, old = save(doc, output, state.claim, old, report if resume else None)
        if report["optimal"]:
            return report
    for _ in range(steps):
        if not state.step():
            break
        report, old = save(doc, output, state.claim, old, report)
        if report["optimal"]:
            break
    return report


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--resume", action="store_true")
    p.add_argument("--steps", type=int, default=0)
    p.add_argument("--bits", type=int, default=32)
    p.add_argument("--theta", type=Q, default=Q(1, 2))
    args = p.parse_args()
    show(run(args.input, args.output, args.theta, args.bits, args.steps, args.resume))
