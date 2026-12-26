#!/usr/bin/env python3
"""Two-thread optimizer using shared sample pairs and a bit set of surviving splits."""
import argparse
from pathlib import Path
from math import prod
from random import Random

from join_check import verify
from reserve import seed_incumbent
from search import Proposals
from solve import create, save
from verify import coefficients, read, require, signature


def products(a, b, indices):
    out = [1]
    for i in indices:
        out = [t*b[i] for t in out]+[t*a[i] for t in out]
    return out


class Table:
    def __init__(self, data):
        self.data = data
        n = data.n
        self.first = tuple(range(0, n, 2))
        self.second = tuple(range(1, n, 2))
        self.right = [[] for _ in range(len(self.second)+1)]
        for k in range(1 << len(self.second)):
            self.right[k.bit_count()].append(k)
        self.left = {}
        for i in range(1 << len(self.first)):
            d = n//2-i.bit_count()
            if (n % 2 or i & 1) and 0 <= d < len(self.right):
                self.left[i] = d
        self.state = {}

    def restart(self, points, limit):
        self.state = {i: (1 << len(self.right[d]))-1 for i, d in self.left.items()}
        for pair in points:
            self.cut(pair, limit)

    def cut(self, pair, limit):
        # Here we use the producer's downward rounding. The checker
        # instead multiplies exact lower numerators in a different split.
        x, y = map(self.data.values, pair)
        a = products(x, y, self.first)
        b = products(x, y, self.second)
        buckets = [[] for _ in self.right]
        for i in self.state:
            buckets[self.left[i]].append(i)
        for d, rows in enumerate(buckets):
            if not rows:
                continue
            right = sorted((b[j], k) for k, j in enumerate(self.right[d]))
            mask, t = 0, 0
            for i in sorted(rows, key=a.__getitem__, reverse=True):
                while t < len(right) and a[i]*right[t][0] < limit:
                    mask |= 1 << right[t][1]
                    t += 1
                self.state[i] &= mask
                if not self.state[i]:
                    del self.state[i]

    def split(self, i, bit):
        j = self.right[self.left[i]][bit.bit_length()-1]
        a, b = [], []
        for indices, u in ((self.first, i), (self.second, j)):
            for t, v in enumerate(indices):
                (a if u >> t & 1 else b).append(v)
        return tuple(sorted(a)), tuple(sorted(b))

    def choices(self, target, even, rng, count=12):
        # Draw from different rows. Always return a survivor when one
        # exists, so an empty list certifies exhaustion on the producer side.
        proposals = []
        order = list(self.state)
        rng.shuffle(order)
        for i in order:
            bits = self.state[i]
            while bits:
                bit = bits & -bits
                assignment = self.split(i, bit)
                if signature(assignment, self.data.z, even) != target:
                    proposals.append(assignment)
                    break
                self.state[i] ^= bit
                bits -= bit
            if not self.state[i]:
                del self.state[i]
            if len(proposals) == count:
                break
        return proposals


def propose(plan, options):
    """Select a separating pair by sampling assignments and testing grid maxima."""
    rows = [(a, b, plan.field(a), plan.field(b)) for a, b in options]
    best = None
    for a, b, p, q in rows:
        i = p.index(max(p))
        j = q.index(max(q))
        score = sum(x[i]+y[j] for _, _, x, y in rows)
        entry = (score, (plan.points[i], plan.points[j]), (a, b))
        if best is None or entry > best:
            best = entry
    _, pair, groups = best
    return pair, groups


def start(poly, bits=128, accuracy=36, gap=24, sample=256, seed=20261105, reserves=False):
    core, data = create(poly, 2, bits, accuracy, gap, sample, seed)
    require(data.n >= 2, "use solve.py below degree four")
    if reserves:
        seed_incumbent(core, data)
    return {"format": "pqsp-join-1", "core": core, "points": [], "relax": False}, data


def load_job(path, poly):
    doc = read(path)
    verify(doc, poly)
    from norms import Domain
    core = doc["core"]
    job = core["job"]
    data = Domain(core["roots"], job["accuracy"])
    require(data.witness(job["best"]["bins"]) == job["best"], "changed incumbent")
    require(type(doc["relax"]) is bool, "bad mode")
    return doc, data


def search(doc, data, path, steps=-1):
    core = doc["core"]
    job = core["job"]
    even = not any(coefficients(core["polynomial"])[1::2])
    gap = 1 << job["gap"]
    points = doc["points"]
    plan = Proposals(data, 2)
    table = None
    previous = None
    count = 0
    while True:
        best = job["best"]
        upper = prod(row[1] for row in best["norms"])
        if upper*gap <= (gap+1)*data.S*job["whole"][0] or count == steps:
            break
        if table is None:
            table = Table(data)
        bar = upper*data.S**(data.n-2)
        if doc["relax"]:
            bar = (bar*gap+gap)//(gap+1)
        if previous != bar:
            table.restart(points, bar)
            previous = bar
        wanted = signature(best["bins"], data.z, even)
        pool = table.choices(wanted, even, Random(job["seed"]+len(points)))
        if not pool:
            break
        pair, groups = propose(plan, pool)
        if plan.cut(groups, (), pair) < bar:
            w = data.witness(groups)
            score = prod(row[1] for row in w["norms"])
            if score < upper:
                job["best"] = w
                doc["relax"] = False
                previous = None
                continue
            pair = tuple(v[2] for v in w["norms"])
            if plan.cut(groups, (), pair) < bar:
                if not doc["relax"]:
                    doc["relax"] = True
                    previous = None
                    continue
                raise ArithmeticError("increase root and norm precision on a fresh job")
        table.cut(pair, bar)
        points.append(list(pair))
        count += 1
        if count % 16 == 0:
            save(doc, path)
    save(doc, path)
    return verify(read(path), core["polynomial"], complete=steps == -1)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("proof", type=Path)
    p.add_argument("--steps", type=int, default=-1, help="additional global cuts, -1 to finish")
    p.add_argument("--resume", action="store_true")
    p.add_argument("--reserves", action="store_true")
    p.add_argument("--accuracy", type=int, default=36)
    p.add_argument("--gap", type=int, default=24)
    p.add_argument("--bits", type=int, default=128)
    p.add_argument("--sample", type=int, default=256)
    p.add_argument("--large", action="store_true",
                   help="allow D > 30 (exponential memory and work)")
    a = p.parse_args()
    if a.input.resolve() == a.proof.resolve() or a.steps < -1:
        p.error("require different files and steps >= -1")
    poly = read(a.input)
    if not a.large and len(poly) > 61:
        p.error("above D=30 the pair table can be large. Use solve.py or pass --large")
    if a.resume:
        if a.reserves:
            p.error("--reserves is for initial creation")
        doc, data = load_job(a.proof, poly)
    else:
        if a.proof.exists():
            p.error("choose a new output or use --resume")
        doc, data = start(poly, a.bits, a.accuracy, a.gap, a.sample, reserves=a.reserves)
    report = search(doc, data, a.proof, a.steps)
    print(report["status"], report["cuts"], "cuts,", report["partitions"],
          "partitions, winner proved", report["winner_proved"])
    print("K^2 (rounded)", *(float(q) for q in report["optimal_squared"]))


if __name__ == "__main__":
    main()
