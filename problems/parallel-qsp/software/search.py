"""Anytime certified partition optimization. Float values propose cuts only."""
from fractions import Fraction
from itertools import combinations
from math import cos, log, pi, prod
from random import Random

from construct import construct


def children(state, obj, cap):
    """Canonical first use of a bin removes label symmetry. Do not force equal sizes."""
    for j, group in enumerate(state):
        if len(group) < cap:
            yield state[:j]+(group+(obj,),)+state[j+1:]
        if not group:
            break


def canonical(part):
    return tuple(sorted(tuple(sorted(g)) for g in part))


def greedy_order(data):
    """Earlier branching on objects that change most over the interval."""
    def key(i):
        x, y = data.z[i]
        a, b = max(0, abs(x)-data.B)**2+y*y, (abs(x)+data.B)**2+y*y
        return (a/b, -abs(x), x)
    return sorted(range(data.n), key=key)


class Proposals:
    def __init__(self, data, k):
        self.data, self.k = data, k
        self.cap = (data.n+k-1)//k
        self.order = greedy_order(data)
        m = max(48, 3*data.n)
        # Keep the integer mesh out of floating point even for tiny root separations.
        self.points = [round(data.B*Fraction(cos(pi*i/m))) if i*2 != m else 0
                       for i in range(m+1)]
        # Never use the grid to upper-bound a norm.
        self.rows = []
        for x, y in data.z:
            self.rows.append([log(max(1, (t-x)**2+y*y))-2*log(data.B) for t in self.points])
        self.zeros = [0.0]*len(self.points)

    def field(self, group):
        row = self.zeros[:]
        for i in group:
            row = [a+b for a, b in zip(row, self.rows[i])]
        return row

    def grid(self, groups):
        return sum(max(self.field(g)) for g in groups)

    def candidates(self, sample=256, seed=20261105):
        n, k = self.data.n, self.k
        d = sorted(range(n), key=lambda i: self.data.z[i])
        sizes = [n//k+(i < n % k) for i in range(k)]

        def chunks(a):
            start = 0
            out = []
            for size in sizes:
                out.append(a[start:start+size])
                start += size
            return out

        samples = {}
        rng = Random(seed)
        perm = d[:]
        for _ in range(max(1, sample)):
            rng.shuffle(perm)
            part = canonical(chunks(perm))
            if part not in samples:
                samples[part] = self.grid(part)
        baseline = {
            "sorted": chunks(d),
            "stride": [d[j::k] for j in range(k)],
            "tree": construct(self.data, k, audit=True),
            "sample": min(samples, key=samples.get),
        }
        # Also try a local exchange search, including transfers into unfilled bins.
        starts = list(baseline.values())+sorted(samples, key=samples.get)[:4]
        local = min((self.exchange(x) for x in set(map(canonical, starts))), key=self.grid)
        return {**baseline, "exchange": local}

    def exchange(self, part):
        groups = [list(g) for g in part]
        for _ in range(max(1, self.data.n)):
            fields = [self.field(g) for g in groups]
            move, best = None, -1e-11
            for i, j in combinations(range(len(groups)), 2):
                a, b = groups[i], groups[j]
                for x in a+([None] if len(a) < self.cap else []):
                    for y in b+([None] if len(b) < self.cap else []):
                        rx = self.zeros if x is None else self.rows[x]
                        ry = self.zeros if y is None else self.rows[y]
                        delta = [v-u for u, v in zip(rx, ry)]
                        score = max(u+v for u, v in zip(fields[i], delta))
                        score += max(u-v for u, v in zip(fields[j], delta))
                        score -= max(fields[i])+max(fields[j])
                        if score < best:
                            best, move = score, (i, j, x, y)
            if move is None:
                break
            i, j, x, y = move
            if x is not None:
                groups[i].remove(x)
                groups[j].append(x)
            if y is not None:
                groups[j].remove(y)
                groups[i].append(y)
        return groups

    def suggest_points(self, state, remaining):
        # A fractional completion predicts where each factor may be large.
        tail = self.field(remaining)
        free = sum(self.cap-len(g) for g in state) or 1
        fields = [self.field(g) for g in state]
        scores = [[a+b*(self.cap-len(g))/free for a, b in zip(row, tail)]
                  for g, row in zip(state, fields)]
        yield tuple(self.points[row.index(max(row))] for row in scores)
        if remaining:
            yield tuple(self.points[row.index(max(row))] for row in fields)

    def cut(self, state, remaining, points):
        """Lower bound on scaled product for all completions.

        Two bins use exact optimal assignment by ratios. With more bins a
        relaxation drops capacities on the objects still to be assigned.
        """
        v = [self.data.values(t) for t in points]
        costs = prod(row[i] for g, row in zip(state, v) for i in g)
        if not costs or not remaining:
            return costs
        if self.k == 2:
            a, b = v
            if any(a[i] == b[i] == 0 for i in remaining):
                return 0
            order = sorted(remaining, key=lambda i: (not b[i], Fraction(a[i], b[i] or 1)))
            left = max(0, len(remaining)+len(state[1])-self.cap)
            right = min(len(remaining), self.cap-len(state[0]))
            t = min(right, max(left, sum(a[i] < b[i] for i in order)))
            return costs*prod(a[i] for i in order[:t])*prod(b[i] for i in order[t:])
        available = [row for row, g in zip(v, state) if len(g) < self.cap]
        return costs*prod(min(row[i] for row in available) for i in remaining)


def initialize(data, k, sample=256, seed=20261105, gap=24):
    if k < 1 or not 1 <= gap < data.accuracy-3 or sample < 1:
        raise ValueError("invalid thread count, tolerance or sample size")
    planner = Proposals(data, k)
    candidates = planner.candidates(sample, seed)
    best = min(candidates.values(), key=data.score)
    full = data.norm(tuple(range(data.n)))
    return dict(k=k, accuracy=data.accuracy, gap=gap, order=planner.order,
                sample=sample, seed=seed, whole=full.report(),
                baselines={j: data.witness(g) for j, g in candidates.items()},
                best=data.witness(best), actions=[], cuts=[], nodes=0)


def frontier(job):
    """Rebuild the DFS stack from its processed prefix. Validate before resuming."""
    order, k = job["order"], job["k"]
    cap = (len(order)+k-1)//k
    stack = [((),)*k]
    for token in job["actions"]:
        state = stack.pop()
        if token == -1:
            obj = order[sum(map(len, state))]
            stack.extend(reversed(list(children(state, obj, cap))))
    return stack


def run(data, job, budget=None, checkpoint=None):
    """Mutates job. One expansion or terminal cut per node, prefix resumable."""
    k, n, S = job["k"], data.n, data.S
    plan = Proposals(data, k)
    stack = frontier(job)
    order, codes = job["order"], job["actions"]
    seen = {tuple(v): i for i, v in enumerate(job["cuts"])}
    best = data.score(job["best"]["bins"])
    g = 1 << job["gap"]
    universal = job["whole"][0]*S**(k-1)
    # Compare products of n lower samples (units S^-n) with k norms (units S^-k).
    lhs, rhs = (g+1)*S**max(0, k-n), g*S**max(0, n-k)
    start = job["nodes"]
    while stack and universal*(g+1) < g*best:
        if budget is not None and job["nodes"]-start >= budget:
            break
        state = stack.pop()
        j = sum(map(len, state))
        remaining = order[j:]
        for points in plan.suggest_points(state, remaining):
            if plan.cut(state, remaining, points)*lhs >= best*rhs:
                break
        else:
            if remaining:
                points = None
                stack.extend(reversed(list(children(state, order[j], plan.cap))))
            else:
                w = data.witness(state)
                score = prod(v[1] for v in w["norms"])
                if score < best:
                    job["best"], best = w, score
                points = tuple(v[2] for v in w["norms"])
                if plan.cut(state, [], points)*lhs < best*rhs:
                    raise ArithmeticError("insufficient precision in the optimality cut")
        if points is None:
            codes.append(-1)
        else:
            if points not in seen:
                seen[points] = len(seen)
                job["cuts"].append(list(points))
            codes.append(seen[points])
        job["nodes"] += 1
        if checkpoint and job["nodes"] % 10000 == 0:
            checkpoint(job)
    return "universal" if universal*(g+1) >= g*best else "covered" if not stack else "partial"
