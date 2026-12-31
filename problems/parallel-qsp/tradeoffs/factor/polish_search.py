"""Deterministic proposals for compressed root inventories.

The grid is only a scoring device. The separate reader knows neither how
the rows were proposed nor which locations were used in the score.
"""

from collections import Counter
from itertools import combinations, pairwise
from math import isqrt

from check import insist
from peak import _half_log

from chord import Chord
from polish_check import FORMAT, STAGES, indices, total, unit
from row_model import Model, cyclic, initial, pack


def assignment(costs):
    """Minimum-cost perfect matching of a small square integer matrix.

    Shortest augmenting paths with feasible dual potentials. Entries may be
    negative. A deterministic order settles ties.
    """
    n = len(costs)
    u, v, owner, pred = ([0] * (n + 1) for _ in range(4))
    for row in range(1, n + 1):
        owner[0] = row
        gap = [None] * (n + 1)
        used = [False] * (n + 1)
        col = 0
        while owner[col]:
            used[col] = True
            a = owner[col]
            delta = None
            for b in range(1, n + 1):
                if used[b]:
                    continue
                residual = costs[a - 1][b - 1] - u[a] - v[b]
                if gap[b] is None or residual < gap[b]:
                    gap[b], pred[b] = residual, col
                if delta is None or gap[b] < delta:
                    delta, next_col = gap[b], b
            for b in range(n + 1):
                if used[b]:
                    u[owner[b]] += delta
                    v[b] -= delta
                else:
                    gap[b] -= delta
            col = next_col
        while col:
            source = pred[col]
            owner[col] = owner[source]
            col = source
    permutation = [0] * n
    for col in range(1, n + 1):
        permutation[owner[col] - 1] = col - 1
    return permutation


class Scores:
    """Quantized log profiles on a rational endpoint-refined test set."""

    def __init__(self, model, oracle, witnesses, stage):
        self.m = model
        n = sum(model.m)
        density = min(64, 12 + isqrt(model.s)) * stage
        # All arithmetic, including grid construction, is deterministic.
        q = oracle.grid
        xs = {
            side * (q - q * j * j // (density * density))
            for j in range(density + 1)
            for side in (-1, 1)
        }
        # Resolve thin boundary layers at large compressed degrees.
        for shift in range(1, 2 * n.bit_length() + 2):
            xs.add(q - (q >> shift))
            xs.add((q >> shift) - q)
        xs.update(witnesses)
        if n > max(1000, 4 * model.s):
            # Resolve changes of peak position near the two endpoints.
            for x in witnesses:
                r = q - abs(x)
                if 0 < r < q // 8:
                    for j in range(6, 27):
                        y = q - (r * j // 16)
                        xs.update((-y, y))
        self.xs = tuple(sorted(xs))
        p = max(26, n.bit_length() + 16)
        logs = []
        for d, a, v in oracle.coords:
            # Remove a constant from the whole column. A zero is assigned
            # a finite floor here only. No log zero enters the proof.
            values = [(d * x - a) ** 2 + v for x in self.xs]
            ref = max(values)
            logs.append(tuple(_half_log(t, ref, p) if t else -(2 * p << p) for t in values))
        self.full = list(self.profile(model.m, logs))
        peak = max(self.full)
        self.full = tuple(x - peak for x in self.full)
        self.log = logs + [(0,) * len(self.xs)]  # degree slack is a constant
        self.box = model.box + [(0, model.q)]

    @staticmethod
    def profile(row, logs):
        pairs = [(count, values) for count, values in zip(row, logs) if count]
        if not pairs:
            return (0,) * len(logs[0])
        return tuple(
            sum(count * values[j] for count, values in pairs) for j in range(len(logs[0]))
        )

    def value(self, plan):
        return sum(t * max(self.profile(row, self.log)) for row, t in plan.items())

    def position(self, row):
        scores = self.profile(row, self.log)
        return self.xs[scores.index(max(scores))]

    def merge(self, order):
        """Recursively associate the high/low counts at disjoint sites.

        Each node keeps residual row profiles k*row - subtree. The missing
        sites contribute their fractional uniform share to every row.
        """
        k = self.m.k
        baseline = [n // k for n in self.m.m]
        order = [i for i in order if self.m.m[i] % k]
        if not order:
            return Counter({tuple(baseline): k})

        def visit(lo, hi):
            if hi == lo + 1:
                i = order[lo]
                rem = self.m.m[i] % k
                upper = tuple((k - rem) * x for x in self.log[i])
                lower = tuple(-rem * x for x in self.log[i])
                return i, [1] * rem + [0] * (k - rem), [upper] * rem + [lower] * (k - rem)
            mid = (lo + hi) // 2
            left, m, x = visit(lo, mid)
            right, n, y = visit(mid, hi)
            target, extra = divmod(sum(m) + sum(n), k)
            # The diagonal in opposite degree order always respects the
            # two allowed sums. Restricting to blocks keeps this property.
            a = sorted(range(k), key=m.__getitem__)
            b = sorted(range(k), key=n.__getitem__, reverse=True)
            perm = [0] * k
            # At lower levels many rows are identical. Their vector objects
            # are shared deliberately, so each score need only be formed once.
            prices = {}
            for start in range(0, k, 12):
                ls, rs = a[start : start + 12], b[start : start + 12]
                cost, width = [], 0
                for i in ls:
                    row = []
                    for j in rs:
                        if target <= m[i] + n[j] <= target + bool(extra):
                            key = id(x[i]), id(y[j])
                            if key not in prices:
                                prices[key] = max(
                                    r + s + t for r, s, t in zip(self.full, x[i], y[j])
                                )
                            val = prices[key]
                            width = max(width, abs(val))
                            row.append(val)
                        else:
                            row.append(None)
                    cost.append(row)
                penalty = 1 + 2 * width * len(ls)
                matrix = [[penalty if c is None else c for c in row] for row in cost]
                for i, j in enumerate(assignment(matrix)):
                    insist(cost[i][j] is not None, "illegal degree in profile matching")
                    perm[ls[i]] = rs[j]
            sums = [m[i] + n[j] for i, j in enumerate(perm)]
            profiles = {}
            merged = []
            for i, j in enumerate(perm):
                key = id(x[i]), id(y[j])
                if key not in profiles:
                    profiles[key] = tuple(r + s for r, s in zip(x[i], y[j]))
                merged.append(profiles[key])
            return (left, right, perm), sums, merged

        bins = [baseline.copy() for _ in range(k)]

        def assign(tree, slot, index):
            if type(tree) is int:
                bins[slot][tree] += index < self.m.m[tree] % k
                return
            left, right, perm = tree
            assign(left, slot, index)
            assign(right, slot, perm[index])

        tree, _, _ = visit(0, len(order))
        for j in range(k):
            assign(tree, j, j)
        return Counter(map(tuple, bins))

    def packets(self, u, v, a, b, p, q):
        """Cross a barrier where either single-site move would overshoot.

        Form three groups at the two largest gaps in the active contrast.
        The two independently varying group totals determine the third.
        A short displacement can involve many different sites from one group.
        """
        contrast = [vec[p] - vec[q] for vec in self.log]
        ids = [
            i
            for i, ((lo, hi), x, y) in enumerate(zip(self.box, u, v))
            if min(hi - x, y - lo) or min(x - lo, hi - y)
        ]
        order = sorted(ids, key=contrast.__getitem__)
        gaps = [
            (contrast[j] - contrast[i], t)
            for t, (i, j) in enumerate(pairwise(order), 1)
            if contrast[j] > contrast[i]
        ]
        if len(gaps) < 2:
            return None
        l, r = sorted(j for d, j in sorted(gaps, reverse=True)[:2])

        def moves(group):
            # Up to twelve transfers per group. The unit queues favor
            # repairing count imbalances left by previous passes.
            out = {0: ((0,) * len(a), ())}
            for direction in (-1, 1):
                changed = []
                values = (0,) * len(a)
                capacity = {}
                for i in group:
                    lo, hi = self.box[i]
                    capacity[i] = (
                        min(hi - u[i], v[i] - lo) if direction > 0 else min(u[i] - lo, hi - v[i])
                    )
                for step in range(1, 13):
                    pool = (i for i in group if capacity[i])
                    take = min(
                        pool,
                        key=lambda i: direction * (u[i] - v[i]) + 2 * changed.count(i),
                        default=None,
                    )
                    if take is None:
                        break
                    capacity[take] -= 1
                    changed.append(take)
                    values = tuple(x + direction * y for x, y in zip(values, self.log[take]))
                    out[step * direction] = values, tuple(changed)
            return out

        low = moves(order[:l])
        mid = moves(order[l:r])
        high = moves(order[r:])
        best = max(a) + max(b)
        result = None
        delta_groups = [0, 0, 0]
        for i, (x, ix) in low.items():
            for j, (y, iy) in high.items():
                if -i - j not in mid or not (i or j):
                    continue
                z, iz = mid[-i - j]
                # These two active tests alone can disqualify a move.
                shift = x[p] + y[p] + z[p] - x[q] - y[q] - z[q]
                if a[p] + b[q] + shift >= best or a[q] + b[p] - shift >= best:
                    continue
                diff = tuple(g + h + w for g, h, w in zip(x, y, z))
                cost = max(t + d for t, d in zip(a, diff)) + max(t - d for t, d in zip(b, diff))
                if cost < best:
                    best = cost
                    delta_groups = [i, j, -i - j]
                    transfers = [
                        (col, 1 if sign > 0 else -1)
                        for sign, items in zip(delta_groups, (ix, iy, iz))
                        for col in items
                    ]
                    result = cost, diff, transfers
        # Resort within each group at fixed totals by the cost at the
        # two active probes. This can move huge multiplicities in one pass.
        # Accept only after checking all sampled tests. When it overshoots,
        # retain the smaller packet move above.
        changes = [[0, 0, 0]]
        if any(delta_groups):
            changes.append(delta_groups)
        for change in changes:
            moves = {}
            for group, delta in zip((order[:l], order[r:], order[l:r]), change, strict=True):
                left = delta
                for index in group:
                    lo, hi = self.box[index]
                    count = min(u[index] - lo, hi - v[index])
                    moves[index] = -count
                    left += count
                for index in group:
                    lo, hi = self.box[index]
                    take = min(left, min(hi - u[index], v[index] - lo) - moves[index])
                    moves[index] += take
                    left -= take
                insist(left == 0, "infeasible active-profile redistribution")
            moves = [(idx, value) for idx, value in moves.items() if value]
            if not moves:
                continue
            diff = tuple(
                sum(m * self.log[idx][point] for idx, m in moves) for point in range(len(a))
            )
            cost = max(t + d for t, d in zip(a, diff)) + max(t - d for t, d in zip(b, diff))
            if cost < best:
                best = cost
                result = cost, diff, moves
        return result

    def improve(self, plan, sweeps):
        """Profile-guided integer transfers with exact discrete line searches.

        A pair of slots can improve only if a move decreases the sum at
        their current active probes. Rank outgoing columns by this test.
        """
        rows = [list(u) + [self.m.q - sum(u)] for u, t in sorted(plan.items()) for _ in range(t)]
        profiles = [self.profile(row, self.log) for row in rows]
        for _ in range(sweeps):
            pairs = []
            for i, j in combinations(range(len(rows)), 2):
                a, b = profiles[i], profiles[j]
                gap = max(a) + max(b) - max(x + y for x, y in zip(a, b))
                if gap > 0:
                    pairs.append((-gap, i, j))
            changed = False
            for rank, (_, i, j) in enumerate(sorted(pairs)[: max(96, 3 * len(rows))]):
                a, b = profiles[i], profiles[j]
                p, q = a.index(max(a)), b.index(max(b))
                if p == q:
                    continue
                left, right = [], []
                for ix, (u, v, bounds, scores) in enumerate(
                    zip(rows[i], rows[j], self.box, self.log, strict=True)
                ):
                    low, high = bounds
                    contrast = scores[p] - scores[q]
                    if u > low and v < high:
                        left.append((contrast, ix, min(u - low, high - v)))
                    if v > low and u < high:
                        right.append((contrast, ix, min(v - low, high - u)))
                best = max(a) + max(b)
                move = None
                for gain, give, avail in shortlist(left, True):
                    for loss, take, supply in shortlist(right, False):
                        if gain <= loss or give == take:
                            continue
                        delta = tuple(y - x for x, y in zip(self.log[give], self.log[take]))
                        score, amount = line(a, b, delta, min(avail, supply))
                        if score < best:
                            best, move = score, (give, take, delta, amount)
                packet = self.packets(rows[i], rows[j], a, b, p, q) if rank < 6 else None
                if packet and packet[0] < best:
                    _, diff, transfers = packet
                    for col, step in transfers:
                        rows[i][col] += step
                        rows[j][col] -= step
                    profiles[i] = tuple(x + y for x, y in zip(a, diff))
                    profiles[j] = tuple(x - y for x, y in zip(b, diff))
                    changed = True
                elif move:
                    give, take, delta, amount = move
                    rows[i][give] -= amount
                    rows[i][take] += amount
                    rows[j][give] += amount
                    rows[j][take] -= amount
                    profiles[i] = tuple(x + amount * y for x, y in zip(a, delta))
                    profiles[j] = tuple(x - amount * y for x, y in zip(b, delta))
                    changed = True
            if not changed:
                break
        return Counter(tuple(row[:-1]) for row in rows)


def shortlist(entries, reverse):
    entries = sorted(entries, reverse=reverse)
    if len(entries) <= 8:
        return entries
    return entries[:4] + [entries[len(entries) * j // 5] for j in (1, 2, 3, 4)]


def line(a, b, delta, cap):
    """Minimize a convex piecewise-linear sum on the integer segment [1,cap]."""

    def price(t):
        return max(x + t * d for x, d in zip(a, delta)) + max(x - t * d for x, d in zip(b, delta))

    first = price(1)
    if cap == 1 or first >= max(a) + max(b):
        return first, 1
    lo, hi = 1, 2
    # The first worsening step brackets the best integer. Exponential
    # growth avoids a full bit-length search for small transfers.
    while hi < cap and price(hi) < price(hi - 1):
        lo, hi = hi, min(cap, 2 * hi)
    while lo < hi:
        m = (lo + hi) // 2
        if price(m) <= price(m + 1):
            hi = m
        else:
            lo = m + 1
    return price(lo), lo


def folded(model):
    """A compressed counterpart of the snake order in software/assign.py.

    Fold only the residual counts, in real-coordinate order. A column
    straddling a turn can be repeated. Drop this seed if that violates
    the requested radius.
    """
    k = model.k
    rows = [[n // k for n in model.m] for _ in range(k)]
    j = 0
    for i in sorted(range(model.s), key=model.z.__getitem__):
        for _ in range(model.m[i] % k):
            pos = j % k
            row = rows[k - 1 - pos if j // k % 2 else pos]
            row[i] += 1
            if row[i] > model.box[i][1]:
                return None
            j += 1
    return Counter(map(tuple, rows))


def reflected(model):
    """Keep complete reflection pairs together when capacity allows it."""
    from mirrors import pairs

    groups = pairs(model)
    if groups is None or sum(model.m) > 2 * (model.q // 2) * model.k:
        return None
    totals = [model.m[i] for i, j in groups]
    out = Counter()
    for part, n in cyclic(totals, model.k, range(len(groups))).items():
        row = [0] * model.s
        for (i, j), c in zip(groups, part, strict=True):
            row[i] = row[j] = c
        out[tuple(row)] = n
    return out


def solve(data, pool, bits, previous=None, steps=None, save=None):
    """Resume from a verified stage. No sampled score becomes a certificate."""
    model = Model(data, pool, bits)
    oracle = Chord(model.z, sum(model.m), model.b)
    base = current = initial(model)
    norms = {}
    stage = 0
    if previous is not None:
        # factor.execute already checked the saved comparison and witnesses.
        stage = previous["stage"]
        current = model.check(previous["slots"])
        for u, point in zip(indices(model.m, base, current), previous["witnesses"], strict=True):
            norms[u] = oracle.row(u, witness=point)

    def enclose(plan, scores=None):
        for u in indices(model.m, base, plan):
            if u not in norms:
                norms[u] = oracle.row(u, hint=scores.position(u) if scores else None)

    def proof():
        return {
            "format": FORMAT,
            "bits": bits,
            "stage": stage,
            "slots": pack(current),
            "witnesses": [norms[u].at for u in indices(model.m, base, current)],
        }

    enclose(current)
    stop = STAGES if steps is None else min(stage + steps, STAGES)
    while stage < stop and model.q > 1 and not unit(model, current, norms):
        stage += 1
        trial = reflected(model)
        scores = None
        if trial is None:
            points = [norms[u].at for u in indices(model.m, base, current)]
            scores = Scores(model, oracle, points, stage)
            order = list(range(model.s))
            if stage == 1:
                order.sort(key=model.z.__getitem__)
            else:
                order.sort(key=lambda i: (scores.log[i][0] - scores.log[i][-1], model.z[i]))
            merged = scores.merge(order)
            snake = folded(model)
            proposals = [current, merged]
            if snake is not None:
                proposals.append(snake)
            seed = min(proposals, key=scores.value)
            trial = scores.improve(seed, 2 if stage == 1 else 4)
        # The sample may miss a narrow peak. Even an apparently superior
        # allocation is discarded unless the strict continuous test passes.
        model.check(pack(trial))
        enclose(trial, scores)
        if total(trial, norms)[1] < total(current, norms)[0]:
            current = trial
        if steps is not None and stage < stop and save is not None:
            save(proof())
    return proof()
