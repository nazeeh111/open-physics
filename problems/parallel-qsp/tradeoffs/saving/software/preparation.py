"""Independent finite probes for the prescribed size proof. Standard library only.
No asymptotic constant or existence argument is inferred from these examples.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import floor
from random import Random


def need(ok, *msg):
    if not ok:
        raise ArithmeticError(msg)


def monomials(j):
    return [(a, b) for a in range(j + 1) for b in range(j + 1 - a)]


def dependency(columns):
    # Return one exact null vector by processing the columns in order.
    echelon = {}
    for i, col in enumerate(columns):
        vec = list(map(Q, col))
        coef = [Q(k == i) for k in range(len(columns))]
        for t in range(len(col)):
            if not vec[t]:
                continue
            if t in echelon:
                v, a = echelon[t]
                c = vec[t]
                vec = [x - c * y for x, y in zip(vec, v, strict=True)]
                coef = [x - c * y for x, y in zip(coef, a, strict=True)]
            else:
                q = vec[t]
                echelon[t] = ([x / q for x in vec], [x / q for x in coef])
                break
        else:
            return coef
    raise ArithmeticError("no dependency")


def groups_demo(pairs):
    rng = Random(174 + int(pairs))
    tick = 2**18
    labels = []
    pts = []
    leaves = {}
    for a in range(4):
        xx, yy = a * (tick // 2), tick + tick // 4
        groups = []
        populations = [2] * 13 if pairs else [2, 3, 4, 6, 8]
        for m in populations:
            block = []
            for _ in range(m):
                block.append(len(labels))
                labels.append(Q(rng.randint(1, 100), 101))
                pts.append((xx + rng.randrange(10, 19), yy + rng.randrange(10, 19)))
            if pairs:
                labels[block[1]] = 1 - labels[block[0]]
            groups.append(block)
        leaves[a] = groups
    labels[0] = Q(1, 10**97 + 39)
    if pairs:
        labels[1] = 1 - labels[0]
    p = labels.copy()

    def movable(gs):
        return [[i for i in group if 0 < p[i] < 1] for group in gs]

    def summary(gs, lbs, d):
        return [
            sum(lbs[i] * pts[i][0] ** a * pts[i][1] ** b for group in gs for i in group)
            for a, b in monomials(d)
        ]

    logs = []

    def release(gs, d):
        degree = monomials(d)
        while True:
            free = movable(gs)
            arcs = [(row[0], e) for row in free for e in row[1:]]
            if len(arcs) <= len(degree):
                break
            matrix = [
                [
                    pts[u][0] ** a * pts[u][1] ** b - pts[v][0] ** a * pts[v][1] ** b
                    for a, b in degree
                ]
                for u, v in arcs
            ]
            coeff = dependency(matrix)
            direction = [Q(0)] * len(p)
            for t, (u, v) in zip(coeff, arcs, strict=True):
                direction[u] += t
                direction[v] -= t
            step = min(
                ((1 - p[i]) if z > 0 else -p[i]) / z for i, z in enumerate(direction) if z
            )
            need(step > 0)
            for i, z in enumerate(direction):
                p[i] += step * z
            need(all(0 <= x <= 1 for x in p))
        need(summary(gs, p, d) == summary(gs, labels, d))
        changes = [i for group in free if len(group) >= 2 for i in group]
        need(len(changes) <= 2 * len(degree))
        logs.append(([i for group in gs for i in group], len(degree), p.copy()))

    for gs in leaves.values():
        # Redundant degrees above 4 have more constraints than the dimension here.
        for d in (4, 3, 2):
            release(gs, d)
    for keys in ((0, 1), (2, 3), (0, 1, 2, 3)):
        release([g for key in keys for g in leaves[key]], 2)
    for gs in leaves.values():
        for group in gs:
            left = [j for j in group if 0 < p[j] < 1]
            s = sum((p[j] for j in left), Q(0))
            for j in left:
                p[j] = min(Q(1), s)
                s -= p[j]
            need(sum(p[j] for j in group) == sum(labels[j] for j in group))
            need(sum(0 < p[j] < 1 for j in group) <= 1 - int(pairs))
    for subset, m, before in logs:
        need(sum(p[j] != before[j] for j in subset) <= 2 * m)
    with localcontext() as ctx:
        ctx.prec = 70
        worst = Decimal(0)
        # Diagnostic only. No grid stands in for a continuous bound.
        for j in range(-12, 13):
            val = Decimal(0)
            for (a, b), u, v in zip(pts, p, labels, strict=True):
                rad2 = (
                    (Decimal(a) / tick - Decimal(j) / 12) ** 2
                    + (Decimal(b) / tick) ** 2
                    + Decimal("0.25")
                )
                difference = u - v
                val += Decimal(difference.numerator) / difference.denominator * rad2.ln() / 2
            worst = max(worst, abs(val))
        print(
            "pair groups" if pairs else "mixed groups",
            "labels",
            len(p),
            "stages",
            len(logs),
            "sampled maximum",
            f"{worst:.8g}",
        )


def allocations():
    rng = Random(98174)
    count = 0
    M = 240
    # All copies in this finite accounting test are indexed explicitly,
    # except a final block of identical labels aggregated exactly.
    for n in (3000, 3001, 9003, 10**40 + 7):
        for h in sorted({(n + 2) // 3, (n + 2) // 3 + 1, n // 2, 2 * n // 3 - 1, 2 * n // 3}):
            for _ in range(12):
                p = Q(h, n)
                active_head = floor(M * p)
                targets = [M * p - active_head] * 3
                active = 3 * active_head
                index = 0
                # Three physical groups (the third is the reference), each
                # with one ordinary copy. One cell per contact is redirected.
                for contact in range(2):
                    for site in range(17):
                        if site == contact:
                            continue
                        for _ in (1, 1, -1):
                            targets.append(3 * p - 1)
                            active += 1
                            index += 3
                # Add groups of original target p. Their multiplicities,
                # one potentially huge, stand for short coincident lists.
                extra = n - 3 * M - index
                sizes = [5, 17, 23, 27, 55, 133]
                sizes.append(extra - sum(sizes))
                need(min(sizes) > 0)
                need(active + sum(targets) + sum(sizes) * p == h)
                # Stage 1/2 surrogate: fold one sum of fractions per group
                # into an integral part and at most one residual.
                totals = [sum(targets[j : j + 11]) for j in range(0, len(targets), 11)]
                totals.extend(v * p for v in sizes)
                fixed = sum(floor(x) for x in totals)
                residual = [x - floor(x) for x in totals if x != floor(x)]
                need(active + fixed + sum(residual) == h)
                # Attach at most two residuals per owner.
                b = [Q(0), Q(0)]
                attached = 0
                for i in range(min(4, len(residual))):
                    s = residual.pop()
                    t = rng.randrange(2)
                    attached += t
                    b[i % 2] += 2 * (t - s)
                base = [rng.randrange(2) for _ in residual]
                base_charge = sum(2 * (t - x) for t, x in zip(base, residual, strict=True))
                need((base_charge + sum(b)) % 2 == 0)
                # Raw contact values with a class total in the aggregate residue.
                residues = b + [Q(0), Q(0)]
                offsets = [Q(rng.randint(-3, 3), 3) for _ in range(3)]
                offsets.append(-sum(offsets))
                raw = [
                    r + off + 2 * rng.randint(-2, 2)
                    for r, off in zip(residues, offsets, strict=True)
                ]
                rounded = []
                prefix = Q(0)
                for r, L in zip(residues, raw, strict=True):
                    new = prefix + r - L
                    new -= 2 * round(new / 2)
                    rounded.append(L + new - prefix)
                    prefix = new
                need(prefix == 0 and sum(raw) == sum(rounded))
                need(all((a - bb) % 2 == 0 for a, bb in zip(rounded, residues, strict=True)))
                owners = rounded[:2]
                cell_ones = 0
                for j, L in enumerate(rounded[2:]):
                    need(L % 2 == 0 and abs(L) < 17)
                    old = 0
                    for t in range(17):
                        cur = 2 * round((t + 1) * L / 34)
                        step = cur - old
                        old = cur
                        need(step in (-2, 0, 2))
                        if j == t:
                            owners[1 - j] += step
                        else:
                            ones = sum(1 + (step // 2) * sig for sig in (1, 1, -1))
                            need(2 * (ones - 3) == step)
                            cell_ones += ones
                    need(old == L)
                ref = -(base_charge + sum(rounded))
                need(ref % 2 == 0)
                supply = [a - bb for a, bb in zip(owners, b, strict=True)] + [ref]
                given = [active_head + d / 2 for d in supply]
                need(all(x.denominator == 1 and 0 <= x <= M - 1 for x in given))
                need(sum(given) + cell_ones + fixed + attached + sum(base) == h)
                count += 1
    print("exact split-accounting cases", count)


def trees():
    for k in range(2, 513):
        sizes = [k]
        acc = 1
        nodes = 0
        while sizes:
            j = sizes.pop()
            if j == 1:
                continue
            acc *= j
            nodes += 1
            x = j // 2
            y = j - x
            need(j <= 3 * x and 3 * y <= 2 * j)
            sizes.extend((x, y))
        need(nodes == k - 1 and acc <= 2 ** (4 * k))
    print("binary tree size and product bounds", 511)


if __name__ == "__main__":
    groups_demo(False)
    groups_demo(True)
    allocations()
    trees()
