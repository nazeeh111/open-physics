"""Construct a balanced allocation by sorting endpoint distance ratios."""
import argparse
from heapq import heapify, heappop, heappush
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path

from cutoff import threshold
from packet_io import digest, encode, problem, read, require


def cyclic(k, sites):
    """Deal root occurrences to packets in input order, without expansion."""
    rows = [[0]*len(sites) for _ in range(k)]
    index = 0
    for i, (_, _, count) in enumerate(sites):
        whole, spare = divmod(count, k)
        for j in range(k):
            rows[(index+j) % k][i] = whole+(j < spare)
        index = (index+spare) % k
    return rows


def regular_column(t2, sign, beta, n):
    """Integer-scaled (1, positive vote, negative vote, beta)."""
    depth = 3*(n.bit_length()+1)
    scale = 1 << (n.bit_length()+3)
    u = 1-t2
    # Directed Horner rounding loses less than four ticks before halving.
    value = 0
    for j in range(depth, 0, -1):
        value = u.numerator*(value*j+scale)//(u.denominator*j)
    tick = value//2
    den = lcm(scale, beta.denominator)
    loss = tick*(den//scale)
    return (den, loss if sign > 0 else 0, loss if sign < 0 else 0, int(den*beta))


def direction(block):
    """Find a primitive dependence on five original columns by integer elimination."""
    basis = []
    for i, column in enumerate(block):
        v = list(column)+[int(i == j) for j in range(5)]
        for pivot, u in basis:
            if v[pivot]:
                a, b = u[pivot], v[pivot]
                v = [a*x-b*y for x, y in zip(v, u)]
                common = gcd(*v)
                v = [x//common for x in v]
        if not any(v[:4]):
            step = [x[0]*c for x, c in zip(block, v[4:])]
            factor = gcd(*step)
            if next(c for c in step if c) < 0:
                factor = -factor
            step = [c//factor for c in step]
            require(min(step) < 0 < max(step) and sum(step) == 0, "invalid dependence")
            return step
        basis.append((next(j for j in range(4) if v[j]), v))
    raise ArithmeticError("five independent columns in dimension four")


def split(pool, need, columns, stats):
    """Keep need roots, preserving moments until the last four fractions."""
    mass = sum(pool.values())
    require(0 < need < mass and 9*max(need, mass-need) <= 8*mass, "bad child size")
    # Equal occurrences can be moved in pairs to their bounds. Each site
    # therefore starts with at most one residual fractional occurrence.
    den, live, left = mass, [], {}
    for i, count in pool.items():
        whole, fraction = divmod(count*need, mass)
        left[i] = whole
        if not fraction:
            continue
        live.append((i, fraction*(den//mass)))
        if len(live) < 5:
            continue
        cols = [columns[j] for j, _ in live]
        move = direction(cols)
        ratio = min(Q(den-x if t > 0 else x, abs(t))
                    for (_, x), t in zip(live, move) if t)
        num, mul = ratio.as_integer_ratio()
        den *= mul
        updated = []
        for (j, x), t in zip(live, move):
            y = x*mul+num*t
            require(0 <= y <= den, "infeasible pivot")
            if y == den:
                left[j] += 1
            elif y:
                updated.append((j, y))
        require(len(updated) <= 4, "no blocking occurrence")
        stats["moves"] += 1
        stats["bits"] = max(stats["bits"], den.bit_length())
        # Retain a multiple of mass for the next untouched occurrence.
        common = gcd(den//mass, *(v for _, v in updated))
        den //= common
        live = [(j, v//common) for j, v in updated]
    take = need-sum(left.values())
    require(sum(x for _, x in live) == take*den, "cardinality drift")
    for i, _ in sorted(live, key=lambda pair: (-pair[1], pair[0]))[:take]:
        left[i] += 1
    return ({i: c for i, c in left.items() if c},
            {i: c-left[i] for i, c in pool.items() if c != left[i]})


def fill_regular(packet_ids, pool, slots, columns, rows, stats):
    if len(packet_ids) == 1:
        j, = packet_ids
        require(sum(pool.values()) == slots[j], "slot count mismatch")
        for i, count in pool.items():
            rows[j][i] += count
        return
    half = len(packet_ids)//2
    a, b = packet_ids[:half], packet_ids[half:]
    x, y = split(pool, sum(slots[j] for j in a), columns, stats)
    fill_regular(a, x, slots, columns, rows, stats)
    fill_regular(b, y, slots, columns, rows, stats)


def deal(k, sites, segments, stats):
    """Match each increasing row to decreasing accumulated signed sums."""
    rows = [[0]*len(sites) for _ in range(k)]
    slots = [0]*k
    scores = [Q(1)]*k
    pending = []

    def place(batch):
        batch.sort()
        stats["cross"] |= batch[0][0] < 0 < batch[-1][0]
        for j, (sign, key, index) in zip(sorted(range(k), key=scores.__getitem__), batch):
            if sign:
                rows[j][index] += 1
                scores[j] *= abs(key)**sign
            elif index == -1:
                slots[j] += 1

    for sign, key, i, count in sorted(segments):
        item = (sign, key, i)
        if pending:
            take = min(k-len(pending), count)
            pending.extend([item]*take)
            count -= take
            if len(pending) == k:
                place(pending)
                pending = []
        # An entire identical row adds a common factor to all comparison scores.
        run, rem = divmod(count, k)
        if run:
            for j in range(k):
                if sign:
                    rows[j][i] += run
                else:
                    slots[j] += run
        pending.extend([item]*rem)
    if pending:
        place(pending+[(0, Q(0), -2)]*(k-len(pending)))
    return rows, slots, scores


def rank_regular(rows, regular, slots, weights):
    """Order by decay. Oppose each full row to earlier votes of its sign."""
    k = len(rows)
    tail = []
    load = [Q(0)]*k
    for side in (-1, 1):
        indices = [i for i in regular if (weights[i][1] or -1) == side]
        run = max(0, sum(regular[i] for i in indices)//k-4)
        remaining = k*run
        slots = [v-run for v in slots]
        score = [Q(1)]*k
        batch = []

        def issue():
            batch.sort(key=lambda i: (-weights[i][0], i))
            for j, i in zip(sorted(range(k), key=score.__getitem__), batch, strict=True):
                rows[j][i] += 1
                score[j] *= weights[i][0]
                load[j] += weights[i][2]
            batch.clear()

        for i in sorted(indices, key=lambda x: (-weights[x][2], x)):
            count = min(remaining, regular[i])
            remaining -= count
            tail.extend([i]*(regular[i]-count))
            if batch:
                take = min(k-len(batch), count)
                batch.extend([i]*take)
                count -= take
                if len(batch) == k:
                    issue()
            full, extra = divmod(count, k)
            if full:
                for j in range(k):
                    rows[j][i] += full
                # The complete identical rows shift every score and load equally.
            batch.extend([i]*extra)
        require(not batch and not remaining, "bad complete row")
    require(sum(slots) == len(tail) and min(slots) >= 0 and max(slots) <= 13,
            "bad reserved count")
    # The proof allows any fill. Greedily level the residual decay.
    open_rows = [(load[j], j) for j in range(k) if slots[j]]
    heapify(open_rows)
    for i in sorted(tail, key=lambda x: (-weights[x][2], x)):
        _, j = heappop(open_rows)
        rows[j][i] += 1
        load[j] += weights[i][2]
        slots[j] -= 1
        if slots[j]:
            heappush(open_rows, (load[j], j))
    require(not open_rows, "unfilled row")
    return len(tail)


def cycle(k, n, sites, weights):
    """One sorted cyclic deal works for every clipped loss at the same time."""
    regular = {i: sites[i][2] for i, (t2, _, _) in enumerate(weights) if 4*t2 >= 1}
    restart = sum(regular.values()) >= 3*k
    rows = [[0]*len(sites) for _ in range(k)]
    cursor = 0
    for side in (-1, 1):
        if restart:
            cursor = 0
        order = [i for i, (t2, sign, _) in enumerate(weights) if sign == side and 4*t2 < 1]
        for i in sorted(order, key=lambda i: (weights[i][0], i)):
            full, rem = divmod(sites[i][2], k)
            for j in range(k):
                rows[(cursor+j) % k][i] = full+int(j < rem)
            cursor = (cursor+rem) % k
    slots = [n//k+int(j < n % k)-sum(row) for j, row in enumerate(rows)]
    require(min(slots) >= 0, "cyclic capacity")
    tail = rank_regular(rows, regular, slots, weights)
    return rows, {"cut": -2, "path": "restart" if restart else "through", "tail": tail}


def allocate(data, aligned=True, fixed=False, pivots=False, adaptive=False):
    k, n, sites = problem(data)
    weights = []
    for x, h, count in sites:
        u, v = (x+1)**2+h, (x-1)**2+h
        t2 = min(u, v)/max(u, v)
        weights.append((t2, (u < v)-(v < u), 1-t2+4/max(u, v)))
    if aligned and not (fixed or pivots or adaptive):
        return cycle(k, n, sites, weights)
    total = sum(c*beta for (_, _, c), (_, _, beta) in zip(sites, weights))
    cut = -1 if fixed else threshold(total, k, weights, sites)
    stats = {"moves": 0, "bits": 0, "cross": False, "path": "small", "cut": cut, "tail": 0}
    if cut <= 0 and total <= 64*k:
        return cyclic(k, sites), stats

    cutoff = Q(1, 1 << (2*cut)) if cut > 0 else (k/total)**2
    regular, segments = {}, []
    for i, ((_, _, count), (t2, sign, _)) in enumerate(zip(sites, weights)):
        if 4*t2 >= 1:
            regular[i] = count
        else:
            key = max(cutoff, t2)
            segments.append((sign, -sign*key, i, count))
    nr = sum(regular.values())
    use_alignment = aligned and nr >= 3*k
    if use_alignment:
        rows = [[0]*len(sites) for _ in range(k)]
        for side in (-1, 1):
            batch = [(1, -abs(key), i, count) for sign, key, i, count in segments if sign == side]
            group, _, scores = deal(k, sites, batch, stats)
            for j, index in enumerate(sorted(range(k), key=scores.__getitem__)):
                rows[j] = [old+new for old, new in zip(rows[j], group[index])]
        slots = [n//k+int(j < n % k)-sum(row) for j, row in enumerate(rows)]
    else:
        if nr:
            segments.append((0, Q(0), -1, nr))
        rows, slots, _ = deal(k, sites, segments, stats)
    require(min(slots) >= 0, "packet capacity")
    require(sum(slots) == nr, "regular pool mismatch")
    if not pivots:
        stats["path"] = "aligned-rows" if use_alignment else "rows"
        stats["tail"] = rank_regular(rows, regular, slots, weights)
    elif nr < 8*k:
        stats["path"] = "aligned-short" if use_alignment else "short"
        j = 0
        for i, count in regular.items():
            while count:
                while not slots[j]:
                    j += 1
                take = min(slots[j], count)
                rows[j][i] += take
                count -= take
                slots[j] -= take
    else:
        stats["path"] = "aligned-split" if use_alignment else "split"
        columns = {i: regular_column(*weights[i], n) for i in regular}
        fill_regular(list(range(k)), regular, slots, columns, rows, stats)
    return rows, stats


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("case")
    args.add_argument("output")
    args.add_argument("--bits", type=int, default=20)
    args.add_argument("--assignment-only", action="store_true")
    args.add_argument("--signed", action="store_true", help="always use the one-list baseline")
    extra = args.add_mutually_exclusive_group()
    extra.add_argument("--fixed", action="store_true", help="use the original cutoff k/Y")
    extra.add_argument("--adaptive", action="store_true", help="use clipped dyadic balancing")
    args.add_argument("--pivots", action="store_true", help="regular four-coordinate comparison")
    opt = args.parse_args()
    data = read(opt.case)
    rows, stats = allocate(data, not opt.signed, opt.fixed, opt.pivots, opt.adaptive)
    if opt.assignment_only:
        proof = {"input": digest(data), "rows": rows, "aligned": not opt.signed,
                 "cut": stats["cut"], "pivots": opt.pivots}
    else:
        from certify import certify
        proof = certify(data, rows, opt.bits, not opt.signed, stats["cut"], opt.pivots)
    payload = encode(proof)+"\n"
    summary = encode(stats)
    with Path(opt.output).open("x", encoding="utf-8") as f:
        f.write(payload)
    print(summary)


if __name__ == "__main__":
    main()
