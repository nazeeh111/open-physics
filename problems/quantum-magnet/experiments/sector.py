"""Exact finite checks for the four-dimensional rare-sector example.

Run ./run experiments/sector.py to recheck. Only --record replaces runs/sector.json.
All energies in the numerical tests are multiples of log(2).
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
import hashlib
from itertools import combinations, permutations, product
import json
from math import comb, factorial
from pathlib import Path


HERE = Path(__file__).resolve()
ROOT = HERE.parents[1]
Q_SITE = 2**15
B, G, J = 1, 4, 12


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def indices(word):
    while word:
        bit = word & -word
        yield bit.bit_length()-1
        word ^= bit


def apply(columns, word):
    out = 0
    for j in indices(word):
        out ^= columns[j]
    return out


def transpose(columns, nrows):
    rows = [0]*nrows
    for j, word in enumerate(columns):
        for i in indices(word):
            rows[i] |= 1 << j
    return rows


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            i = x.bit_length()-1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def grid(side):
    """Undirected torus bonds. Third entry records the seam crossed."""
    for y in range(side):
        for x in range(side):
            yield side*y+x, side*y+(x+1) % side, int(x == side-1)
            yield side*y+x, side*((y+1) % side)+x, 2*int(y == side-1)


def perimeter(side, mask):
    return sum(((mask >> i) ^ (mask >> j)) & 1 for i, j, _ in grid(side))


def surface_checks(side):
    """Build the cellular maps with four independent coordinates."""
    axes = range(4)
    faces = list(combinations(axes, 2))
    roots = list(product(range(side), repeat=4))
    cells = {k: {(r, a): i for i, (r, a) in
                 enumerate(product(roots, combinations(axes, k)))}
             for k in (1, 2, 3)}

    def boundary(k):
        out = []
        for r, a in cells[k]:
            col = 0
            for j in a:
                facet = tuple(x for x in a if x != j)
                shifted = list(r)
                shifted[j] = (shifted[j]+1) % side
                for v in (r, tuple(shifted)):
                    col ^= 1 << cells[k-1][v, facet]
            out.append(col)
        return out

    d2, d3 = boundary(2), boundary(3)
    n = len(cells[2])
    xcols = transpose(d3, n)
    zcols = d2
    r2, r3 = rank(d2), rank(d3)
    require(all(not apply(d2, col) for col in d3), "noncommuting checks")
    require(n-r2-r3 == 6 and r2 == r3, "homology count")
    membranes = [[], []]
    shifts = [[], []]
    plane_maps = []
    num, max_cut = 0, 0
    for dual, cols in enumerate((zcols, xcols)):
        for a in faces:
            rest = tuple(x for x in axes if x not in a)
            coords = rest+a if dual else a+rest
            family = []
            for fixed in product(range(side), repeat=2):
                mask, plane, syndrome = 0, [], 0
                for p in range(side**2):
                    root = [0]*4
                    for axis, value in zip(coords, (p%side, p//side, *fixed), strict=True):
                        root[axis] = value
                    j = cells[2][tuple(root), a]
                    mask |= 1 << j
                    plane.append(cols[j])
                    syndrome ^= cols[j]
                    cut = perimeter(side, (1 << (p+1))-1)
                    require(syndrome.bit_count() == cut, "wrong prefix perimeter")
                    max_cut = max(max_cut, cut)
                require(not syndrome, "open membrane")
                family.append(mask)
                membranes[dual].append((a, mask))
                if side == 3:
                    for subset in range(1 << 9):
                        cut = apply(plane, subset).bit_count()
                        require(cut == perimeters3[subset], "wrong membrane energy")
                        num += 1
                    if a == (0, 1) and fixed == (0, 0):
                        plane_maps.append(plane)
            shifts[dual].extend(g ^ family[0] for g in family[1:])

    require(max_cut == 2*side+2, "prefix energy bound")
    require(rank(d3 + shifts[0]) == r3, "logical Z translation")
    require(rank(transpose(d2, n // 6 * 4) + shifts[1]) == r2,
            "logical X translation")
    for a, z in membranes[0]:
        for c, x in membranes[1]:
            require((z & x).bit_count() == int(a == c), "intersection pairing")

    def local(cols):
        """One-root error columns ordered by the six orientations."""
        return [[apply(cols[6*i:6*i+6], mask) for mask in range(64)]
                for i in range(len(roots))]

    z_local, x_local = local(zcols), local(xcols)
    for table in (z_local, x_local):
        require(len({s for row in table for s in row}) == 1 + 63*len(roots),
                "single-root syndrome collision")
    record = dict(side=side, plaquettes=n, rank_d2=r2, rank_d3=r3,
                  encoded_qubits=n-r2-r3, max_prefix_cut=max_cut,
                  intersection_pairs=len(membranes[0])*len(membranes[1]),
                  all_subset_cut_checks=num, one_root_words=4095*len(roots)+1)
    return record, plane_maps, z_local[0], x_local[0]


perimeters3 = [perimeter(3, mask) for mask in range(512)]


def rate(gap):
    return 1/(1+Q(2)**gap)


def convolve(a, b):
    out = Counter()
    for e, n in a.items():
        for f, m in b.items():
            out[e+f] += n*m
    return out


def first_jump(z, x):
    """All 4^15 one-site Pauli attempts at a homogeneous zero-syndrome label."""
    # z and auxiliary x change edge signs. Data x changes cube signs.
    # Diagonal decorations on the three classical bits and six auxiliary
    # qubits do not affect the energy. All four adjacent color bonds are
    # broken by a control flip or a change from a constant pi-fixed color.
    def by_syndrome(plus):
        hist = Counter()
        for flip in (0, 1):
            for sd in z:
                for sa in z:
                    if not plus:
                        data, aux = sa, sd
                    else:
                        data, aux = sd, sa
                    charged = data if not flip else (data & ~15) | (aux & 15)
                    for dual in x:
                        energy = 2*B*(charged.bit_count()+dual.bit_count()) + 16*J*flip
                        hist[energy+4*G*flip] += 512
                        hist[energy+4*G] += 3*512
        return hist

    # Separate count on the complete graph of four axes. A selected face
    # touches its two rooted edge directions and two distinct unrooted edges.
    # The analogous cube formula uses opposite edges of the complete graph.
    orientations = list(combinations(range(4), 2))
    degrees, unrooted, full = Counter(), Counter(), Counter()
    for mask in range(64):
        odd = 0
        for k in indices(mask):
            i, j = orientations[k]
            odd ^= (1 << i) | (1 << j)
        a, b = 2*B*odd.bit_count(), 4*B*mask.bit_count()
        degrees[a] += 1
        unrooted[b] += 1
        full[a+b] += 1
    same = convolve(full, full)
    flip = convolve(convolve(unrooted, degrees), full)
    hist = Counter()
    for gap, n in same.items():
        hist[gap] += n*64*512
        hist[gap+4*G] += n*64*3*512
    for gap, n in flip.items():
        hist[gap+16*J+4*G] += n*4*512
    require(hist == by_syndrome(True) == by_syndrome(False), "attempt histograms")
    require(sum(hist.values()) == Q_SITE**2 and hist[0] == Q_SITE,
            "missing single-site Paulis")
    for gap in hist:
        require(rate(gap) == Q(2)**(-gap)*rate(-gap), "detailed balance")
    intensity = sum(n*rate(g)/Q_SITE for g, n in hist.items())
    require(0 < intensity < Q_SITE, "total intensity bound")
    return dict(gap_in_log2_and_multiplicity=[list(item) for item in sorted(hist.items())],
                basis_elements=sum(hist.values()), diagonal_decorations=512,
                jump_intensity_scaled_by_billion_floor=int(intensity*10**9))


def histories(plane_maps):
    """Complementary paths on a chosen pair of logical membranes."""
    def table(b):
        w = [Q(1)]
        for mask in range(1, 512):
            v = Q()
            for p in indices(mask):
                prev = mask ^ (1 << p)
                gap = 2*b*(perimeters3[mask]-perimeters3[prev])
                v += w[prev]*rate(gap)
            w.append(v / mask.bit_count())
        return w

    def ordered_paths(plane, mask):
        total, count = Q(), 0
        for path in permutations(indices(mask)):
            syndrome, prob = 0, Q(1)
            for i in path:
                nxt = syndrome ^ plane[i]
                prob *= rate(2*B*(nxt.bit_count()-syndrome.bit_count()))
                syndrome = nxt
            count += 1
            total += prob
        require(count == factorial(mask.bit_count()), "path count")
        return total/count, count

    active, idle = table(B), table(0)
    require(idle == [Q(1, 2**m.bit_count()) for m in range(512)], "free path weights")
    masks = [m for m in range(512) if m.bit_count() == 5]
    checks = 0
    require(len(plane_maps) == 2, "X and Z path inputs")
    for plane in plane_maps:
        for m in masks:
            require(apply(plane, m) == apply(plane, 511 ^ m), "complement syndromes")
            for p in (m, 511 ^ m):
                u, count = ordered_paths(plane, p)
                require(u == active[p], "direct trajectory weight disagrees")
                checks += count
    ca, cf = sum(active[m] for m in masks), sum(idle[m] for m in masks)
    require(0 < ca < cf == Q(63, 16), "activation comparison")
    threshold = min(min(arr[511 ^ m]/arr[m] for m in masks) for arr in (active, idle))
    return dict(order=5, complementary_pairs_per_membrane=len(masks),
                permutations_checked=checks, time_unit=64,
                active_membrane=str(ca), inactive_membrane=str(cf),
                positive_controller_lower_coefficient=str(2*ca),
                negative_controller_lower_coefficient=str(ca+cf),
                maximum_scaled_time_before_minimum_switch=str(threshold))


def paired_commutators():
    """Forward and reverse jumps on an eight-level test with coincident gaps."""
    energies = (0, 8, 3, 2, 1, 9, 4, 4)
    gaps = [energies[i^1]-e for i, e in enumerate(energies)]
    rates = {x: rate(x) for x in gaps}
    largest = Q()
    count = 0
    for i, j, sign in product(range(8), range(8), (-1, 0, 1)):
        # Test E_ij + sign P E_ij P, retaining coherences across unequal gaps.
        u = [[0]*8 for _ in range(8)]
        u[i][j], u[i^1][j^1] = 1, sign
        lhs, rhs = Q(), Q()
        for col, gap in enumerate(gaps):
            wt = Q(2)**(-energies[col])
            for row in range(8):
                a, c = u[row^1][col], u[row][col^1]
                if a or c:
                    lhs += wt*rates[gap]*(a-c)**2
                    for x, gamma in rates.items():
                        rhs += wt*gamma*(a*(gaps[row^1] == x)-c*(gap == x))**2
        require(lhs <= 4*rhs, "resolved commutator comparison")
        if rhs:
            largest = max(largest, lhs/rhs)
        count += 1
    require(largest > 1, "cross-gap test inactive")
    return dict(energies=list(energies), matrix_tests=count, maximum_ratio=str(largest))


def projected_geometry():
    """Projection through an arbitrary hidden region in a two-by-two-by-two-by-two box."""
    roots = list(product(range(2), repeat=4))
    size = 1 << 16
    minima = []
    for i, j in combinations(range(4), 2):
        for k in range(4):
            if k in (i, j):
                continue
            # Cut bonds along direction k in the periodic side-three torus.
            # The transverse lines through 0 and 1 always meet the omitted layer 2.
            projected, lines = [0]*size, [0]*size
            for m in range(1, size):
                v = (m & -m).bit_length()-1
                prev = m ^ (1 << v)
                point = roots[v]
                projected[m] = projected[prev] | (1 << (2*point[i]+point[j]))
                lines[m] = lines[prev] | (1 << (v & ~(1 << (3-k))))
                require(lines[m].bit_count() >= projected[m].bit_count(),
                        "projected hidden edges overcharge transverse lines")
    for side in (3, 4, 5):
        # Exact minimum boundary by area via a row transfer recurrence.
        d = side**2
        rows = range(1 << side)
        h = [sum(((w >> i) ^ (w >> ((i+1) % side))) & 1 for i in range(side))
             for w in rows]
        minimum = [2*d]*(d+1)
        for start in rows:
            state = {(start, start.bit_count()): h[start]}
            for _ in range(side-1):
                nxt = {}
                for (u, area), p in state.items():
                    for v in rows:
                        key = v, area+v.bit_count()
                        nxt[key] = min(nxt.get(key, 2*d), p+h[v]+(u ^ v).bit_count())
                state = nxt
            for (last, area), p in state.items():
                minimum[area] = min(minimum[area], p+(last ^ start).bit_count())
        require(all(4*min(a, d-a) <= side*p for a, p in enumerate(minimum)),
                "projected area estimate")
        require(minimum[d//2] == 2*side + 2*(side % 2), "half-area parity cost")
        if side == 3:
            require(minimum == [min(x for m, x in enumerate(perimeters3)
                                    if m.bit_count() == a) for a in range(10)],
                    "transfer and direct boundary count differ")
        minima.append(dict(side=side, min_cut_by_area=minimum))
    return dict(hidden_region_tests=12*((1 << 16)-1), rows=minima)


def small_supports():
    """All allowed boundary supports of a small projected torus.

    A face mask with no boundary outside H is constant on each component
    of the face adjacency graph after the H bonds have been removed.
    """
    edges = list(grid(3))
    count, pairs, max_area = 0, 0, 0
    for allowed in range(1 << 18):
        if allowed.bit_count() > 7:
            continue
        groups = [1 << v for v in range(9)]
        for k, (i, j, _) in enumerate(edges):
            if not ((allowed >> k) & 1) and groups[i] != groups[j]:
                joined = groups[i] | groups[j]
                for v in indices(joined):
                    groups[v] = joined
        full = (1 << 9)-1
        masks = {0}
        for group in set(groups):
            masks |= {m | group for m in masks}
        smaller = {m if m.bit_count() < 5 else m ^ full for m in masks}
        require(all((a ^ b) in smaller for a in smaller for b in smaller),
                "smaller-area choices are not additive")
        max_area = max(max_area, max(m.bit_count() for m in smaller))
        count += 1
        pairs += len(smaller)**2
    require(count == sum(comb(18, k) for k in range(8)) and max_area == 3,
            "small boundary support enumeration")
    return dict(supports=count, addition_pairs=pairs, largest_small_area=max_area)


def winding(graph, mask):
    """Components labeled by the two winding parities of their cycles."""
    labels = list(range(9))
    parity = [0]*9
    cycles = [0]*9
    count = 9
    for e in indices(mask):
        i, j, seam = graph[e]
        h = seam
        while labels[i] != i:
            h ^= parity[i]
            i = labels[i]
        while labels[j] != j:
            h ^= parity[j]
            j = labels[j]
        if i == j:
            cycles[i] |= h
        else:
            labels[j] = i
            parity[j] = h
            cycles[i] |= cycles[j]
            cycles[j] = 0
            count -= 1
    return count, sum(p & 1 for p in cycles), any(cycles)


def colors():
    """Count twisted and ordinary monomials by two independent enumerations."""
    edges = list(grid(3))
    dual = []
    for y in range(3):
        for x in range(3):
            i = 3*y+x
            dual.append((3*((y-1) % 3)+x, i, 2*int(y == 0)))
            dual.append((3*y+(x-1) % 3, i, int(x == 0)))
    incident = sum(1 << k for k, (i, j, _) in enumerate(edges) if i == 0 or j == 0)
    full = (1 << 18)-1
    # Rows 0 and 1 have constant controls. Rows 2 and 3 isolate the origin.
    # Even rows have minus exterior. Odd rows have plus exterior.
    opened = [[0]*19 for _ in range(4)]
    direct = [[0]*19 for _ in range(4)]
    good, wcounts = 0, Counter()
    for mask in range(full+1):
        n, w, _ = winding(edges, mask)
        wcounts[w] += 1
        if not winding(dual, full ^ mask)[2]:
            require(w == 1, "winding lemma")
            good += 1
        k = mask.bit_count()
        for row in range(4 if mask & incident == 0 else 2):
            opened[row][k] += 2**(2*n-(row % 2)*w)

    swap = (1, 0, 2, 3)
    for word in product(range(4), repeat=9):
        ordinary = twisted = ordinary_outside = twisted_outside = 0
        for k, (i, j, _) in enumerate(edges):
            a = word[i] == word[j]
            b = (swap[word[i]] if k % 2 == 0 else word[i]) == word[j]
            ordinary += a
            twisted += b
            if i and j:
                ordinary_outside += a
                twisted_outside += b
        direct[0][ordinary] += 1
        direct[1][twisted] += 1
        direct[2][ordinary_outside] += 1
        direct[3][twisted_outside] += 1
    for row in range(4):
        lifted = [sum(comb(m, k)*direct[row][m] for m in range(k, 19))
                  for k in range(19)]
        require(lifted == opened[row], "color polynomial")
    require(max(wcounts) == 3 and sum(wcounts.values()) == 2**18, "winding histogram")
    require(direct[0][-1] == 4 and direct[1][-1] == 2, "homogeneous color degeneracy")
    totals = [sum(n*(2**G)**m for m, n in enumerate(row)) for row in direct]
    ratio = Q(totals[1], totals[0])
    require(Q(1, 2) < ratio < 1 and 0 < good < full, "controller selector")
    # On even rows the alternating permutation preserves every vertical
    # match and converts all ordinary horizontal matches to twisted ones.
    for r in product(range(4), repeat=4):
        s = [swap[v] if i % 2 else v for i, v in enumerate(r)]
        for i in range(4):
            j = (i+1) % 4
            require((r[i] == r[j]) == (swap[s[i]] == s[j]), "even row")
    return dict(side=3, words=4**9, open_sets=2**18, no_dual_winding=good,
                winding_count_histogram=[wcounts[k] for k in range(4)],
                match_histograms=direct,
                ordinary_and_twisted_Z=totals[:2], isolated_origin_Z=totals[2:],
                homogeneous_plane_ratio=str(ratio), homogeneous_4d_ratio=str(ratio**9),
                even_rows_checked=4**4)


def experiment():
    small, planes, z, x = surface_checks(3)
    even, _, _, _ = surface_checks(4)
    return dict(energy_unit="log(2)", b=B, g=G, J=J, q=Q_SITE,
                tori=[small, even], controller=colors(), first_jump=first_jump(z, x),
                paths=histories(planes), pairs=paired_commutators(),
                geometry=projected_geometry(), supports=small_supports())


def main(record):
    digest = hashlib.sha256(HERE.read_bytes()).hexdigest()
    data = dict(sources={HERE.name: digest}, **experiment())
    encoded = json.dumps(data, allow_nan=False, indent=2)+"\n"
    require(hashlib.sha256(HERE.read_bytes()).hexdigest() == digest,
            "script changed during run")
    target = ROOT / "runs" / "sector.json"
    if record:
        scratch = ROOT / "work" / "sector-test"
        scratch.mkdir(parents=True, exist_ok=True)
        path = scratch / "sector.new"
        path.write_text(encoded, encoding="utf8")
        path.replace(target)
    require(target.read_text(encoding="utf8") == encoded, "record differs")
    print("Recorded" if record else "Rechecked", "sector.json, script SHA-256", digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    main(parser.parse_args().record)
