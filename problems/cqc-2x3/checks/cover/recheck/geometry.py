"""Independent closed-domain audit, standard library only."""

if not __debug__:
    raise RuntimeError("Run these tests without Python optimization")

from ast import literal_eval
from collections import Counter
from functools import cache
from hashlib import sha256
import gzip, json, re
from pathlib import Path

root = Path(__file__).resolve().parent.parent
M = 10**8
L, R = M // 5, 1999 * M // 2000
assert 2000 * R == 1999 * M
precision = 10**30


def unique(values):
    values = list(values)
    out = dict(values)
    assert len(out) == len(values)
    return out


def read_data():
    manifest = unique(
        (f, h)
        for h, f in (
            r.split() for r in (root / "inputs.sha256").read_text().splitlines()
        )
    )

    def verified(name):
        s = (root / name.removeprefix("anc/")).read_bytes()
        assert sha256(s).hexdigest() == manifest[name]
        return s

    bounds, boxes, labels = {}, [], []
    for name in sorted(f for f in manifest if f.startswith("anc/grams/")):
        # Header only. Do not recompute a Gram test.
        verified(name)
        with gzip.open(root / name.removeprefix("anc/")) as fp:
            header = fp.read(4096).split(b',"center":', 1)[0]
        obj = json.loads(header + b"}", object_pairs_hook=unique)
        key = obj["id"]
        assert name == "anc/grams/" + key + ".gz" and key not in bounds
        d = obj["bounds"]
        assert len(d) == (3 if key[0] == "B" else 1) and all(
            type(v) == int and 0 <= v < M for v in d
        )
        if key.startswith("T"):
            assert obj["coefficients"][13] == obj["coefficients"][20] == 0
        bounds[key] = d
    assert len(bounds) == 77
    n_pivot, n_weight, used = 0, 0, set()
    groups = Counter()
    for name in sorted(f for f in manifest if f.startswith("anc/tiles/")):
        t = json.loads(gzip.decompress(verified(name)), object_pairs_hook=unique)
        kind, atoms = t["kind"], t["atoms"]
        assert kind in ("B", "U", "T") and Path(name).stem.startswith(kind)
        assert 0 < len(atoms) == len(set(atoms))
        assert all(uid.startswith(kind) and uid in bounds for uid in atoms)
        used.update(atoms)
        groups[kind] += 1
        n = len(atoms) * (2 if kind == "B" else 3)
        for j, (box, corners) in enumerate(t["rectangles"]):
            assert len(corners) == 4 and all(type(u) == int for u in box)
            a, b, c, d = box
            assert 0 <= a < b < M and L <= c < d <= R and b * b + d * d < M * M
            assert a > 0 or kind != "B"
            for v in corners:
                assert len(v) == n + dict(B=54, U=47, T=24)[kind]
                assert all(type(u) == int and abs(u) < 2**63 for u in v)
                if kind == "B":
                    assert min(v[:n]) >= 0
                    n_weight += n
                else:
                    for i in range(0, n, 3):
                        u, w, y = v[i : i + 3]
                        assert u >= 0 and y >= 0 and w * w <= u * y
                        n_weight += 1
            for uid in atoms:
                if kind == "B":
                    p, q, s = bounds[uid]
                    # Both directions use each pivot for both means.
                    for h in (p, q):
                        r, mod = divmod(M * h, M + s)
                        assert not a < r < b and not c < r < d
                        scale = (M + s) * (M - 50 if mod else M)
                        for sign in (1, -1):
                            assert scale * (M + sign * r) <= M**2 * (M + s + sign * h)
                        n_pivot += 2
                else:
                    (r,) = bounds[uid]
                    assert not c < r < d
                    n_pivot += 1
            boxes.append(tuple(box))
            labels.append((Path(name).stem, j + 1))
    count = Counter(x[0][0] for x in labels)
    assert used == set(bounds)
    assert len(boxes) == len(set(boxes)) == 1753
    assert groups == dict(B=11, U=11, T=4) and count == dict(B=992, U=481, T=280)
    print(
        "groups",
        groups,
        "boxes",
        count,
        "pivot checks",
        n_pivot,
        "corner weights/moments",
        n_weight,
    )
    print(
        "axis contacts",
        Counter(label[0][0] for label, t in zip(labels, boxes) if t[0] == 0),
    )
    print(
        "min squared radial slack *M^2",
        min(M * M - b * b - d * d for a, b, c, d in boxes),
    )
    return boxes, labels


def parse_lean():
    s = (root.parents[1] / "lean" / "CQC" / "CoverData.lean").read_text()

    def val(t):
        assert re.fullmatch(r"[\s\d,\[\]⟨⟩]+", t)
        return literal_eval(t.replace("⟨", "(").replace("⟩", ")"))

    groups = unique(
        (name, val(contents))
        for name, contents in re.findall(
            r"^def (group\d+) : List Slice := (\[.*?\])\n\n", s, re.M | re.S
        )
    )
    order = re.search(
        r"def strips : List Slice :=\s*(.*?)\n\ntheorem endpoints_checked", s, re.S
    )[1]
    assert list(groups) == re.split(r"\s*\+\+\s*", order.strip())
    assert len(groups) == 21
    assert f"check {R} {L} strips = true := by" in s
    strips = [row for name in groups for row in groups[name]]
    hints = val(
        re.search(
            r"def shifts : List Hint := (\[.*?\])\n\ntheorem corner_signs", s, re.S
        )[1]
    )
    print("Lean groups", len(groups), "strips", len(strips), "hints", len(hints))
    return strips, hints


def ceil(n, d):
    return -((-n) // d)


@cache
def H0(n, d):
    """Enclose H(sqrt(n/d)) directly using integer lower/upper powers."""
    assert 0 <= n < d
    m = precision
    pl = pu = m
    lo = hi = j = 0
    while True:
        lo += pl // (2 * j + 1)
        hi += ceil(pu, 2 * j + 1)
        pl = pl * n // d
        pu = ceil(pu * n, d)
        j += 1
        tail = ceil(pu * d, (2 * j + 1) * (d - n))
        if tail < 10**7:
            assert hi + tail - lo < 10**9
            return lo, hi + tail
        assert j < 200000


@cache
def delta(x, z):
    """10^30 times H(radius) minus secant, using only squared arguments."""
    t = M * M - x * z
    h, H = H0(x * x + z * z, M * M)
    # D = H((z-x)/(1-xz))/(1-xz), including x=z.
    d, D = H0(M * M * (z - x) ** 2, t * t)
    return h - ceil(D * M * M, t), H - d * M * M // t


def positive(points, desc):
    margin = [(delta(x, z), (x, z)) for x, z in set(points)]
    assert all(x > 0 and z > 0 and x * x + z * z < M * M for x, z in points)
    (lo, hi), p = min(margin)
    print(
        desc,
        len(points),
        "distinct",
        len(margin),
        "least scaled lower bound",
        lo,
        "at",
        p,
        "upper",
        hi,
    )
    assert lo > 0


def grid(cuts, boxes, coord):
    """Partition into singleton endpoints and the open intervals between."""
    ends = sorted(cuts | {a for b in boxes for a in b[coord : coord + 2]})
    cells = sorted([(x, x) for x in ends] + list(zip(ends, ends[1:])))
    return {
        cell: sum(
            1 << i
            for i, t in enumerate(boxes)
            if t[coord] <= cell[0] and cell[1] <= t[coord + 1]
        )
        for cell in cells
    }


def feasible(a, b, c, d):
    # x in {a} or (a,b), z in {c} or (c,d). Also x>0, x<=z, radius<1.
    if b == 0 or a > d or (a == d and (a != b or c != d)):
        return False
    return a * a + max(a, c) ** 2 < M * M


def audit_cartesian(X, Z):
    left = set()
    counts = Counter()
    shapes = Counter()
    for (a, b), mx in X.items():
        for (c, d), mz in Z.items():
            if not feasible(a, b, c, d):
                continue
            covered = (mx & mz) != 0
            counts["rectangle" if covered else "plane"] += 1
            shapes[(int(a == b) + int(c == d), covered)] += 1
            if not covered:
                left.add((a, max(a, c)))
    # Positivity propagates northeast. Test every minimal southwest limit.
    frontier = []
    for x, z in sorted(left):
        if not frontier or z < frontier[-1][1]:
            frontier.append((x, z))
    assert all(any(a <= x and c <= z for a, c in frontier) for x, z in left)
    print("Cartesian", len(X), len(Z), len(X) * len(Z), counts, shapes)
    print("distinct omitted lower corners", len(left))
    positive(frontier, "Pareto minima")
    return left, frontier


def audit_lean(boxes, X, Z, strips, hints):
    seen = Counter()
    corners = []
    nz = [(c, d) for c, d in Z if c < d]
    assert len(nz) == len(strips) == 250
    for (c, d), (a, b, e, chain) in zip(nz, strips):
        assert (c, d) == (a, b)
        last = 0
        for t in chain:
            l, r, u, v = t
            assert t in boxes and u <= a and b <= v and l <= last < r
            last = r
            seen[t] += 1
        assert last == e
        # The first empty x-cell in the open z-strip has lower limit e.
        first = next(i for i, m in X.items() if not m & Z[a, b])
        assert first[0] == e and first[1] > e
        if e < b:
            corners.append((e, a))
    assert len(corners) == len(hints) == 129 and set(boxes) == set(seen)
    for (x, z), (y, hx, hz, hr) in zip(corners, hints):
        assert 0 < x < z and y * y <= (x * x + z * z) * 10**20 < (y + 1) ** 2
        for n, d, k in [(x, M, hx), (z, M, hz), (y, M * 10**10, hr)]:
            assert 0 <= k and d > n and (d - n) * 2**k <= d + n < (d - n) * 2 ** (k + 1)
    print(
        "Lean tile references",
        sum(seen.values()),
        "unique",
        len(seen),
        "max multiplicity",
        max(seen.values()),
    )
    positive(corners, "Lean corners")
    return corners


def audit_other_axis(X, Z):
    active = 0
    corner = []
    for (a, b), mx in X.items():
        if a == b or 2 * a * a >= M * M:
            continue
        active += 1
        missing = [
            (c, d) for (c, d), mz in Z.items() if c < d and d > a and not mx & mz
        ]
        if missing:
            corner.append((a, max(a, missing[0][0])))
    print("vertical", active, "corners", len(corner))
    assert active == 421 and len(corner) == 419
    positive(corner, "Vertical corners")


def controls(boxes, labels, X, Z):
    # Drop the least available coverage of a single interior rectangle.
    # Choose a shared closed edge with just one rectangle to its right.
    for (a, b), mx in X.items():
        if not (M // 10 < a < b < 2 * M // 10):
            continue
        for (c, d), mz in Z.items():
            if not (M // 4 < c < d < M // 2):
                continue
            who = mx & mz
            if who.bit_count() != 1:
                continue
            i = who.bit_length() - 1
            u, v, w, y = boxes[i]
            if u != a or v - u <= 2 or b - a <= 2:
                continue
            # Raise left side by a single integer mesh unit.
            mutant = boxes.copy()
            mutant[i] = (u + 1, v, w, y)
            x2, z2 = 2 * u + 1, c + d
            assert (
                sum(
                    2 * l <= x2 <= 2 * r and 2 * s <= z2 <= 2 * t
                    for l, r, s, t in boxes
                )
                == 1
            )
            assert not any(
                2 * l <= x2 <= 2 * r and 2 * s <= z2 <= 2 * t for l, r, s, t in mutant
            )
            assert (
                x2 > 0
                and x2 < z2
                and z2 > 2 * L
                and z2 < 2 * R
                and x2 * x2 + x2 * z2 + z2 * z2 < 4 * M * M
            )
            assert delta(u, c)[1] < 0
            print("mesh control", labels[i], boxes[i], "gap numerator /(2M)", (x2, z2))
            return
    raise ValueError("no sensitive control")


if __name__ == "__main__":
    boxes, labels = read_data()
    X, Z = grid({0, M}, boxes, 0), grid({L, R}, boxes, 2)
    left, frontier = audit_cartesian(X, Z)
    strips, hints = parse_lean()
    corners = audit_lean(boxes, X, Z, strips, hints)
    audit_other_axis(X, Z)
    controls(boxes, labels, X, Z)
    assert (
        delta(65 * M // 100, 65 * M // 100)[1] < 0
        and delta(66 * M // 100, 66 * M // 100)[0] > 0
    )
    print(
        "Diagonal controls 0.65/0.66, scaled by 10^30",
        delta(65 * M // 100, 65 * M // 100),
        delta(66 * M // 100, 66 * M // 100),
    )
    print("PASS")
