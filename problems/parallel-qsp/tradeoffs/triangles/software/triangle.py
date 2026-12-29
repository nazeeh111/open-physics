"""Allocate roots by searching for one supporting lattice triangle.

A phase searches along two adjacent lattice lines by doubling and bisection.
A checkpoint records only three points. The checker recomputes the norms needed on resume.
"""

import os
from argparse import ArgumentParser
from pathlib import Path
from tempfile import NamedTemporaryFile

from counts_data import cli_limits, decode, dot, dump, need, read, report_text, vector
from triangle_check import FORMAT, Problem, difference, flips, verify, weights

SEED_FORMAT = "count-walk-2"


def shift(u, s, j):
    return u[0] + j * s[0], u[1] + j * s[1]


def reach(m, u, v):
    """Largest j>=0 with u+j*v in the count polygon, starting at u."""
    values = []
    for c, d, (lo, hi) in zip(m.counts(u), (*v, -sum(v)), m.box, strict=True):
        if d:
            values.append(((hi if d > 0 else lo) - c) // d)
    return min(values)


def target(m):
    """Break collinearities with a perturbation preserving all strict signs."""
    h = 10 * m.k * (m.q + 1)
    scale = h * h // m.k
    return (scale * m.m[0] + h, scale * m.m[1] + 1), h * h


def start(goal, total):
    x, a = divmod(goal[0], total)
    y, b = divmod(goal[1], total)
    corner = (x, y) if a + b < total else (x + 1, y + 1)
    return [corner, (x + 1, y), (x, y + 1)]


def strip(m, goal, total, improves, y, x, z):
    """Take a whole run of flips between two parallel lattice lines.

    Set U_j=y+j*s, V_m=x+m*s. While the mean index t on the V line
    increases, its counterpart u on U decreases at rate d/h. In an
    open piece the two indices m=floor(t), j=floor(u) satisfy m-j=r.
    Each slope test is an unweighted comparison of two pairs of rows.
    """
    l, s = difference(x, y), difference(z, y)
    if dot(l, l) < dot(s, s):
        x, z = z, x
        l, s = s, l
    a, d, b = weights([y, x, z], goal, total)
    need(min(a, d, b) > 0, "perturbed inventory is outside the triangle")
    h = total - d
    left = reach(m, y, (-s[0], -s[1]))
    right = reach(m, x, s)
    need(left >= 0 and right >= 1, "missing initial strip points")
    last = min((total * right - b - 1) // h, (b + total * left) // d)

    def piece(r):
        i, w = divmod(b + h * r, total)
        j = i - r
        need(0 < w < total and w != d, "inventory lies on a line between lattice rows")
        return shift(y, s, j), shift(y, s, j + 1), shift(x, s, i), shift(x, s, i + 1), w

    def decreasing(r):
        u, up, v, vp, _ = piece(r)
        return improves(v, up, u, vp)

    # The first piece has negative slope. Skip the whole strip if
    # the last piece does too. Otherwise use doubling and bisection.
    # An inconclusive test counts as a stop. Only the final pair of
    # adjacent answers matters, so these tests need not be monotone.
    lo = 0
    if last and decreasing(last):
        lo = last
    elif last:
        hi = 1
        while hi < last and decreasing(hi):
            lo = hi
            hi *= 2
        hi = min(hi, last)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if decreasing(mid):
                lo = mid
            else:
                hi = mid
    u, up, v, vp, w = piece(lo)
    return [vp, u, up] if w > d else [u, v, vp]


def checked(points, m, goal, total):
    need(len(points) == 3 and all(m.inside(u) for u in points), "invalid search triangle")
    need(min(weights(points, goal, total)) > 0, "lost the perturbed point")
    need(min(weights(points, m.m, m.k)) >= 0, "lost the mean")


def move(m, goal, total, points, improves):
    for a, b, c, d in flips(points):
        if m.inside(d) and improves(a, b, c, d):
            return strip(m, goal, total, improves, c, a, b)
    return None


def search(m, improves, *, seed=None, save=None, steps=None, stats=None):
    """Advance when the exchange of a,b for c,d is proved cheaper."""
    if stats is not None:
        stats["phases"] = 0
    need(steps is None or type(steps) is int and steps >= 0, "bad phase limit")
    easy = m.trivial()
    if easy:
        need(seed is None, "unexpected saved triangle on a face")
        return easy[0]
    goal, total = target(m)
    points = start(goal, total) if seed is None else seed
    count = 0
    while True:
        checked(points, m, goal, total)
        if stats is not None:
            stats["phases"] = count
        if save:
            save(points)
        if steps is not None and count >= steps:
            return None
        nxt = move(m, goal, total, points, improves)
        if nxt is None:
            return points
        points = nxt
        count += 1
        need(count <= 3 * m.q.bit_length() + 6, "phase bound exceeded")


def document(m, points, tag):
    return dict(format=tag, input=m.data, bits=m.bits, vertices=[list(u) for u in points])


def validate(data, doc, bits):
    """Saved triangles alone claim neither optimality nor cost intervals."""
    need(
        type(doc) is dict and type(doc.get("bits")) is int and doc["bits"] == bits,
        "wrong precision or missing state",
    )
    if doc.get("format") == FORMAT:
        return verify(data, doc, bits=bits)
    need(
        set(doc) == {"format", "input", "bits", "vertices"} and doc["format"] == SEED_FORMAT,
        "wrong checkpoint format",
    )
    need(dump(doc["input"]) == dump(data), "different problem")
    m = Problem(data, bits)
    need(m.trivial() is None, "no saved triangle needed")
    raw = doc["vertices"]
    need(type(raw) is list and len(raw) == 3, "need three saved rows")
    points = [vector(u, 2) for u in raw]
    checked(points, m, *target(m))
    return {"complete": False, "vertices": raw}


def solve(data, bits=48, *, previous=None, steps=None, save=None, stats=None):
    """Return either a proof or a resumable triangle if the phase limit binds."""
    if stats is not None:
        stats.update(phases=0, search_rows=0, comparisons=0)
    m = Problem(data, bits)
    need(steps is None or type(steps) is int and steps >= 0, "bad phase limit")
    seed = None
    if previous is not None:
        report = validate(data, previous, bits)
        if report["complete"]:
            return previous
        seed = [tuple(u) for u in report["vertices"]]
    last = None

    def remember(points):
        nonlocal last
        last = document(m, points, SEED_FORMAT)
        if save:
            save(last)

    def cheaper(a, b, c, d):
        if stats is not None:
            stats["comparisons"] += 1
        return m.get(a)[0] + m.get(b)[0] > m.get(c)[1] + m.get(d)[1]

    result = search(m, cheaper, seed=seed, save=remember, steps=steps, stats=stats)
    if stats is not None:
        stats["search_rows"] = m.get.cache_info().currsize
    if result is None:
        need(last is not None, "missing checkpoint")
        return last
    doc = document(m, result, FORMAT)
    verify(data, doc, bits=bits)
    if save:
        save(doc)
    return doc


class Journal:
    """Validate checkpoints before first publication or replacement on resume."""

    def __init__(self, path, problem, resume, source, bits):
        self.bits = bits
        self.path = Path(path)
        self.problem = problem
        self.previous = None
        self.source = Path(source) if source is not None else None
        need(not self.path.is_symlink(), "destination is a symbolic link")
        if self.path.exists():
            need(resume, "output exists, use --resume to extend a verified search")
            need(self.path.is_file(), "destination must be a regular file")
            need(
                self.source is None or not self.source.samefile(self.path),
                "input and proof must differ",
            )
            self.previous = self.path.read_bytes()
        self.unchanged()

    def unchanged(self):
        if self.source is not None:
            need(dump(read(self.source)) == dump(self.problem), "input changed during search")
        need(not self.path.is_symlink(), "destination is a symbolic link")
        if self.previous is None:
            need(not self.path.exists(), "destination already exists")
        else:
            need(
                self.path.is_file() and self.path.read_bytes() == self.previous,
                "destination changed during search",
            )

    def save(self, doc):
        data = dump(doc).encode("utf-8")
        self.unchanged()
        if self.previous == data:
            return
        tmp = None
        try:
            with NamedTemporaryFile(dir=self.path.parent, delete=False) as f:
                tmp = Path(f.name)
                f.write(data)
                f.flush()
                os.fsync(f.fileno())
            report_text(validate(self.problem, read(tmp), self.bits))
            need(tmp.read_bytes() == data, "temporary output changed")
            self.unchanged()
            if self.previous is None:
                os.link(tmp, self.path)
            else:
                os.replace(tmp, self.path)
            self.previous = data
            self.unchanged()
        finally:
            if tmp is not None:
                tmp.unlink(missing_ok=True)


def main():
    cli_limits()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("proof")
    parser.add_argument("--bits", type=int, default=48)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument(
        "--steps", type=int, help="stop after this many complete strip searches"
    )
    args = parser.parse_args()
    data = read(args.input)
    journal = Journal(args.proof, data, args.resume, args.input, args.bits)
    previous = None
    if journal.previous is not None:
        previous = decode(journal.previous)
        need(previous is not None, "invalid resume document")
    solve(data, args.bits, previous=previous, save=journal.save, steps=args.steps)
    report = validate(data, decode(journal.previous), args.bits)
    journal.unchanged()
    print(report_text(report), end="")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        raise SystemExit(str(error)) from error
