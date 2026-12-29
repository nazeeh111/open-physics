"""Independent spot checks and deliberate changes to otherwise valid proofs."""

from decimal import Decimal, localcontext
from fractions import Fraction as Q

from profile_check import ETA, cover, dot, matrix, parse, read, require, verify
from profile_curve import enclose, support, vertex


def radical_check(m):
    # An alternative numerical calculation for m a power of two or three times one.
    # Start with cos(pi/2) or cos(pi/3), then halve angles to reach pi/(2m).
    with localcontext() as ctx:
        ctx.prec = 80
        d, c = (3, Decimal("0.5")) if m % 3 == 0 else (2, Decimal(0))
        while d < 2 * m:
            c = ((1 + c) / 2).sqrt()
            d *= 2
        require(d == 2 * m, "unsupported radical check")
        values = [Decimal(1), c]
        for i in range(2, 2 * m + 1):
            values.append(2 * c * values[-1] - values[-2])
        for j, row in enumerate(matrix(m)):
            for i, approx in enumerate(row):
                ref = abs(values[2 * j] - values[2 * i + 1]).ln()
                require(abs(Q(ref) - approx) <= ETA, "direct cosine comparison")


def tests(folder):
    for m in (2, 3, 4, 6, 8, 12):
        radical_check(m)
    for m in range(2, 13):
        w = [(-1) ** j * (1 if j in (0, m) else 2) for j in range(m + 1)]
        for col in zip(*matrix(m)):
            require(abs(dot(w, col)) <= 2 * m * ETA, "alternating sum")

    points = read(2, folder / "m02.jsonl")
    with localcontext() as ctx:
        ctx.prec = 80
        d = Q((3 + 2 * Decimal(2).sqrt()).ln())
        for p in points:
            exact_form = max(Q(1, 2), 1 - d * p.t / 2)
            require(p.lower <= exact_form <= p.upper, "two-root formula")

    count = 0

    def reject(message, fn, *args):
        nonlocal count
        try:
            fn(*args)
        except ValueError as exc:
            require(str(exc) == message, f"unexpected failure: {exc}")
            count += 1
            return
        raise ArithmeticError("expected rejection: " + message)

    # Handwritten certificate, independent of the proposal code.
    t = Q(1, 2)
    good = dict(m=2, t="1/2", alpha=["1/4", "-1/4"], p=["1", "0", "0"], n=["0", "1", "0"])
    verify(2, t, good)
    for message, change in (
        ("wrong m", dict(m=3)),
        ("wrong budget", dict(t="1")),
        ("wrong certificate fields", dict(extra=0)),
        ("wrong length for p", dict(p=["1", "0"])),
        ("invalid probability vector", dict(p=["1", "-1", "1"])),
        ("invalid probability vector", dict(n=["0", "0", "0"])),
        ("nonzero sum", dict(alpha=["1/5", "-1/4"])),
        ("budget exceeded", dict(alpha=["1/3", "-1/3"])),
        ("rational string required", dict(alpha=[0.25, "-1/4"])),
        ("noncanonical fraction", dict(alpha=["2/8", "-1/4"])),
        ("invalid fraction", dict(alpha=["1/0", "-1/4"])),
        ("certificate too wide", dict(alpha=["0", "0"])),
        ("certificate too wide", dict(n=["1", "0", "0"])),
    ):
        reject(message, verify, 2, t, good | change)
    reject("duplicate key", parse, '{"t":"0","t":"1"}')
    reject("missing initial point", cover, 2, points[1:])
    reject("incomplete coverage", cover, 2, [p for p in points if (4 * p.t).denominator == 1])
    reject("incomplete coverage", cover, 2, points[:3])
    reject("singular midpoint system", enclose, [[0]], [1])
    reject("insufficient precision for inversion", enclose, [[ETA]], [1])
    f = [list(row) for row in matrix(4)]
    f[3][0] = Q(100)
    reject("vertex above maximum", vertex, f, 2)
    f[0][2] = Q(100)
    reject("inactive column", support, f, 2)
    print(f"Passed direct cosine and two-root comparisons. Rejected {count} alterations.")
