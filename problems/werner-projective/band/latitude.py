"""Integer lower bound using monomial powers for the smoothing kernel."""

from fractions import Fraction as F
from math import isqrt

S = 10**21
T = F(149237, 10**9)
ROUND = F(62, 10**12)
UNIT = 1 << 104


def require(x, reason="invalid certificate"):
    if not x:
        raise ValueError(reason)


def energy(data, table, scale, reference, budget=T, allowance=ROUND):
    # Measure at the interpolation strip is 1/(2H).
    w = data["weights"]
    H = data["H"]
    K = data["K"]
    N = len(data["heights"][0][0])
    total = sum(w)
    require(len(w) == len(table) and all(len(row) == K for row in table))
    loss = 0
    for k, pair in zip(w, data["heights"], strict=True):
        for row in pair:
            for v in row:
                r = abs(v) % 4096
                loss += k * r * (4096 - r)
    norm = 1 - F(loss, N * H * 4096**2 * total)
    den = scale**2 * total
    num = err = mis = 0
    for j, (col, c) in enumerate(zip(zip(*table, strict=True), reference, strict=True)):
        b = sum(k * x for k, (x, y) in zip(w, col, strict=True))
        a = sum(k * y for k, (x, y) in zip(w, col, strict=True))
        require(a >= 2 * abs(b))
        num += a
        mis += abs(S * b - c * den)
        # The error in both the energy and the cross term in degree 2j+1.
        q = 8 * j + 5
        err += 1 + isqrt((2 * q * a * UNIT**2) // (den << 84)) + q * (UNIT >> 84)
    residual = norm - F(num, 2 * den)
    error = F(err, UNIT)
    difference = F(mis, S * den)
    print("Aggregate error ceiling in 1e-15", -(-(error + difference) * 10**15 // 1))
    print(
        "Omitted energy times 1e12",
        (residual - error) * 10**12 // 1,
        -(-(residual + error) * 10**12 // 1),
    )
    require(error + difference < allowance, "cross errors")
    require(residual + error < budget, "tail")
    return residual - error, residual + error


def phases(t, limit):
    x, y = UNIT, t * UNIT // S
    yield y
    for n in range(2, limit + 1):
        x, y = y, ((2 * n - 1) * t * y - (n - 1) * S * x) // (S * n)
        if n % 2:
            yield y


def filter_law(p, law, c, limit, budget=T, allowance=ROUND):
    require(type(p) is int and 2 * len(c) < limit < p and limit % 2 == 1)
    require(
        law
        and all(
            type(t) is int and type(w) is int and abs(t) <= S and w > 0 for t, w in law
        )
    )
    mass = sum(w for t, w in law)
    raw = [0] * ((limit + 1) // 2)
    for t, w in law:
        for i, x in enumerate(phases(t, limit)):
            raw[i] += w * x
    d = UNIT
    finite = 0
    peak = 0
    at = None
    for n in range(1, limit + 1):
        d = d * (p + 1 - n) // (p + 1 + n)
        if n % 2 == 0:
            continue
        j = n // 2
        center = d * raw[j]
        radius = UNIT * mass * (n * (n + 1) // 2 + n)
        if j == 0:
            first = c[j] * (center - radius)
        elif j < len(c):
            finite += abs(c[j]) * (abs(center) + radius)
        else:
            t = abs(center) + radius
            if t > peak:
                peak = t
                at = n
    rem = (d + limit) * UNIT * mass
    scale = mass * UNIT**2
    tail = F(max(peak, rem), scale)
    first = F(first, scale * S)
    rest = F(finite, scale * S)
    score = first - rest - budget * tail
    print("Primary power", p, "rings", len(law), "peak degree", at, "last", limit)
    print(
        "First floor, low cost ceiling, max tail multiplier ceiling in units of 1e-17",
        first * 10**17 // 1,
        -(-rest * 10**17 // 1),
        -(-tail * 10**17 // 1),
    )
    print(
        "Primary lower times 1e15 before and after projection allowance",
        score * 10**15 // 1,
        (score - allowance) * 10**15 // 1,
    )
    return first, rest, tail, score - allowance
