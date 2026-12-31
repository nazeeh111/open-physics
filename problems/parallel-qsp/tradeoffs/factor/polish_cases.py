"""Deterministic rational profiles for the opt-in polish backend."""

from fractions import Fraction as F
from math import ceil


def purity():
    """A product with 128 reflection pairs and the same interior peak."""
    m, center = 128, F(1, 4)
    rows = []
    for j in range(m):
        radius = 4 + F(j, m)
        height = F(3, 5) * radius if j % 2 else 0
        for sign in (-1, 1):
            rows.append([str(center + sign * radius), str(height), 1])
    return {"k": 2, "q": m, "sites": rows}


def gaussian(data):
    """Verify an explicit uniform bias for exp(-tau*(x-1/4)^2)."""

    def require(ok):
        if not ok:
            raise ArithmeticError("invalid purity construction")

    center = F(1, 4)
    d = (1 + abs(center)) ** 2
    gamma = remainder = F(0)
    require(data == purity())
    for a, b, _ in data["sites"][::2]:
        r, h = (F(a) - center) ** 2, F(b) ** 2
        u, v = 2 * (r - h) / (r + h) ** 2, 1 / (r + h) ** 2
        require(0 <= v * d <= u and u * d < 1)
        gamma += u
        remainder += max(v, u * u / (2 * (1 - u * d)))
    lam = gamma - remainder * d
    require(lam > 0)
    tau = F(round(10000 * gamma), 10000)
    error = F(9, 16) * remainder / (lam * lam) + abs(tau - gamma) * d
    return tau, F(ceil(10**6 * error), 10**6)


def mixed(n, k, slack=0):
    """Distinct sites. Some real zeros, some positive squared heights."""
    sites = []
    for i in range(n):
        x = F(7 * (2 * i + 1 - n), 8 * n) + F((37 * i + 5) % 13 - 6, 1000 * n)
        h = F(1 + (17 * i + 11) % 53, 640) if i % 3 else 0
        sites.append([str(x), str(h), 1])
    return {"k": k, "q": ceil(F(n, k)) + slack, "quadratics": sites}


def concentrated():
    """Large exact multiplicities with a 1/2 radius on each count."""
    k, q = 6, 10**12 + 12
    sites = [[0, k * (q - 12)]]
    for j in range(24):
        x = F(2 * j - 23, 23)
        h = F(j % 3, 1000)
        sites.append([str(x), str(h), k // 2])
    return {"k": k, "q": q, "quadratics": sites, "radius": "1/2"}


def tilted(tuned=False):
    """A high-degree list with asymmetric, closely spaced endpoint groups."""
    n = 2**17
    rows = []
    # Tuned value from the sibling packets/prices study at (2,65536,33,8).
    origin = (
        F("2303731994540366169700984397/2535301200456458802993406410752")
        if tuned
        else F(1, 5000)
    )
    for center, m in [(origin, n - 41), (-1, 33), (1, 8)]:
        length = min(m, 16)
        for j in range(length):
            x = center + F(2 * j + 1 - length, n * length << 12)
            y = F(1 + (17 * j + 9) % length, n * length << 14)
            rows.append([str(x), str(y * y), (m + j) // length])
    return {"k": 2, "q": n // 2, "quadratics": rows}


def wave():
    """Rounded real parts of T_64 roots, with a mix of nonreal heights."""
    positions = [
        99969882,
        99729046,
        99247953,
        98527764,
        97570213,
        96377607,
        94952818,
        93299280,
        91420976,
        89322430,
        87008699,
        84485357,
        81758481,
        78834643,
        75720885,
        72424708,
        68954054,
        65317284,
        61523159,
        57580819,
        53499762,
        49289819,
        44961133,
        40524131,
        35989504,
        31368174,
        26671276,
        21910124,
        17096189,
        12241068,
        7356456,
        2454123,
    ]
    rows = []
    for i, t in enumerate(positions):
        for sign in (-1, 1):
            y = (19 * i + sign) % 11 if (i + sign) % 3 else 0
            rows.append([str(F(sign * t, 10**8)), str(F(y, 2**13)), 1])
    return {"k": 4, "q": 16, "sites": rows}


def cases():
    yield (
        "five",
        {
            "k": 4,
            "q": 16,
            "radius": "1/2",
            "sites": [[-1, 2], ["-1/4", 2], [0, 56], ["1/4", 2], [1, 2]],
        },
    )
    yield "mixed32", mixed(32, 4)
    yield "mixed128", mixed(128, 8)
    yield "slack", mixed(179, 6, 2)
    yield "purity", purity()
    yield "counts", concentrated()
    yield "tilted", tilted()
    yield "cloud", tilted(True)
    yield "wave", wave()
    yield "mixed1024", mixed(1024, 8)


def panel():
    """An unfiltered seeded comparison across three root distributions."""
    from random import Random

    rng = Random(240919043)
    for name in ("uniform", "edges", "outer"):
        for rep in range(1, 5):
            sites = []
            for j, draw in enumerate(rng.sample(range(-999999, 1000000), 192)):
                x = F(draw, 1000000)
                sign = 1 if x >= 0 else -1
                if name == "edges":
                    x = sign * (1 - (1 - abs(x)) ** 2)
                if name == "outer":
                    x = sign * (1 + abs(x)) / 2
                h = F(rng.randrange(1, 2501), 1000000) if j % 3 else 0
                sites.append([str(x), str(h), 1])
            yield f"{name}-{rep}", {"k": 8, "q": 24, "quadratics": sites}
