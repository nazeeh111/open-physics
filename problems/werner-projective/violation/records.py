"""Portable framing of the numerical records and exact arithmetic checks."""

from array import array
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from pathlib import Path
from sys import byteorder

ROOT = Path(__file__).resolve().parent
MAGIC = b"KG3-CHARTS-1\n"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest():
    entries = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        h, name = line.split("  ")
        require(name not in entries and len(h) == 64, "digest fields")
        entries[name] = h
    files = {
        p.relative_to(ROOT).as_posix()
        for p in ROOT.rglob("*")
        if p.is_file()
        and (
            p.suffix in (".py", ".bin", ".hpp", ".cpp", ".json")
            or p.name == "README.md"
        )
    }
    require(files == entries.keys(), "unexpected manifest")
    for name, h in entries.items():
        path = ROOT / name
        require(
            not path.is_symlink() and sha256(path.read_bytes()).hexdigest() == h,
            ("digest", name),
        )
    print("Manifest verified for", len(entries), "files.", flush=True)


def constants():
    # Integer checks of the elementary inequalities used in the proofs.
    def invtan(x):
        a = sum(F((-1) ** j, (2 * j + 1) * x ** (2 * j + 1)) for j in range(96))
        return a, a + F(1, 193 * x**193)

    l, u = invtan(5)
    a, b = invtan(239)
    x, y = 16 * l - 4 * b, 16 * u - 4 * a
    for scale, z in [
        (1 << 60, 3622009729038561421),
        (10**29, 314159265358979323846264338327),
    ]:
        require(z < x * scale < y * scale < z + 1, "pi bracket")
    require(y / 6 < F(523599, 10**6), "phase range")
    require(
        2 * (3**81) * 10**9 < 5**81
        and (F(3, 5) ** 81 / 81 + F(40, 1 << 64)) * 10**9 < 1,
        "arctangent remainder",
    )
    require(
        F(3, 2) ** 28 * 2**80 < factorial(28) and 7**53 * 2**78 < factorial(53),
        "phase Taylor bounds",
    )
    require(F(3, 2) ** 30 * 2**60 * 100 < factorial(30), "integer phase error")
    require(5**73 * 73 > 2**154, "arctangent error")
    require(9**6 > 2 * 8**6 and 17**12 > 2 * 16**12, "strip")
    require(F(34, 2**64) < F(1, 2**58), "tails")
    require(10**48 * 7**130 < factorial(130), "price cosine")
    require(2**262 < factorial(92), "angle error")
    require(
        F(1, 2**53) * 168 * 84 * 64 * 32 * 2**27 < 1 - F(168, 2**53),
        "matrix product error",
    )
    require(
        (1 - F(1, 2**53)) ** (-20) < 1 + F(1, 2**48) - F(1, 2**52), "interval padding"
    )
    # Taylor, normalized butterflies, and the two-sided alias allowance.
    a = F(3, 2)
    horner = sum(a**j / factorial(j) for j in range(20)) + 2 * a**20 / factorial(20)
    require(horner + a**30 * 2**60 / factorial(30) < 5, "Horner recurrence")
    err = F(0)
    for _ in range(22):
        err = err * (1 + F(15, 2**60)) + 16
    require(err < 360, "phase products")
    for _ in range(12):
        err = err * (1 + F(6, 2**60)) + 5
    require(err + F(34, 16) < 415 < 10 * 2**8, "transform and aliasing")
    # Long integer accumulations. Limits for the operands are checked in C++.
    require(84 * 2**55 < 2**62 and 84 * 2**116 < 2**123, "dot sums")
    require((162 * 180 * 32 + 1) * 2**104 < 2**124, "inverse residual")
    share = 2 * (84 * 64**2 * 2**19 + 10**6 + 1) + 1
    charge = share + (10**5 + 512 * 64) * 2**19 + 2
    row = 8 * 2**34 * charge + 10**5 * 2**53 + 1
    require(
        charge < 2**39 and row < 2**76 and row * 8 * 2**34 < 2**113,
        "first accumulators",
    )
    tol = (F(1, 2**23) + F(1, 2**52)) * 2048 + F(1, 2**22) * (2048 + F(84, 2**23))
    require(tol * 2**22 < 3073, "product tolerance")
    cap = 84 * 2**34 + 3073 + 2**37 + 2**33
    row = 8 * 2**36 * (cap + 1) + 2**69
    require(
        cap * 2**61 < 2**102 and row < 2**82 and row * 8 * 2**36 < 2**121,
        "second accumulators",
    )
    print("Analytic constants checked.", flush=True)


def number_line(f, n):
    raw = f.readline(100000)
    require(raw.endswith(b"\n"), "missing line")
    v = tuple(int(s) for s in raw.split())
    require(
        len(v) == n and raw == (" ".join(map(str, v)) + "\n").encode("ascii"),
        "integer row",
    )
    return v


def read():
    records = []
    with (ROOT / "charts.bin").open("rb") as f:
        require(f.readline(40) == MAGIC, "file magic")
        (count,) = number_line(f, 1)
        require(0 < count <= 4096, "chart count")
        for _ in range(count):
            grid = number_line(f, 9)
            p, n, l, j, k, a, b, c, h = grid
            require(
                16 <= p <= 240
                and 16 <= n <= 104
                and 11 <= l < p
                and 5 <= j
                and 2 * j < n
                and 3 <= k <= 12,
                "grid",
            )
            require(
                1 <= a <= 80
                and 1 <= b <= 96
                and 1 <= c <= 120
                and max(2 * a, 2 * c + 22, 2 * p - l, 96) <= h <= 768,
                "bands",
            )
            line = number_line(f, 8)
            rows = [grid, line, number_line(f, 6)]
            for _side in range(2):
                rows.extend(
                    [
                        number_line(f, 2 * a),
                        number_line(f, 2 * b + 2),
                        number_line(f, 2 * c + 2),
                    ]
                )
            prices = f.read(8 * p * n)
            require(len(prices) == 8 * p * n, "chart prices")
            records.append((rows, prices))
        require(not f.read(1), "trailing input")
    size = [2 * r[0][0] * r[0][1] for r, _ in records]
    print(
        len(records),
        "charts with",
        sum(size),
        "rows and",
        sum(n * (n + 1) // 2 for n in size),
        "unordered pairs including the diagonal.",
        flush=True,
    )
    return records


def text(record):
    rows, body = record
    numbers = array("I")
    require(numbers.itemsize == 4, "need 32-bit unsigned integers")
    numbers.frombytes(body)
    if byteorder == "big":
        numbers.byteswap()
    return (
        "".join(" ".join(map(str, r)) + "\n" for r in rows)
        + " ".join(map(str, numbers))
        + "\n"
    ).encode("ascii")
