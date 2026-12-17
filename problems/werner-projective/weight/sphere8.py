"""Two independent projections from the shared integer data."""

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import forward
import reverse
import cosine8
import legendre

HERE = Path(__file__).resolve().parent
HASH = "002593d36b5eaf3ee9bdf8ff6c3465d708ff1c7b9117df3c36c1ab11ab1f76d0"


def read():
    payload = (HERE / "profiles8.json").read_bytes()
    if sha256(payload).hexdigest() != HASH:
        raise ValueError("Unexpected data file")
    d = json.loads(payload)
    assert d["K"] == 512 and d["H"] == 256 and d["scale"] == 10**14
    assert type(d["eight"]) is int and d["eight"] == 8297661573887
    assert len(d["weights"]) == len(d["heights"]) == 19
    assert all(len(p) == 2 and all(len(y) == 1024 for y in p) for p in d["heights"])
    assert d["response"] == [10487028354799, 46778726763242, -7134895673078, 8472659887813]
    assert all(type(w) is int and w > 0 for w in d["weights"])
    assert sum(d["weights"]) + d["eight"] == 10**15 + 1
    print("Profiles and sign law", HASH, flush=True)
    return d


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    data = read()
    with TemporaryDirectory(
        prefix="spherical-terms-", ignore_cleanup_errors=True
    ) as tmp:
        exe = Path(tmp) / "forward"
        forward.build(exe)
        table = forward.moments(exe, data["H"], data["K"], data["heights"])
        a = [[v for v, _ in row] for row in table]
        cosine8.verify(data, a)
        exe = Path(tmp) / "descending"
        reverse.build(exe)
        b = reverse.run(exe, data)
        legendre.verify(data, b)
    assert reverse.S == 8 * forward.S
    delta = F(data["K"], 1 << 40)
    diff = max(
        sum(abs(64 * x - y) for x, y in zip(r, s, strict=True))
        for r, s in zip(a, b, strict=True)
    )
    assert F(diff, reverse.S**2) <= 2 * delta * (2 + delta)
    assert diff * 10**16 <= 752 * reverse.S**2
    print(
        "Largest per-pair difference in units of 10^-16, rounded up",
        -(-diff * 10**16 // reverse.S**2),
        flush=True,
    )
    print("Both angular comparisons passed.", flush=True)


if __name__ == "__main__":
    main()
