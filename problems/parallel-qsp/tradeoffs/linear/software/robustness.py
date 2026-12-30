"""Test exact inversion, record binding, and interrupted study handling."""

from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

import budget
import make
import study
import verify
from tests import rejected


def api():
    for value in (True, False, 0.2, float("nan"), "1e-3", "-0.01", "2/0", None):
        rejected(make.create, 3, value)
    if make.create(3, "0.2") != make.create(3, F(1, 5)):
        raise RuntimeError("decimal binding")
    with TemporaryDirectory(ignore_cleanup_errors=True) as t:
        file = Path(t) / "bad.json"
        bad = make.create(3, 0)
        bad["width"] = 4
        rejected(make.save, file, bad)
        verify.require(not file.exists(), "invalid record published")
    for n in (200, 500, 800, 1200, 1599):
        eps = F(1, 2**n)
        for k in (2, 3, 5):
            bits = 128 + 4 * k + eps.denominator.bit_length()
            a = make.scalar(k, eps, bits)
            b = 1 << bits
            c = 1 - 2 * eps

            def side(u, b=b, k=k, c=c):
                z = F(u, b) ** (2 * k)
                return (1 - c * z) ** 2 - (1 - c * c)

            verify.require(side(a) >= 0 >= side(a + 1), "small-error root")
            if n == 1599:
                report = verify.check(make.create(k, eps), k, eps)
                verify.require(report["error_bound"] <= eps, "smallest error")
    print(
        "Exact input, save preflight, 15 small-error roots and three limiting records passed."
    )


def inverse():
    count = 0
    for k in (2, 3, 4, 5, 6, 8, 12, 16):
        record = make.create(k, F(0))
        for m in (0, F(1, 2), 1, F(3, 2), 10, 10**12):
            lo, hi = budget.interval(record, m, k)
            if m <= F(1, 2):
                verify.require(lo == hi == m * m - F(1, 2), "constant")
            elif m == 10**12:
                verify.require(lo == hi == F(1, 2), "no error")
            else:
                verify.require(0 < lo <= hi <= F(1, 2), "range")
                verify.require(hi - lo < F(1, 10**20) * hi, "relative width")
            count += 1
        # Independent verification for unit budget via exact cost enclosures
        # at two rational error levels separated from the crossing.
        lo, hi = budget.interval(record, 1, k)
        for which, d in [(False, lo * F(999999, 10**6)), (True, hi * F(1000001, 10**6))]:
            # Keep the independent experiment inside the documented
            # denominator bound. Round the *gap* outward to a dyadic.
            unit = 1 << (d.denominator.bit_length() - d.numerator.bit_length() + 40)
            j = (d.numerator * unit) // d.denominator + int(which)
            eps = F(1, 2) - F(j, unit)
            proof = make.create(k, eps)
            a, b = verify.check(proof, k, eps)["cost2"]
            verify.require(a > 1 if which else b < 1, "unit budget crossing")
            count += 1
        rejected(budget.interval, record, 1, k + 1)
    print(count, "inverse checks including independent forward-cost brackets")


def resume():
    # Restrict to two genuine cases for the combinatorial resume tests.
    selected = list(study.trial_list())[:2]
    old = study.trial_list
    study.trial_list = lambda: iter(selected)
    try:
        with TemporaryDirectory(ignore_cleanup_errors=True) as t:
            root = Path(t)
            src = root / "src"
            study.study(src, "generate")
            data = {p.name: p.read_bytes() for p in sorted(src.iterdir())}
            verify.require(len(data) == 3, "fixture")
            for mask in range(8):
                folder = root / f"case{mask}"
                folder.mkdir()
                for i, (name, raw) in enumerate(data.items()):
                    if mask & (1 << i):
                        (folder / name).write_bytes(raw)
                study.study(folder, "resume")
                actual = {p.name: p.read_bytes() for p in folder.iterdir()}
                verify.require(actual == data, "resumed bytes")
            for name in (selected[-1][0], "values.csv"):
                folder = root / ("bad-" + name)
                folder.mkdir()
                (folder / name).write_bytes(data[name] + b"x")
                rejected(study.study, folder, "resume")
                verify.require(len(list(folder.iterdir())) == 1, "premature record")
    finally:
        study.trial_list = old
    print("Eight incomplete or complete directory states and two corrupt cases checked.")


if __name__ == "__main__":
    api()
    inverse()
    resume()
