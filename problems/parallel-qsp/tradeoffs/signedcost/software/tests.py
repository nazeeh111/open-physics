"""Exact regression and negative controls, run with or without -O."""

from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as F
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory

import solve
import study
import verify

ROOT = Path(__file__).resolve().parents[1]


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def reject(f, *args):
    try:
        f(*args)
    except (ValueError, ArithmeticError, OSError, RecursionError, TypeError):
        return 1
    raise RuntimeError("accepted an invalid input")


def source_signs():
    # Products have known roots and multiplicities. No Sturm code is used here.
    count = 0
    for a in (F(-9, 5), F(-1), F(-2, 9), F(0), F(3, 8), F(1), F(7, 6)):
        for b in (F(-7, 4), F(1, 5), F(1)):
            for t in (1, 2, 3, 4):
                for u in (1, 2, 3, 4):
                    p = [F(1), F(0), F(1)]
                    for x, r in ((a, t), (b, u)):
                        for _ in range(r):
                            p = study.product(p, [-x, F(1)])
                    odd = sorted({a, b})
                    odd = [x for x in odd if (t * (a == x) + u * (b == x)) % 2]
                    for interval in (True, False):
                        roots = not interval or -1 <= a <= 1 or -1 <= b <= 1
                        bad = (
                            (
                                any(-1 < x < 1 for x in odd)
                                or sum(x >= 1 for x in odd) % 2
                            )
                            if interval
                            else bool(odd)
                        )
                        if bad:
                            reject(verify.nonnegative, p, interval)
                        else:
                            check(
                                verify.nonnegative(p, interval) == roots, "root count"
                            )
                        count += 1
    # Distinct irrational interior roots, with both even and odd multiplicity.
    p = [F(1), F(0), F(-2)]
    for poly in (p, study.product(study.product(p, p), p)):
        reject(verify.nonnegative, poly, True)
    square = study.product(p, p)
    for where in (True, False):
        check(verify.nonnegative(square, where), "double irrational roots")
    print(count + 4, "domain and sign tests passed.")


def coefficient_tests():
    tests = 0
    for k in (2, 3, 5, 8):
        for name in ("power", "tilt", "cheb", "shift"):
            path = ROOT / "cases" / f"{name}-{k:02}.json"
            if not path.exists():
                continue
            doc = verify.read(path)
            req = doc["request"]
            verify.check(doc, req)
            for x in (F(-3), F(-1), F(-5, 9), F(0), F(11, 13), F(1), F(7, 3)):
                actual = sum(
                    F(w) * x ** (2 * m - 2) * (F(a) * x + F(b)) ** 2
                    for m, w, a, b in doc["terms"]
                )
                if name == "power":
                    expected = ((1 + x) / 2) ** (2 * k)
                else:
                    t = (4 * x + 1) / 5 if name == "shift" else x
                    degree = k - 1 if name == "tilt" else k
                    # Real part of (t + i sqrt(1-t^2))^degree by binomial expansion.
                    from math import comb

                    value = sum(
                        comb(degree, 2 * j) * t ** (degree - 2 * j) * (t * t - 1) ** j
                        for j in range(degree // 2 + 1)
                    )
                    expected = value**2
                    if name == "tilt":
                        expected *= ((2 * x + 1) / 3) ** 2
                check(actual == expected, "independent value")
                tests += 1
    print(tests, "independent rational value checks passed.")


def bounds():
    # Two-by-two indefinite and singular cases with exact coefficients.
    count = 0
    for u in range(-3, 4):
        for v in range(-3, 4):
            for b in range(-3, 4):
                terms = []
                solve.block(terms, 1, F(u), F(b), F(v))
                a0 = a1 = a2 = total = F(0)
                for m, w, x, y in terms:
                    w, x, y = map(F, (w, x, y))
                    check(m == 1 and abs(x) + abs(y) == 1, "local norm")
                    total += abs(w)
                    a0 += w * y * y
                    a1 += 2 * w * x * y
                    a2 += w * x * x
                check((a0, a1, a2) == (u, b, v), "block identity")
                radius = total - abs(b)
                rad = (u - v) ** 2 + b * b
                check(radius >= abs(u + v) and radius * radius >= rad, "upper bound")
                if radius > abs(u + v):
                    check((radius - F(1, solve.UNIT)) ** 2 < rad, "outward rounding")
                count += 1
    print(count, "rational two-by-two decompositions passed.")


def malformed(d):
    doc = verify.read(ROOT / "cases" / "shift-03.json")
    count = 0
    for key, bads in (
        ("scheme", [None, "other", True, [], {}, 4]),
        ("request", [None, "other", True, [], {}, 4]),
        ("terms", [None, "other", True, [], {}, 4, [0] * 25]),
        ("dual", [None, "other", True, [], {}, 4, ["0"] * 7]),
    ):
        for value in bads:
            obj = deepcopy(doc)
            obj[key] = value
            count += reject(verify.check, obj)
    for path, values in (
        (("terms", 0, 0), [0, 4, True, 1.0, "1", None]),
        (("terms", 0, 1), ["0", "1", 0, "", "10/0", "-1/3", "00"]),
        (("terms", 0, 2), [True, "0", "1/3", "1e2", "1/0", "1.0"]),
        (("dual", 0), [True, 1, "2", "-2", "0", "2/2", None]),
        (("dual", 1), ["-3", "2", "0", "1/2", "NaN", [], 0]),
        (("request", "error"), [0, ".1", True, "1/2", "0.0", "-1", "2", {}]),
        (("request", "coefficients", 0), ["9", 0, "1/0", None, [], "1e0", "-3"]),
    ):
        for value in values:
            obj = deepcopy(doc)
            row = obj
            for key in path[:-1]:
                row = row[key]
            row[path[-1]] = value
            count += reject(verify.check, obj)
    for a in (
        [0, 0, 0, 0, 0],
        [0, 0, 0, 0, -1],
        [0, 0, 0, 0, "1/2"],
        [1, 0, 0, 0, 1],
        [0, 0, 0, 0, 1, 2],
        [0, 0, -1, 0, 2],
        [0, 0, "6/5", 0, "-1/5"],
        [1, 0, 3, 0, -3, 0, 1],
    ):
        count += reject(solve.create, {"coefficients": list(map(str, a)), "error": "0"})
    for j, blob in enumerate(['{"a":3,"a":7}', '{"x": NaN}', '{"x": 0.2}', "{}\n[]"]):
        p = d / f"bad-{j}"
        p.write_text(blob)
        count += reject(verify.read, p)
    obj = deepcopy(doc)
    obj["dual"] = []
    p = d / "never-written.json"
    count += reject(solve.save, p, obj)
    check(not p.exists(), "invalid save created a record")
    p = d / "untouched"
    p.write_bytes(b"existing record")
    count += reject(solve.save, p, doc)
    check(p.read_bytes() == b"existing record", "existing record changed")
    count += reject(verify.check, doc, study.request(3, "cheb", "0"))
    print(count, "malformed, altered, mismatched or conflicting inputs refused.")


def resume(d):
    rows = {
        "cheb-02.json": study.request(2, "cheb", "0"),
        "cheb-03.json": study.request(3, "cheb", "0"),
    }
    names = [*rows, "summary.csv"]
    model = d / "model"
    with redirect_stdout(StringIO()):
        study.run(model, rows, "generate")
        for subset in range(8):
            folder = d / f"c{subset}"
            folder.mkdir()
            for j, name in enumerate(names):
                if subset & (1 << j):
                    (folder / name).write_bytes((model / name).read_bytes())
            study.run(folder, rows, "resume")
            check(
                all(
                    (folder / name).read_bytes() == (model / name).read_bytes()
                    for name in names
                ),
                "resume changed bytes",
            )
        for j, name in enumerate(names[1:]):
            folder = d / f"broken{j}"
            folder.mkdir()
            p = folder / name
            p.write_bytes(b"wrong record")
            reject(study.run, folder, rows, "resume")
            check(list(folder.iterdir()) == [p], "resume wrote before preflight")
            check(p.read_bytes() == b"wrong record", "corrupt record changed")
    print("All eight resume subsets and both failed preflights passed.")


def main():
    source_signs()
    bounds()
    coefficient_tests()
    with TemporaryDirectory(ignore_cleanup_errors=True) as name:
        d = Path(name)
        malformed(d)
        resume(d)


if __name__ == "__main__":
    main()
