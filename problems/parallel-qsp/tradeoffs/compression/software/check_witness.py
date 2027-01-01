"""Exercise the compressed family CLI. Check each moderate bracket by exact powers."""

import json
import sys
from fractions import Fraction as F
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
CLI = [sys.executable, "-BSO", str(BASE / "witness.py")]


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def arguments(n, radius, bits):
    return [*CLI, str(n), str(radius), "--bits", str(bits)]


def check_example(n, radius, bits):
    status = run(arguments(n, radius, bits), check=True, capture_output=True)
    data = json.loads(status.stdout)
    lo, hi = (F(a, 2**bits) for a in data["a_numerators"])
    target = F(n - 1, 1 + radius**2)
    require(hi - lo == F(1, 2**bits), "bracket width")
    if n < 10000:

        def value(a):
            return ((radius**2 + (1 + a) ** 2) / (radius**2 + (1 - a) ** 2)) ** (n - 1)

        require(value(lo) < target**2 < value(hi), "power comparison")
    require(data["cost"]["base"] == [target.numerator, target.denominator], "base")
    exponent = F(*data["cost"]["power"])
    choices = (n // 2, n - n // 2)
    require(exponent == min(F(d, n - 1) for d in choices), "optimal exponent")
    require(
        data["marked_factor"]["shifted"] + data["other_factor"]["shifted"] == n - 1,
        "multiplicity",
    )
    return data


def main():
    case = BASE.parent / "cases" / "height14.json"
    argv = arguments(986, 14, 35)
    run([*argv, "--check", str(case)], check=True, capture_output=True)
    ref = case.read_text(encoding="utf-8")
    require(json.loads(ref) == check_example(986, 14, 35), "stored example")
    for n in (789, 790, 987, 2048, 4097):
        check_example(n, 14, 24)
    check_example(1 + 257 * (1 + 2**128), 2**64, 64)
    altered = []
    for key, field, wrong in (
        ("cost", "power", [2, 5]),
        ("marked_factor", "minus_one", 0),
        ("other_factor", "shifted", 492),
        ("marked_factor", "minus_one", True),
    ):
        data = json.loads(ref)
        data[key][field] = wrong
        altered.append(json.dumps(data))
    for badpair in ([0, 1], [0, 2], [-1, 0], None):
        data = json.loads(ref)
        data["a_numerators"] = badpair
        altered.append(json.dumps(data))
    altered.extend(
        [
            ref.replace("{", '{"degree":986,', 1),
            "[]",
            '{"bits": 4}',
            ref.replace("986", "987"),
        ]
    )
    with TemporaryDirectory(prefix="distant-check-") as tmp:
        path = Path(tmp) / "changed.json"
        for blob in altered:
            path.write_text(blob, encoding="utf-8")
            result = run(
                [*argv, "--check", str(path)], capture_output=True, check=False
            )
            require(
                result.returncode == 2
                and b"error:" in result.stderr
                and b"Traceback" not in result.stderr,
                "malformed input",
            )
    print(
        f"7 successful examples, 6 independent power brackets and {len(altered)} rejections."
    )


if __name__ == "__main__":
    main()
