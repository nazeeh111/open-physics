"""Exercise the grouped area rule and reject damaged copies of both real inputs."""

import gzip
import json
from fractions import Fraction as F

import check
import slabs


def polynomial(a, b, c):
    """Squared length with an affine positive square root."""
    assert a > 0 and a + b > 0 and a + c > 0
    terms = {(0, 0): a, (1, 0): b, (0, 1): c}
    row = {k: 0 for k in check.keys}
    for (i, j), x in terms.items():
        for (k, l), y in terms.items():
            row[i + k, j + l] += x * y
    return tuple(row[k] for k in check.keys), F(3 * a + b + c, 6 * 10**12)


def known():
    a = 10**12
    for refine in [False, True]:
        for count in (1, 3):
            rows = []
            exact = F()
            for i in range(count):
                row, value = polynomial(a + 123 * i, a // 100, -a // 200 + 100 * i)
                rows.append(row)
                exact += value
            lo, hi, _ = check.evaluate_group(rows, refine)
            assert lo <= exact <= hi
            print("enclosed affine lengths, order", 9 if refine else 6, "group size", count)


def reject(fn, name):
    try:
        fn()
    except AssertionError:
        print("rejected", name)
    else:
        raise AssertionError("accepted " + name)


def damaged():
    doc = json.loads(gzip.decompress((check.HERE / "base.json.gz").read_bytes()))
    doc["faces"][1][-1][0][2][0] += 1
    reject(lambda: check.s.mesh(doc), "a mismatched quadratic rim")
    data = json.loads((check.HERE / "slabs.json").read_text())
    data["pieces"][0][1][0][0] += 1
    reject(lambda: slabs.template(data, 0), "a mismatched side trace")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    known()
    damaged()
