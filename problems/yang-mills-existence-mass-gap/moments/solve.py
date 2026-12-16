"""Produce and check an exact finite scalar moment certificate. No inference about a field theory."""

import argparse
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), Q(0))


def orthogonalize(matrix):
    """Return an orthogonal basis modulo the kernel or a vector of negative square."""
    basis = []
    for i in range(len(matrix)):
        v = [Q(i == j) for j in range(len(matrix))]
        for p, image, norm in basis:
            multiple = image[i] / norm
            v = [x - multiple * y for x, y in zip(v, p, strict=True)]
        image = [dot(row, v) for row in matrix]
        norm = dot(v, image)
        if norm < 0:
            return None, v
        if not norm:
            for j, cross in enumerate(image):
                if cross:
                    # This null vector is not in the kernel. Give square -1.
                    a = (matrix[j][j] + 1) / (2 * cross)
                    return None, [Q(k == j) - a * x for k, x in enumerate(v)]
        else:
            basis.append((v, image, norm))
    return basis, None


def hankel(m, size, offset=0):
    return [m[i + offset : i + offset + size] for i in range(size)]


def matrices(m, cap):
    d = (len(m) - 1) // 2
    odd = (len(m) - 1) % 2 == 1
    h = hankel(m, d + 1)
    b = hankel(m, d + 1 if odd else d, 1)
    yield "one", h
    yield "x", b
    left, right = (h, b) if odd else (b, hankel(m, d, 2))
    yield (
        "r-x" if odd else "x(r-x)",
        [
            [cap * a - b for a, b in zip(row, other, strict=True)]
            for row, other in zip(left, right, strict=True)
        ],
    )


def at_cutoff(m, cap):
    bases = {}
    for factor, matrix in matrices(m, cap):
        basis, witness = orthogonalize(matrix)
        if witness is not None:
            pairing = dot(witness, [dot(row, witness) for row in matrix])
            return {
                "at": str(cap),
                "factor": factor,
                "polynomial": list(map(str, witness)),
                "pairing": str(pairing),
            }, None
        bases[factor] = basis

    # Extend even order by the least possible last entry of the shifted form.
    d = (len(m) - 1) // 2
    if len(m) % 2:
        cross = m[d + 1 :]
        last = sum((dot(p, cross) ** 2 / norm for p, _, norm in bases["x"]), Q(0))
        m = [*m, last]
    shift = hankel(m, d + 1, 1)
    basis = bases["one"]
    images = [[dot(row, v) for row in shift] for v, _, _ in basis]
    return None, {
        "at": str(cap),
        "weights": [str(norm) for _, _, norm in basis],
        "start": [str(image[0] / norm) for _, image, norm in basis],
        "operator": [[str(dot(v, w) / norm) for w in images] for v, _, norm in basis],
    }


def solve(raw):
    data, cap, tail, bits = check.question(raw)
    m = data
    if tail is not None:
        m = [data[0] + tail]
        for moment in data:
            m.append(m[-1] - moment)
    lower, upper = at_cutoff(m, cap)
    if upper is not None and bits and cap:
        lower, zero = at_cutoff(m, Q(0))
        if zero is not None:
            upper = zero
        else:
            lo, hi = Q(0), cap
            for _ in range(bits):
                mid = (lo + hi) / 2
                negative, positive = at_cutoff(m, mid)
                if negative is not None:
                    lo, lower = mid, negative
                else:
                    hi, upper = mid, positive
    packet = {
        "format": check.FORMAT,
        "request_sha256": check.digest(raw),
        "status": "compatible" if upper is not None else "excluded",
        "exclusion": lower,
        "realization": upper,
    }
    summary = check.verify(raw, packet)
    if upper is not None:
        check.require(
            summary["moment_rank"] == summary["dimension"],
            "constructed realization is not cyclic",
        )
    return packet


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("question", help="input JSON file or - for standard input")
    args = parser.parse_args()
    try:
        result = solve(check.read(args.question))
        print(json.dumps(result, indent=2))
    except (ValueError, OSError, ArithmeticError, RecursionError) as error:
        parser.error(check.diagnostic(error))
