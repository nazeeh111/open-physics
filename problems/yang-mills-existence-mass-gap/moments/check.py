"""Check a finite moment certificate using only the original question and rational arithmetic."""

import argparse
import hashlib
import json
import re
import sys
from fractions import Fraction as Q
from pathlib import Path

FORMAT = "positive-moments/1"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def diagnostic(error):
    """Distinguish conversion failures from mathematical exclusions."""
    if isinstance(error, ValueError) and "integer string conversion" in str(error):
        return (
            f"Integer conversion limit reached ({sys.get_int_max_str_digits()} digits). "
            "Even short inputs can generate long "
            "certificate entries. No verdict. See moments/README.md for a bounded "
            "per-process -X int_max_str_digits setting on both commands."
        )
    return str(error)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON field")
    return obj


def read(path):
    def invalid(_):
        raise ValueError("use JSON integers or quoted fractions such as 3/8")

    data = sys.stdin.buffer.read() if path == "-" else Path(path).read_bytes()
    return json.loads(
        data, object_pairs_hook=unique, parse_float=invalid, parse_constant=invalid
    )


def number(value):
    if type(value) is int:
        return Q(value)
    require(
        type(value) is str
        and re.fullmatch(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?", value),
        "expected a signed integer or a fraction with positive denominator",
    )
    return Q(value)


def vector(values, size):
    require(type(values) is list and len(values) == size, "wrong vector length")
    return [number(x) for x in values]


def question(raw):
    require(
        type(raw) is dict
        and {"moments", "cutoff"}
        <= raw.keys()
        <= {"moments", "cutoff", "tail_sum", "bits"},
        "expected moments and cutoff, optionally tail_sum and bits",
    )
    data = raw["moments"]
    require(
        type(data) is list and 1 <= len(data) <= 24,
        "supply 1 to 24 consecutive moments from order zero",
    )
    moments = vector(data, len(data))
    cap = number(raw["cutoff"])
    require(0 <= cap <= 1, "cutoff must lie in [0,1]")
    tail = None
    if "tail_sum" in raw:
        require(cap < 1, "tail_sum requires a cutoff strictly below one")
        tail = number(raw["tail_sum"])
    bits = raw.get("bits", 0)
    require(
        type(bits) is int and 0 <= bits <= 48, "bits must be an integer from 0 to 48"
    )
    return moments, cap, tail, bits


def digest(raw):
    return hashlib.sha256(
        json.dumps(raw, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def positive(matrix, label):
    """Check positive semidefiniteness and count the nonzero Schur pivots."""
    require(
        all(
            list(row) == list(col)
            for row, col in zip(matrix, zip(*matrix), strict=True)
        ),
        label + " is not symmetric",
    )
    rank = 0
    while matrix:
        pivot, *row = matrix[0]
        require(
            pivot >= 0 and (pivot or not any(row)), label + " has a negative direction"
        )
        rest = [line[1:] for line in matrix[1:]]
        if pivot:
            rank += 1
            for i, u in enumerate(row):
                for j, v in enumerate(row):
                    rest[i][j] -= u * v / pivot
        matrix = rest
    return rank


def support_moments(moments, tail):
    """Derive the operator moments from the original request, never from the packet."""
    if tail is None:
        return moments
    return [moments[0] + tail] + [
        tail - sum(moments[1:k]) for k in range(1, len(moments) + 1)
    ]


def realize(proof, moments, tail, cap):
    require(
        type(proof) is dict and set(proof) == {"at", "weights", "operator", "start"},
        "expected a transfer realization",
    )
    at = number(proof["at"])
    require(0 <= at <= cap, "realization outside the requested support")
    weights = proof["weights"]
    count = len(moments) + (tail is not None)
    require(
        type(weights) is list and len(weights) <= (count + 1) // 2,
        "invalid realization size",
    )
    size = len(weights)
    weights = vector(weights, size)
    require(all(w > 0 for w in weights), "inner product weights must be positive")
    rows = proof["operator"]
    require(type(rows) is list and len(rows) == size, "operator must be square")
    operator = [vector(row, size) for row in rows]
    start = vector(proof["start"], size)
    gram_t = [[weights[i] * x for x in row] for i, row in enumerate(operator)]
    positive(gram_t, "weighted operator")
    positive(
        [
            [at * weights[i] * (i == j) - x for j, x in enumerate(row)]
            for i, row in enumerate(gram_t)
        ],
        "weighted cutoff minus operator",
    )

    def dot(a, b):
        return sum((x * y for x, y in zip(a, b, strict=True)), Q(0))

    dual = [w * x for w, x in zip(weights, start, strict=True)]
    observed, v = [], start
    for _ in range(count):
        observed.append(dot(dual, v))
        v = [dot(row, v) for row in operator]
    if tail is not None:
        # The operator represents nu. Check the original mu = (1-x) nu directly.
        require(observed[1] == tail, "tail sum mismatch")
        observed = [observed[i] - observed[i + 1] for i in range(len(moments))]
    require(observed == moments, "realization does not reproduce the supplied moments")
    return at, size


def exclude(proof, moments, tail):
    require(
        type(proof) is dict and set(proof) == {"at", "factor", "polynomial", "pairing"},
        "expected a polynomial exclusion",
    )
    at = number(proof["at"])
    require(at >= 0, "negative exclusion endpoint")
    factors = {"one": [1], "x": [0, 1], "r-x": [at, -1], "x(r-x)": [0, at, -1]}
    require(
        type(proof["factor"]) is str and proof["factor"] in factors,
        "unknown polynomial factor",
    )
    factor = factors[proof["factor"]]
    coef = proof["polynomial"]
    require(type(coef) is list and coef, "empty polynomial")
    length = 2 * (len(coef) - 1) + len(factor)
    require(
        length <= len(moments) + (tail is not None), "polynomial exceeds supplied order"
    )
    coef = vector(coef, len(coef))
    # Expand g(x)p(x)^2 directly. No matrix construction from the producer is used.
    expanded = [Q(0)] * length
    for i, a in enumerate(coef):
        for j, b in enumerate(coef):
            for k, c in enumerate(factor):
                expanded[i + j + k] += a * b * c
    y = support_moments(moments, tail)
    pairing = sum(c * y[i] for i, c in enumerate(expanded))
    require(
        pairing < 0 and pairing == number(proof["pairing"]),
        "no verified negative pairing",
    )
    return at


def verify(raw, packet):
    moments, cap, tail, bits = question(raw)
    require(
        type(packet) is dict
        and set(packet)
        == {"format", "request_sha256", "status", "exclusion", "realization"},
        "incorrect certificate fields",
    )
    require(
        packet["format"] == FORMAT and packet["request_sha256"] == digest(raw),
        "different certificate format or original request",
    )
    status = packet["status"]
    lower, upper = packet["exclusion"], packet["realization"]
    if status == "excluded":
        require(
            upper is None and exclude(lower, moments, tail) == cap,
            "exclusion must apply at the requested cutoff",
        )
        return {"status": status, "excluded_through": str(cap)}
    require(status == "compatible", "unknown status")
    hi, size = realize(upper, moments, tail, cap)
    # This Hankel matrix is the Gram matrix of v, Tv, ... . Its size
    # is at least the ambient dimension, so it captures the entire cyclic span.
    y = support_moments(moments, tail)
    h = (len(y) + 1) // 2
    rank = positive([y[i : i + h] for i in range(h)], "moment matrix")
    require(rank <= size, "realization smaller than the moment rank")
    result = {
        "status": status,
        "realized_at": str(hi),
        "dimension": size,
        "moment_rank": rank,
    }
    if lower is not None:
        lo = exclude(lower, moments, tail)
        require(lo < hi and hi - lo <= cap / 2**bits, "invalid endpoint bracket")
        result["excluded_through"] = str(lo)
    else:
        require(bits == 0 or hi == 0, "missing lower endpoint witness")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("question", help="original exact input JSON")
    parser.add_argument("certificate", help="certificate JSON file, or - for stdin")
    args = parser.parse_args()
    try:
        raw = read(args.question)
        result = verify(raw, read(args.certificate))
        result.update(
            scope="finite scalar moments",
            order=len(raw["moments"]) - 1,
            request_sha256=digest(raw),
        )
    except (ValueError, OSError, ArithmeticError, RecursionError) as error:
        parser.error(diagnostic(error))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
