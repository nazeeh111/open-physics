"""Positive, inconclusive and deliberately faulty inputs for the graph check."""
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
make = runpy.run_path(str(ROOT / "graph.py"))["certificate"]
verify = runpy.run_path(str(ROOT.parent / "audit" / "graph.py"))["verify"]


def demand(x, label):
    if not x:
        raise ArithmeticError(label)


def encode(x):
    return json.dumps(x, separators=(",", ":")).encode()


def check(data, reason, count=None):
    record = make(data)
    answer = verify(data, encode(record))
    demand(record["reason"] == reason and record.get("evaluations") == count, reason)
    target = "excluded" if reason in ("connected", "six_and_singular") else "inconclusive"
    demand(answer == record["status"] == target, "status")
    print(reason, record["columns"], len(record["edges"]), count, flush=True)
    return record


def shell(b, k):
    return {b+format(i, "06b"): 1 for i in range(64) if i.bit_count() == k}


def dense(matrix):
    return {"rows": [[v.get(format(i, "07b"), 0) for v in matrix] for i in range(128)]}


def transform(cols):
    """Apply seven distinct invertible local changes, with complex coefficients."""
    def multiply(v, w):
        x, y = v
        a, b = w
        return x*a-y*b, x*b+y*a

    def act(col):
        v = {i: (col.get(format(i, "07b"), 0), 0) for i in range(128)}
        for k in range(7):
            a, b = (1, k+1), (2, -1)
            c, d = (k+2, 0), (1, 1)
            demand(multiply(a, d) != multiply(b, c), "singular test matrix")
            mat = [[a, b], [c, d]]
            step = 1 << k
            out = {}
            for i in v:
                p, q = mat[int(bool(i & step))]
                out[i] = tuple(x+y for x, y in zip(multiply(p, v[i & ~step]), multiply(q, v[i | step])))
            v = out
        return {"".join(format(i, "07b")[j] for j in [2, 3, 1, 0, 6, 4, 5]):
                [str(Fraction(x, 7)), str(Fraction(y, 7))] for i, (x, y) in v.items()}
    return [act(v) for v in cols]


def rejected(func, *args):
    try:
        func(*args)
    except ValueError:
        return 1
    raise ArithmeticError("missed a faulty record")


def run():
    data = (ROOT / "example.json").read_bytes()
    first = check(data, "six_and_singular", 35)
    cols = json.loads(data)["columns"]
    demand(first["joint_pair_ranks"][:6] == [4]*6, "the moving pair must lack a common bra")
    check(encode(dense(transform(cols))), "six_and_singular", 35)
    check(encode({"columns": cols+[cols[1], cols[0]]}), "six_and_singular", 35)
    states = [shell("0", t) for t in range(7)]+[shell("1", 0)]
    check(encode({"columns": states}), "six_and_singular", 330)
    # Distinct supports on the two hub slices give full joining rank only after addition.
    example = [shell("0", 1), shell("1", 4)]
    bad = encode({"columns": example})
    other = check(bad, "rank_four_found", 2)
    check(encode({"columns": transform(example)}), "rank_four_found", 2)
    symmetric = [{format(i, "07b"): 1 for i in range(128) if i.bit_count() == k} for k in range(8)]
    check(encode({"columns": symmetric}), "connected")
    check(encode(dense(transform(symmetric))), "connected")
    check(encode({"columns": [{"0000000": 1}]}), "connected")
    check(encode({"columns": [{"0000000": 1, "1111111": [1, 3]}]}), "connected")
    # Independent free bits and a common fixed factor exercise the no-edge rank-two branch.
    check(encode({"columns": [{format(i, "07b"): 1} for i in range(8)]}), "no_common_six")
    y = (2, 1)
    for _ in range(7):
        a, b = y
        y = (a*a-b*b, 2*a*b)
    scaled = [{k: list(y) for k in v} for v in cols]
    check(encode(dense(scaled)), "six_and_singular", 35)
    # The only full-rank sum uses all four distinct retained columns.
    def power(bit, re, im):
        entries = [(1, 0)]
        for _ in range(6):
            x, y = entries[-1]
            entries.append((re*x-im*y, re*y+im*x))
        return {bit+format(i, "06b"): entries[i.bit_count()] for i in range(64)}

    example = [power("0", 0, 0), {"0000000": ["-2/3", "5/7"]}, power("0", 1, 0),
               power("1", 0, 1), power("1", 2, 1)]
    mixed = encode({"columns": example})
    record = check(mixed, "rank_four_found", 15)
    demand(record["basis_indices"] == [0, 2, 3, 4] and record["sample"] == [0, 1, 2, 3],
           "the four distinct terms")
    # An allowed input can produce a much larger coefficient in the certificate.
    state = {format(1 << i, "07b"): 1 for i in range(7)}
    state["1000000"] = [10**550, 1]
    big = encode({"columns": [state]})
    large = check(big, "connected")
    demand(large["edges"][0][2][1][0] == hex(10**1100+1), "large positive coefficient")
    demand(large["edges"][0][2][2][0] == hex(-10**550), "large negative coefficient")
    failures = 0
    for v in ["0x01", "0x1", "+0xFE", hex(10**1100+2), False]:
        edit = deepcopy(large)
        edit["edges"][0][2][1][0] = v
        failures += rejected(verify, big, encode(edit))
    for edit in [dict(evaluations=14), dict(sample=[0, 2, 3, 4]), dict(status="excluded")]:
        failures += rejected(verify, mixed, encode(record | edit))
    for rec, source in [(first, data), (other, bad)]:
        for key, val in [("evaluations", -1), ("input_sha256", ""), ("columns", True),
                         ("edges", rec["edges"][:-1]), ("components", []),
                         ("status", "accepted"), ("reason", "unknown"), ("joint_pair_ranks", []),
                         ("format", 1.0), ("basis_indices", [1]), ("sample", []), ("pair", [1, 2])]:
            failures += rejected(verify, source, encode({**rec, key: val}))
        for wrong in [[[0, 0]]*4, [[1, 0], [0, 0], [0, 0], [1, 0]], [[0, 1]]*3]:
            edit = deepcopy(rec)
            edit["edges"][0][2] = wrong
            failures += rejected(verify, source, encode(edit))
    failures += rejected(verify, data+b" ", encode(first))
    failures += rejected(verify, data, b'{"format":1,'+encode(first)[1:])
    blanks = [b'{}', b'{"rows":[]}', b'{"columns":[{}]}', b'{"columns":[],"columns":[]}',
              b'{"columns":[{"0000000":1,"0000000":1}]}', b'{"rows":[[2]]}', b'{"columns":[{"10":1}]}']
    for v in [True, 2.5, "1/0", "1/-4", "0.3", [1], None, {}, "infinity", [2, False]]:
        blanks.append(encode({"columns": [{"0000000": v}]}))
    for raw in blanks:
        failures += rejected(make, raw)
        failures += rejected(verify, raw, encode(first | {"input_sha256": sha256(raw).hexdigest()}))
    print("Rejected", failures, "faulty inputs or records.")


if __name__ == "__main__":
    run()
