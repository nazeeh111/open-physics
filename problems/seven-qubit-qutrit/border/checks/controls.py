"""End-to-end checks, including transformed families and records that must fail."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / name)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


P = load("checks/plane.py")
V = load("audit/plane.py")


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def refused(f):
    try:
        f()
    except ValueError:
        return
    raise ArithmeticError("a corrupted input or record was accepted")


def dump(x):
    return json.dumps(x, separators=(",", ":")).encode("ascii")


def sample(data, sizes, joint, outcome):
    rec = P.certificate(data)
    require(rec["individual_ranks"] == sizes and rec["joint_rank"] == joint, rec)
    require(rec["status"] == outcome and V.verify(data, dump(rec)) == outcome, "status")
    print(outcome, sizes, joint, rec["spin_rank"], flush=True)
    return rec


def projective():
    # A real integer vector times 2+i can make an integer-gcd-only
    # Gaussian elimination grow exponentially. Also check nonconstant phases.
    m = [1+(j*j+13*j) % 17 for j in range(128)]
    original = {i: (t, 0) for i, t in enumerate(m)}
    changing = {i: (t, (7*i*i+i) % 31) for i, t in enumerate(m)}
    for column in (original, changing):
        normal = V.primitive(column)
        for phase in ((2, 1), (0, -1), (-3, 4), (7, 11), (-17, 0)):
            rotated = {k: V.multiply(v, phase) for k, v in column.items()}
            require(V.primitive(rotated) == normal, "Gaussian scalar invariance")
    scaled = dump({"rows": [[[2*t, t], int(j == 0), int(j == 127)] for j, t in enumerate(m)]})
    sample(scaled, [124, 29, 29], 179, "excluded")
    cut = [{j//8: (m[j], 0) for j in range(k, 128, 8)} for k in range(8)]
    require(P.rank(cut) == V.dim(cut) == 8, "three-site flattening of the dense state")
    # All three states in this second family factor off the last two bits.
    # Force the verifier to process a large common non-real scale.
    c, d = 1, 0
    for _ in range(127):
        c, d = 2*c-d, c+2*d
    def scaled_entry(a):
        return [c*a, d*a]
    other = dump({"rows": [[scaled_entry(m[j % 32]), scaled_entry(int(j == 0)),
                            scaled_entry(int(j == 127))] for j in range(128)]})
    sample(other, [65, 29, 29], 120, "excluded")
    print("Compared ten rescalings and two dense cases, including (2+i)^127", flush=True)


def test():
    source = ROOT / "checks/example.json"
    data = source.read_bytes()
    rec = sample(data, [34, 29, 29], 89, "excluded")
    # This family reaches border rank four. Across {0,2,3} | {1,4,5,6},
    # take the sum of the three columns and compute the flattening rank.
    first, second, third = P.parse(data)
    m = {}
    for bit in range(128):
        number = sum(w.get(bit, (0, 0))[0] for w in (first, second, third))
        m.setdefault(bit & 13, {})[bit & 114] = (number, 0)
    require(P.rank(list(m.values())) == 4, "flattening")
    check = subprocess.run([sys.executable, "-IB", "checks/plane.py", str(source)],
                           cwd=ROOT, stdout=subprocess.PIPE, check=True)
    second_check = subprocess.run([sys.executable, "-IB", "audit/plane.py", str(source), "-"],
                                  input=check.stdout, cwd=ROOT, stdout=subprocess.PIPE, check=True)
    require(json.loads(check.stdout) == rec and second_check.stdout.strip() ==
            b"Verified result excluded", "stream")
    # Site 0 receives the nonunitary [[1,i],[0,2]]. Scale another
    # column by a non-real rational and exchange sites 1 and 2.
    ordered = []
    for j in range(128):
        row = []
        for k, w in enumerate((first, second, third)):
            t = (j & ~6) | ((j & 2) << 1) | ((j & 4) >> 1)
            a = w.get(t & ~1, (0, 0))[0]
            b = w.get(t | 1, (0, 0))[0]
            r, s = (2*b, 0) if t & 1 else (a, b)
            row.append([str(-s)+"/7", str(r)+"/7"] if k == 1 else [r, s])
        ordered.append(row)
    transformed = sample(dump({"rows": ordered}), [34, 29, 29], 89, "excluded")
    require(rec["product_cuts"][0] == [0, 1] and transformed["product_cuts"][0] == [0, 2], "site labels")
    alternate = json.loads(data)
    alternate["columns"][0] = {format(1 << j, "07b")[::-1]: j+1 for j in range(7)}
    sample(dump(alternate), [50, 29, 29], 105, "coordinate_subspace")
    alternate["columns"][0] = dict.fromkeys(alternate["columns"][0], 1)
    sample(dump(alternate), [50, 29, 29], 104, "undecided")
    close = {"columns": [{s: 1} for s in ("0000000", "0000001", "0000010")]}
    bad = P.certificate(dump(close))
    require(bad["spin_rank"] == 0 and V.verify(dump(close), dump(bad)) == "undecided",
            "close controls")
    # Direct checks of Bilinear J orientation and complex linearity.
    for i in range(128):
        a = {i: (1, 2)}
        b = {i ^ 127: (3, 4)}
        require(P.alternating(a, b) == ((-1)**i.bit_count()*-5, (-1)**i.bit_count()*10),
                "bilinearity")
    rejected = 0
    for key, wrong in (("joint_rank", 88), ("status", "undecided"), ("input_sha256", "0"*64),
                       ("product_cuts", [[0, 2]]*3), ("individual_ranks", [29]*3),
                       ("spin_rank", 2), ("relation_dimension", 4), ("extra", 0)):
        changed = deepcopy(rec)
        changed[key] = wrong
        refused(lambda: V.verify(data, dump(changed)))
        rejected += 1
    refused(lambda: V.verify(data+b" ", dump(rec)))
    refused(lambda: V.verify(dump(close), dump({**bad, "status": "excluded"})))
    refused(lambda: V.verify(data, b'{"status":"excluded",'+dump(rec)[1:]))
    rejected += 3
    for invalid in (b"{}", b'{"columns":[],"columns":[]}', b'{"rows":[[0,1,2]]}',
                    dump({"columns": [{"0": 1}]*3}),
                    dump({"columns": [{"0000000": 1}]*3}),
                    dump({"columns": [{}, {}, {}]}),
                    *(dump({"columns": [{"0000000": value}, {"0000001": 1}, {"0000010": 1}]})
                      for value in (1.1, True, "", "2/0", "0.2", [1], [1, 2, 3], None))):
        refused(lambda: P.certificate(invalid))
        refused(lambda: V.verify(invalid, dump(rec)))
        rejected += 2
    projective()
    print("Two commands verified the rank-four example. Rejections", rejected)


if __name__ == "__main__":
    test()
