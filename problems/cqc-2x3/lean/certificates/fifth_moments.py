"""Independent convolution and full-matrix tests for the forward unrestricted moment block."""
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
import argparse

sys.path.insert(0, str(Path(__file__).resolve().parent))
from read_tiles import check, load_inputs
from corner_moments import make, positive


M = 10**8
A = 10**13


def product(*pairs):
    out = [1]
    for lo, hi in pairs:
        out = [lo*i + hi*j for i, j in zip([*out, 0], [0, *out])]
    return out


def catalogue(root):
    data = {}
    for line in (root/"inputs.sha256").read_text().splitlines():
        key, path = line.split("  ", 1)
        if not path.startswith(("anc/grams/T", "anc/grams/U")):
            continue
        source = root / path[4:]
        payload = source.read_bytes()
        check(sha256(payload).hexdigest() == key, path)
        entry = json.loads(gzip.decompress(payload))
        name = entry["id"]
        check(source.stem == name and name not in data, path)
        check(entry["common"] == A and len(entry["coefficients"]) == 23, name)
        check(len(entry["bounds"]) == 1 and 0 <= entry["bounds"][0] < M, name)
        check(entry["coefficients"][22] >= 0, "mixed coefficient " + name)
        data[name] = entry
    check(len(data) == 33, "unrestricted catalogue")
    return data


def parts(data, atoms, v, lo, hi):
    a = b = 0
    for j, tag in enumerate(atoms):
        p = data[tag]["bounds"][0]
        # D(1,5) has index 12 in the list of 14 entries after the 8 entries of N.
        c = data[tag]["coefficients"][20]
        d = v[3*j+2]
        check(d >= 0, "negative diagonal")
        if p <= lo:
            a += d*c*(M+p)**2
        else:
            check(hi <= p or d == 0, "interior active pivot")
            b += d*c*(M-p)**2
    return a, b


def edge(data, atoms, vertices, lo, hi):
    plus, minus, one = (M+lo, M+hi), (M-lo, M-hi), (1, 1)
    ab = [parts(data, atoms, v, lo, hi) for v in vertices]
    raw = [v[-47:] for v in vertices]
    first = product([a for a, _ in ab], minus, minus, one, one)
    second = product([b for _, b in ab], plus, plus, one, one)
    polys = [product(pair, plus, plus, minus, minus) for pair in zip(*raw)]
    for i in range(6):
        v = [237*A*p[i] for p in polys]
        w = 300*(first[i]+second[i])-79*A*polys[10][i]
        yield v[0], v[8:22]+[w, v[22], 0, 0]


def run(folder):
    data = catalogue(folder.parent)
    counts = Counter()
    rectangles = 0
    for tag, group in load_inputs(folder):
        if tag[0] != "U":
            continue
        for n, (box, vertices) in enumerate(group["rectangles"], 1):
            _, _, lo, hi = box
            check(0 < lo < hi < M and len(vertices) == 4, tag)
            rectangles += 1
            for side in (0, 1):
                ends = vertices[2*side:2*side+2]
                for i, (height, coefficients) in enumerate(edge(data, group["atoms"], ends, lo, hi)):
                    check(height > 0, "height")
                    for s in (-1, 1):
                        mat = make(height, coefficients, s)
                        check(positive(mat), f"{tag} {n} {side} {i} {s}")
                        counts[s] += 1
                        if counts[s] == 1:
                            mat[0][0] = 0
                            check(not positive(mat), "altered first diagonal")
    check(rectangles == 481 and counts == Counter({-1:5772, 1:5772}), "test count")
    print("Checked", len(data), "nonnegative mixed coefficients")
    print("Checked", rectangles, "rectangles,", 2*rectangles, "edges,", sum(counts.values()),
          "positive definite signed matrices")
    print("Rejected both altered controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tiles", type=Path)
    run(parser.parse_args().tiles)
