"""Construct integer witnesses for the Lean Gram checker.

Every Lean test recomputes the full matrix residual. The integer square
root is used only in this untrusted witness generator. It is possible
to provide any other factor satisfying the same checked inequalities.
"""
from __future__ import annotations
import argparse
from gzip import open as gzopen
from math import isqrt
from pathlib import Path
import json

WIDTH = 224
BIAS = 1 << (WIDTH - 1)
SCALE = 1 << 80
RESERVE = 1 << 109
RADIUS = 1 << 100
OFFSET = 1 << 99


def require(test, message):
    if not test:
        raise ValueError(message)


def encode(seq, bits):
    items = list(seq)
    require(all(type(x) is int and 0 <= x < 1 << bits for x in items), 'digit overflow')
    return sum(x << (i * bits) for i, x in enumerate(items))


def prepare(block, size=None):
    basis, tri = block
    m = len(basis)
    n = m if size is None else size
    require(0 < n <= m <= 128 and len(tri) == m, 'shape')
    require(all(len(row) == m-i for i, row in enumerate(tri)), 'triangular shape')
    H = [[tri[min(i, j)][abs(i-j)] * SCALE for j in range(n)] for i in range(n)]
    L = [[0] * n for _ in range(n)]
    for i in range(n):
        a = H[i][i] - sum(x*x for x in L[i][:i]) - RESERVE
        require(a > 0, f'nonpositive pivot {i}')
        L[i][i] = isqrt(a)
        for j in range(i+1, n):
            z = H[i][j] - sum(u*v for u, v in zip(L[i][:i], L[j][:i]))
            L[j][i] = z // L[i][i]
    residual = [[H[i][j] - sum(u*v for u, v in zip(L[i], L[j]))
                 - RESERVE * (i == j) for j in range(n)] for i in range(n)]
    require(all(-RADIUS <= a < RADIUS for r in residual for a in r), 'large residual')
    rows = [encode((x + BIAS for x in row), WIDTH) for row in H]
    cols = [encode((x + OFFSET for x in col), 100) for col in zip(*L)]
    index = WIDTH * (n+1)
    raw = encode(rows, index)
    row_mask = (1 << index) - 1
    entry_mask = (1 << WIDTH) - 1
    for i, hrow in enumerate(H):
        row = (raw >> (index * i)) & row_mask
        for j, y in enumerate(hrow):
            require(((row >> (WIDTH * j)) & entry_mask) - BIAS == y, 'matrix round trip')
    return rows, cols, H[0][0], max(abs(x) for row in residual for x in row)


def digits(seq):
    return '[\n  ' + ',\n  '.join(hex(t) for t in seq) + ']'


def lean(rows, cols, name, bad_delta=None):
    n = len(rows)
    text = f"""
namespace CQC.Cover.Packed.{name}

def rows : List ℕ := {digits(rows)}
def proofColumns : List ℕ := {digits(cols)}

theorem passed : valid {n} (entry {n} rows) (oriented {n} proofColumns) = true := by
  decide +kernel

theorem positive (z : Fin {n} → ℂ) :
    0 ≤ ∑ i, ∑ j, (decoded {n} (entry {n} rows) i j : ℝ) * (star (z i)*z j).re :=
  checked _ _ _ passed z
"""
    if bad_delta is not None:
        text += f"""
-- The first diagonal entry is changed to -1 in the unscaled matrix.
example : valid {n} (entry {n} rows - {bad_delta}) (oriented {n} proofColumns) = false := by
  decide +kernel
"""
    return text + f"""
#print axioms positive
end CQC.Cover.Packed.{name}
"""


def main():
    p = argparse.ArgumentParser()
    p.add_argument("file", type=Path)
    p.add_argument("block", type=int)
    p.add_argument("out", type=Path)
    p.add_argument("--limit", type=int)
    p.add_argument("--control", action="store_true")
    p.add_argument("--preamble", type=Path)
    a = p.parse_args()
    with gzopen(a.file, "rt", encoding="ascii") as fp:
        data = json.load(fp)
    require(a.file.stem == data["id"] and data["id"].isalnum(), "file id")
    require(0 <= a.block < len(data['forms']), 'block')
    rows, cols, pivot, radius = prepare(data["forms"][a.block], a.limit)
    suffix = f'First{a.limit}' if a.limit is not None else ''
    name = f'Gram{data["id"]}Block{a.block}{suffix}'
    code = lean(rows, cols, name, pivot + SCALE if a.control else None)
    start = a.preamble.read_text() if a.preamble else 'import CQC.GramPacked\n'
    a.out.write_text(start + '\nset_option maxRecDepth 12000\nset_option maxHeartbeats 10000000\n' + code)
    print(name, 'dimension', len(rows), 'max abs residual', radius, 'bytes', a.out.stat().st_size)


if __name__ == "__main__":
    main()
