"""Complex gate and orientation tests. Requires NumPy and qubit_cross.py."""
from pathlib import Path
from itertools import product
from hashlib import sha256
from fractions import Fraction
import gzip
import json
import runpy
import numpy as np

if not __debug__:
    raise SystemExit("Use Python without -O")

audit = runpy.run_path(str(Path(__file__).with_name("qubit_cross.py")))
raw = Path(__file__).with_name("qubit.json.gz").read_bytes()
assert sha256(raw).hexdigest() == "c4de601cfe2a59c3c60cd7cb857b44db0e0aeaf8b7c8ff3eb7c74a0212c395e0"
cert = json.loads(gzip.decompress(raw))
rng = np.random.default_rng(2912)
indices = range(4)


def random_unitary(n):
    return np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]


def insertions(labels, mask, cosine=None):
    # Inverse gate with physical output columns in computational order.
    size = len(labels)
    output_bit = (np.arange(size) // (size // 4) & mask) != 0
    labels = np.asarray(labels, dtype=bool)
    gate = np.zeros((size, size), dtype=complex)
    rows = [(labels == b).nonzero()[0] for b in (0, 1)]
    cols = [(output_bit == b).nonzero()[0] for b in (0, 1)]
    first = random_unitary(size // 2)
    if cosine is None:
        second = random_unitary(size // 2)
        p = np.outer(first[0].conj(), first[0])
        q = np.outer(second[0].conj(), second[0])
        if size > 4:
            # The two residual outcomes really are incompatible.
            assert np.linalg.norm(p @ q - q @ p) > 1e-8
    else:
        a = np.sqrt((1 + cosine) / 2)
        b = np.sqrt((1 - cosine) / 2) * np.exp(2j * np.pi * rng.random())
        second = np.array([[a, b], [-b.conjugate(), a]]) @ first
        z = np.diag([1, -1])
        z0 = first.conj().T @ z @ first
        z1 = second.conj().T @ z @ second
        assert np.linalg.norm(z0 @ z1 + z1 @ z0 - 2 * cosine * np.eye(2)) < 1e-12
    gate[np.ix_(rows[0], cols[0])] = first
    gate[np.ix_(rows[1], cols[1])] = second
    assert np.linalg.norm(gate.conj().T @ gate - np.eye(size)) < 1e-12
    assert np.linalg.norm(gate[:, output_bit] @ gate[:, output_bit].conj().T - np.diag(labels)) < 1e-12
    return gate


def contraction(alice, bob):
    # Directly insert computational outputs selected by the question bits.
    # Each term is twice the Bell insertion in one referee cell.
    def selected(gate, mask, cell):
        values = np.arange(len(gate)) // (len(gate) // 4)
        return gate[:, ((values ^ cell) & mask) == 0]
    t = np.stack([np.column_stack([
        np.kron(selected(alice[r], 3 ^ r, cell), selected(bob[r], r, cell))
        for r in indices]) for cell in indices])
    gram = sum(a.conj().T @ a for a in t)
    n = len(gram) // 4
    for r in indices:
        x = slice(n * r, n * (r + 1))
        assert np.linalg.norm(gram[x, x] - 4 * np.eye(n)) < 1e-12
    return t, gram, np.linalg.eigvalsh(gram)[-1] / 16


def symmetries(alice, bob, baseline):
    for k, permutation in enumerate(audit["group"]):
        def transform(gates):
            d = len(gates[0]) // 4
            inverse = np.argsort([d * x + e for x in permutation for e in range(d)])
            order = (0, 2, 1, 3) if k >= 4 else (0, 1, 2, 3)
            return [gates[r][np.ix_(inverse, inverse)] for r in order]
        a, b = transform(alice), transform(bob)
        assert abs(contraction(a, b)[-1] - baseline) < 1e-12
        assert abs(contraction(b[::-1], a[::-1])[-1] - baseline) < 1e-12


def exercise(fg, angles, ns, fixed, test_symmetries):
    dim = 4 if fixed is None else 1
    # For dim=4 every (y,b,d) appears as an actual joint outcome.
    bd = [divmod(e if fixed is None else audit["paired"](fixed, y), 2)
          for y in indices for e in range(dim)]
    alice = [np.eye(4), insertions(audit["truth"][fg[0]], 2, angles[0]),
             insertions(audit["truth"][fg[1]], 1, angles[1]), random_unitary(4)]
    bob = [random_unitary(4 * dim), insertions([d for _, d in bd], 1),
           insertions([b for b, _ in bd], 2), np.eye(4 * dim)]
    table, gram, score = contraction(alice, bob)
    if test_symmetries:
        symmetries(alice, bob, score)
    c = audit["charges"](fg, fixed, ns)
    charges = np.zeros_like(gram)
    n = 4 * dim
    sectors = [(x, y, *bd[y*dim+e]) for x, y, e in product(indices, indices, range(dim))]
    cells = np.array([(x, 2*audit["truth"][fg[0]][x] + d,
                       2*b + audit["truth"][fg[1]][x], y) for x, y, b, d in sectors])
    cap = (51568000-111 if fixed is None and fg == (2, 2) else 51264000-6245) / 1e7
    for r in indices:
        block = slice(n * r, n * (r + 1))
        prices = np.array([c[(r, *s)] for s in sectors]) / 1e7
        for cell in indices:
            amp = table[cell, :, block]
            assert np.linalg.norm(amp[cells[:, r] != cell]) < 1e-12
            charges[block, block] += amp.conj().T @ (prices[:, None] * amp)
        # Tests each branch on every residual vector for these gates.
        assert np.linalg.eigvalsh(charges[block, block])[-1] <= cap + 1e-11
    assert np.linalg.eigvalsh(charges + 4 * np.eye(len(gram)) - gram)[0] > -1e-11
    assert score <= (4 + cap) / 16 + 1e-11


seen, tests = set(), 0
for f, g, a, b, c, d, _, ns in cert["angles"]:
    a, b, c, d = map(Fraction, (a, b, c, d))
    angles = (float((a + b) / 2), float((c + d) / 2))
    exercise((f, g), angles, ns, None, (f, g) not in seen)
    tests += 1
    seen.add((f, g))
    if (f, g) == (0, 0):
        for corner in product((-1, 1), repeat=2):
            exercise((f, g), corner, ns, None, False)
            tests += 1
for u, v, _, ns in cert["opposite"]:
    exercise((2, 2), (0.3, -0.6), ns, (u, v), True)
    tests += 1
print(tests, "complex gate families,", 16*(len(seen)+len(cert["opposite"])), "symmetry comparisons")
