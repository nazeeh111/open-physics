"""Optional direct matrix comparison for the U01 examples. Requires NumPy."""
import argparse
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import entangled_entry as exact
from disk_sample import require


def decimal(q):
    return D(q.numerator)/D(q.denominator)


def mid(p):
    return (decimal(p.l)+decimal(p.h))/2


def entropy(prob):
    return -sum(p*p.ln() for p in prob if p)/D(2).ln()


def information(rows):
    return (entropy(list(map(sum, rows)))+entropy(list(map(sum, zip(*rows))))
            - entropy(rows[0]+rows[1]))


def reference(x, z, m, t):
    rank, bits, joint, q, r = exact.example(x, z, m, t)
    a, b, w = map(decimal, (x, z, t))
    p = (1+(a*a+b*b+D(1)/16).sqrt())/2
    qa = [p, 1-p]
    qb = [(1-w)*v+w/m for v in qa]+([w/m] if m == 3 else [])
    gap = entropy(qa)+entropy(qb)-entropy(list(map(mid, joint)))
    for table in (q, r):
        gap -= information([list(map(mid, row)) for row in table])
    require(decimal(bits.l) <= gap <= decimal(bits.h), "decimal logarithms")
    return rank, bits, joint, q, r


def numerical_entropy(values):
    p = np.asarray(values).ravel()
    require(p.min() >= -1e-14, "negative eigenvalue or mass")
    # Only this floating-point comparison uses a tolerance.
    support = p[p > 1e-14]
    return -(support @ np.log2(support))


def measured(rho, basis):
    p = np.diag(basis.conj().T @ rho @ basis).real.reshape(2, 3)
    value = (numerical_entropy(p.sum(0))+numerical_entropy(p.sum(1))-numerical_entropy(p))
    return p, value


def check(x, z, m, t):
    rank, interval, joint, q, r = reference(x, z, m, t)
    x, z, t = map(float, (x, z, t))
    X = np.array([[0, 1], [1, 0]])
    Y = np.array([[0, -1j], [1j, 0]])
    Z = np.diag([1., -1.])
    A = (np.eye(2)+x*X+Y/4+z*Z)/2
    vector = np.column_stack([np.linalg.cholesky(A), np.zeros(2)]).ravel()
    noise = np.kron(A, np.diag([1]*m+[0]*(3-m))/m)
    rho = (1-t)*np.outer(vector, vector.conj())+t*noise
    require(abs(rho.trace()-1) < 1e-14 and np.linalg.norm(rho-rho.conj().T) < 1e-14, "state")
    blocks = rho.reshape((2, 3, 2, 3))
    red_a = np.trace(blocks, axis1=1, axis2=3)
    red_b = np.trace(blocks, axis1=0, axis2=2)
    require(np.linalg.norm(red_a-A) < 1e-14, "qubit marginal")
    eig = np.linalg.eigvalsh(rho)
    require(sum(eig > 1e-13) == rank, "rank")
    spectrum = np.sort([float(mid(p)) for p in joint])
    require(abs(eig-spectrum).max() < 1e-14, "joint eigenvalues")
    transposed = blocks.transpose(2, 1, 0, 3).reshape(6, 6)
    require((np.linalg.eigvalsh(transposed)[0] < -1e-8) == (t < 1), "partial transpose")
    hadamard = (X+Z)/np.sqrt(2)
    fourier = np.exp(2j*np.pi*np.outer(np.arange(3), np.arange(3))/3)/np.sqrt(3)
    P, iq = measured(rho, np.kron(hadamard, np.eye(3)))
    R, ir = measured(rho, np.kron(np.eye(2), fourier))
    for raw, rows in [(P, q), (R, r)]:
        ref = np.array([[float(mid(p)) for p in row] for row in rows])
        require(abs(raw-ref).max() < 1e-14, "Born probabilities")
    if m == 2 or not t:
        require(not P[:, 2].any(), "empty column")
    gap = (numerical_entropy(np.linalg.eigvalsh(red_a))+numerical_entropy(np.linalg.eigvalsh(red_b))
           - numerical_entropy(eig)-iq-ir)
    return abs(gap-float(mid(interval))), gap


def main():
    getcontext().prec = 78
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--both", action="store_true", help="include the adjacent rectangle")
    both = parser.parse_args().both
    cases = exact.adjacent_cases() if both else exact.cases()
    data = [(check(*v), v) for v in cases]
    error = max(a[0] for a, v in data)
    require(len(data) == (260 if both else 80) and error < 2e-14, "matrix comparison")
    print(f"Verified {len(data)} complex matrices, including both Born tables and partial transposes.")
    print("Maximum absolute difference in bits", error)
    print("Minimum mixed entangled gap in bits", min(a[1] for a, v in data if v[-1] == F(1, 2)))


if __name__ == "__main__":
    main()
