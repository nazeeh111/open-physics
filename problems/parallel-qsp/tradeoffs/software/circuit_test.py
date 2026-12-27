"""Cross-check certified rays and dense controlled permutations with NumPy."""
from itertools import product
from math import prod
from fractions import Fraction as Q
import numpy as np
import check
from check import insist, load
from report import moments, BASE
from devices import selected
import walk_check


def physical(gates, values):
    """Directly apply the complex 2-by-2 gates at both walk eigenphases."""
    rows = []
    largest = 0.
    for g in gates["gates"]:
        v = np.array(g["start"], dtype=complex)
        v /= np.linalg.norm(v)
        law = []
        cosines = walk_check.probability(g, len(g["rays"]))
        for x in values:
            desired = float(sum(c*check.cheb(i, x) for i, c in enumerate(cosines)))
            p = []
            for sign in (-1, 1):
                phase = np.exp(1j*sign*np.arccos(float(x)))
                state = v.copy()
                for ray in g["rays"]:
                    y = np.array(ray, dtype=float)
                    y /= np.linalg.norm(y)
                    state = (np.eye(2)+(phase-1)*np.outer(y, y))@state
                insist(abs(np.linalg.norm(state)-1) < 5e-12, "loss of norm")
                p.append(abs(state[0])**2)
                largest = max(largest, abs(p[-1]-desired))
            law.append(sum(p)/2)
        rows.append(law)
    insist(largest < 1e-11, "phase mismatch")
    return rows, largest


def tensor(matrices):
    ans = np.ones((1, 1))
    for x in matrices:
        ans = np.kron(ans, x)
    return ans


def controlled(k, values):
    """An explicit two-level basis rotation, density matrix and controlled cycle."""
    u = np.array([[1, 1j], [1j, 1]])/np.sqrt(2)
    rho = u@np.diag(list(map(float, values)))@u.conj().T
    size = 2**k
    cycle = np.zeros((size, size))
    for j in range(size):
        cycle[(j >> 1)+(j % 2)*(size//2), j] = 1
    base = np.kron(np.ones((2, 2))/2, tensor([rho]*k))
    device = np.eye(2*size)
    device[size:, size:] = cycle
    state = device@base@device.T
    outcomes = [np.array([[1, s], [s, 1]])/2 for s in (-1, 1)]

    def probabilities(lists):
        effects = [u@np.diag(p)@u.conj().T for p in lists]
        effects += [np.eye(2)]*(k-len(effects))
        for bits in product((0, 1), repeat=len(lists)):
            op = tensor([v if i >= len(bits) or bits[i] else np.eye(2)-v
                         for i, v in enumerate(effects)])
            masses = [np.trace(state@np.kron(sign, op)) for sign in outcomes]
            insist(all(abs(x.imag) <= 1e-12 and x.real > -1e-12 for x in masses),
                   "signed law is not a probability")
            yield bits, np.real(masses)
    return probabilities


def dense(k, cert, vectors, values):
    test = controlled(k, values)
    first = second = total = 0.
    queue = iter(vectors)
    if cert["kind"] == "product":
        amp = float(Q(cert["compiled"]["amplitude"]))
        for bits, (pneg, ppos) in test(list(queue)):
            value = amp*int(all(bits))
            first += value*(ppos-pneg)
            second += value**2*(ppos+pneg)
            total += ppos+pneg
    else:
        amp = float(Q(cert["bound"]))
        for row in cert["rows"]:
            nsign = int(row["local"] is not None)+row["odd"]
            signs = [next(queue) for _ in range(nsign)]
            trials = row["trials"]
            coins = [next(queue)]*trials if trials else []
            b = float(Q(row["local"]["bound"])) if row["local"] else 1.
            table = [float(Q(x)) for x in row["table"]]
            top = max(map(abs, table))
            prob = b*top/amp
            for bits, (pneg, ppos) in test(signs+coins):
                value = (amp*prod(2*b-1 for b in bits[:nsign])
                         *table[sum(bits[nsign:])]/top)
                first += prob*value*(ppos-pneg)
                second += prob*value**2*(ppos+pneg)
                total += prob*(ppos+pneg)
    insist(next(queue, None) is None and abs(total-1) <= 4e-12, "normalization")
    return first, second, amp


def main():
    state = [Q(2, 3), Q(1, 3)]
    phases, dense_errors, pairs = [], [], 0
    for case, modes in selected().items():
        path = BASE/case
        data = load(path/"input.json")
        for name in modes:
            cert = load(path/(name+".json"))
            gates = load(path/(name+".walk.json"))
            laws, err = physical(gates, state)
            phases.append(err)
            if data["k"] <= 4:
                first, second, amp = dense(data["k"], cert, laws, state)
                _, f, s = moments(data, cert, gates, state)
                delta = max(abs(first-float(f))/max(1, amp),
                            abs(second-float(s))/max(1, amp**2))
                insist(delta < 1e-11, "dense moment mismatch")
                dense_errors.append(delta)
            pairs += len(laws)
    print(len(phases), "programs,", pairs, "local circuits, largest probability error",
          max(phases))
    print(len(dense_errors), "dense programs, largest scaled moment discrepancy",
          max(dense_errors))


if __name__ == "__main__":
    main()
