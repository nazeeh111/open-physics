"""Check the plateau article independently. No imports from the instrument.

Pure Python uses integer arithmetic on the six-rung rings and a separate
floating-point calculation of the scalar inequalities. With NumPy, also
test the finite spin trials and the variational comparison directly.
"""
import json
from itertools import product, combinations
from math import log, sin, pi
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def representative(a):
    # Half filling as a word of six base-four rung labels. Apply the
    # dihedral symmetry, leg interchange and global spin inversion.
    images = []
    for b in (a, tuple((0, 2, 1, 3)[u] for u in a)):
        for c in (b, tuple(3-v for v in b)):
            for d in (c, c[::-1]):
                images.extend(d[j:]+d[:j] for j in range(6))
    return min(images)


def ldl(a):
    # Fraction-free symmetric elimination. Pivots are leading minors.
    previous = 1
    for k, row in enumerate(a):
        pivot = row[k]
        require(pivot > 0, "nonpositive principal minor")
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                v, r = divmod(pivot*a[i][j]-a[i][k]*row[j], previous)
                require(not r, "inexact division")
                a[i][j] = v
        previous = pivot


def exact_ring():
    # The signed ground vector can be taken nonnegative in M=0,
    # hence it survives averaging over the symmetry group. The sign is
    # constant on orbits because the number of up spins is six.
    states = [a for a in product(range(4), repeat=6) if sum(i.bit_count() for i in a) == 6]
    label = {a: representative(a) for a in states}
    ix = {w: i for i, w in enumerate(sorted(set(label.values())))}
    size = len(ix)
    require(len(states) == 924, "zero-sector size")
    weights = ((1, 0, 622), (2, 0, 419), (3, 0, 295), (4, 0, 221), (2, 1, 543))
    for u, reward, bound in weights:
        c = [[0]*size for _ in range(size)]
        for a in states:
            row = c[ix[label[a]]]
            def add(r, v):
                row[ix[label[tuple(r)]]] += v
            add(a, 6*8*bound)
            for i in range(6):
                j = (i+1) % 6
                for leg in (1, 2):
                    # S^z S^z plus flip-flop.
                    if (a[i] ^ a[j]) & leg:
                        add(a, -2000)
                        b = list(a)
                        b[i] ^= leg
                        b[j] ^= leg
                        add(b, 4000)
                    else:
                        add(a, 2000)
                # Local action of 2 Q in the rung basis
                def proj(x):
                    return ((x, 2),) if x in (0, 3) else ((1, 1), (2, 1))
                for v, k in proj(a[i]):
                    b = list(a)
                    b[i] = v
                    add(b, 2000*u*k)
                    for w, h in proj(a[j]):
                        b[j] = w
                        add(b, -1000*reward*k*h)
        require(all(f == list(g) for f, g in zip(c, zip(*c))), "asymmetric compression")
        ldl(c)
    print(f"PASS five exact positive-definiteness checks on {size} orbits of 924 configurations")


def scalar():
    r = json.loads((ROOT/"reports"/"plateau.json").read_text())
    d = json.loads((ROOT/"examples"/"plateau.json").read_text())
    h = float(d["reference_field_T"])*float(d["g_lower"])*.67171
    require(abs(h-9.15675072) < 1e-13, "field energy")
    k, j, m, delta = (float(d[x]) for x in ("leg_norm_upper_K", "leg_transverse_lower_K",
                                           "magnetization_upper", "other_width_upper_K"))
    def curve(t):
        s = sin(pi*t)/pi
        return .5*k*(t*t-s*s)-j*s

    def excess(t):
        i = min(23, int(t*24))
        trial = curve(i/24)*(1-(24*t-i))+curve((i+1)/24)*(24*t-i)
        cost = min(.622+.5*t, .419+t, .295+1.5*t, .221+2*t)
        return h*(t-m)-.12*1.386295-delta-k*cost-trial

    # Solve all cells numerically, with independent trigonometry.
    left, right = 0., 1.
    for _ in range(60):
        t = (left+right)/2
        if excess(t) > 0:
            right = t
        else:
            left = t
    t0 = float(r["triplet_upper"])
    require(right-1e-14 <= t0 <= right+1e-9, "independent ceiling")
    require(0 <= (1-2*right)-float(r["entangled_rung_fraction_lower"]) < 2e-9, "rung fraction")
    require(all(excess(t0+(1-t0)*i/10000) > -1e-13 for i in range(10001)), "excluded component")
    threshold = m+min(excess(.5+i/20000) for i in range(10001))/h
    require(abs(float(r["magnetization_strictly_below"])-threshold) < 1e-9, "cap")
    print("PASS independent triplet and magnetization limits, including the full upper branch")


def trial(np):
    # Construct a filled Slater determinant in the physical singlet and
    # plus-triplet basis. Test every possible filling including the seam.
    n = 6
    pauli = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    z = np.column_stack(([0, 2**-.5, -2**-.5, 0], [1, 0, 0, 0]))
    for occupied in range(n+1):
        q = np.pi+2*np.pi*(np.arange(occupied)-(occupied-1)/2)/n
        wave = np.exp(1j*np.outer(np.arange(n), q))/np.sqrt(n)
        psi = np.zeros([2]*n, dtype=complex)
        for v in combinations(range(n), occupied):
            psi[tuple(int(j in v) for j in range(n))] = np.linalg.det(wave[list(v)])
        require(abs(np.linalg.norm(psi)-1) < 1e-12, "Slater norm")
        t = occupied/n
        s = np.sin(np.pi*t)/(n*np.sin(np.pi/n))
        for i in range(n):
            b = np.moveaxis(psi, (i, (i+1) % n), (0, 1)).reshape(4, -1)
            u = np.kron(z, z)@b
            r = u@u.conj().T
            for side in range(2):
                ops = [np.kron(p, np.eye(2))/2 if side == 0 else np.kron(np.eye(2), p)/2 for p in pauli]
                c = [[np.trace(r@np.kron(a, b)) for b in ops] for a in ops]
                require(np.max(abs(c-np.diag([-s, -s, t*t-s*s])/4)) < 1e-12, "leg tensor")
    print("PASS 756 matrix elements of the finite Slater trials, including both boundary parities")


def thermodynamics(np):
    # No spin or translation symmetry. Check response, two-temperature
    # comparison and label-preserving entropy in a small physical system.
    rng = np.random.default_rng(1729)
    n = 3
    words = list(product(range(4), repeat=n))  # s,+,0,-
    t = np.array([[int(x != 0) for x in w] for w in words])
    labels = t@np.array([1, 2, 4])
    weight = np.sum(t, axis=1)
    m = np.array([sum((0, 1, 0, -1)[i] for i in w) for w in words])
    for repeat in range(4):
        v = rng.standard_normal((64, 64))+1j*rng.standard_normal((64, 64))
        a = (v+v.conj().T)/14+np.diag(rng.normal(size=8)[labels])
        def gibbs(b, temp):
            e, u = np.linalg.eigh(a-b*np.diag(m))
            p = np.exp(-(e-min(e))/temp)
            p /= p.sum()
            r = (u*p)@u.conj().T
            return (r.diagonal().real, np.trace(r@a).real, m@r.diagonal().real, -p@np.log(p))

        for h in (.7, 1.3):
            temp = .4
            _, _, mh, _ = gibbs(h, temp)
            for b, tau in ((0., .1), (0., 1.), (.5*h, temp), (h, temp)):
                p, energy, mb, entropy = gibbs(b, tau)
                w = p@weight
                probs = np.bincount(labels, weights=p)
                sout = -probs@np.log(probs)
                trial_weights = np.array([probs[l] if max(s) <= 1 else 0 for s, l in zip(words, labels)])
                e = trial_weights@a.diagonal().real
                require(abs(trial_weights@m-w) < 1e-11, "polarization")
                require(entropy-sout <= w*log(3)+1e-11, "pinching entropy")
                loss = temp*w*log(3) if tau == temp else max(tau, temp)*n*log(4)
                require(h*(w-mh) <= e-energy+loss+1e-11, "free energy comparison")
    print("PASS 32 noncommuting finite-field comparisons and label entropies")


def neutron(np):
    # Dimerized legs. Sites A0, B0, A1, B1. Different plaquettes are
    # independent in the Gibbs state. Compute the complete Lehmann sums.
    generators = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    ops = []
    for i in range(4):
        row = []
        for a in generators:
            u = np.eye(1)
            for j in range(4):
                u = np.kron(u, a/2 if i == j else np.eye(2))
            row.append(u)
        ops.append(row)

    def pair(i, j):
        return sum(a@b for a, b in zip(ops[i], ops[j]))

    J = 1.48
    for ratio in (.4, 0.):
        h = J*(pair(0, 2)+pair(1, 3)+ratio*(pair(0, 1)+pair(2, 3)))
        val, u = np.linalg.eigh(h)
        e = abs(val[:, None]-val)
        beta = 1/(.086174*.1)
        p = np.exp(-beta*(val-min(val)))
        p /= sum(p)
        filt = np.tanh(e*beta/2)
        stat = {(i, j): (p*np.diag(u.conj().T@pair(i, j)@u)).sum().real
                for i, j in combinations(range(4), 2)}
        require(min(stat[i, j] for i, j in stat if (i-j) % 2) > -.25, "all cross pairs separable")
        results = []
        for sign, cutoff in ((1, 1.8), (-1, .25)):
            a = u.conj().T@(ops[0][2]+sign*ops[1][2])@u/2
            b = u.conj().T@(ops[2][2]+sign*ops[3][2])@u/2
            def line(c):
                return p[:, None]*(abs(a)**2+abs(b)**2+2*c*(a*b.conj()).real)
            # Exact integral of the linear dependence on cos(q).
            intensity = line(-pi/4)/pi
            v = intensity.sum()
            low = intensity[e < cutoff].sum()/v
            results.append((v, low))
            if sign == 1:
                for q in np.arange(23)*pi/22:
                    moment = (line(np.cos(q))*e*filt).sum()
                    expected = -J*stat[0, 2]*(1-np.cos(q))/3
                    require(abs(moment-expected) < 1e-12, "first moment")
        if ratio:
            require(results[0][0] > .1 and results[1][0] > .07, "visible weight")
            require(max(t[1] for t in results) < 1e-25, "control cuts")
        else:
            require(results[0][1] > .99, "decoupled singlets must fail")
        print("PASS cross pairs and 23 first moments. Rung ratio", ratio, "weighted masses", [float(x) for x, _ in results])


if __name__ == "__main__":
    exact_ring()
    scalar()
    import numpy as np
    trial(np)
    thermodynamics(np)
    neutron(np)
