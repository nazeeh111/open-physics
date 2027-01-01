"""Finite checks for the persistence argument. Run ./run experiments/stability.py.
The default recomputes and compares. Only --record replaces runs/stability.json.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import expm


HERE = Path(__file__).resolve()
ROOT = HERE.parents[1]
SEED = 821543
TOL = 2e-11
I, X, Y, Z = (np.eye(2), np.array([[0, 1], [1, 0]]),
              np.array([[0, -1j], [1j, 0]]), np.diag([1., -1.]))
ONE = np.eye(8)
P = 8
U = 1 / P
LOCAL = [np.kron(a, b) for c in (X, Y, Z) for a, b in ((c, I), (I, c))]
XI, IX, YI, IY, ZI, IZ = LOCAL
BELL = np.outer([1., 0., 0., 1.], [1., 0., 0., 1.]) / 2
ZERO = (I + Z) / 2
SWAP = np.eye(4)[[0, 2, 1, 3]]


def check(condition, reason):
    if not condition:
        raise AssertionError(reason)


def adj(a):
    return a.conj().T


def sn(a, p=np.inf):
    """Ordinary Schatten norm, without a dimension factor."""
    return float(np.linalg.norm(np.linalg.svd(a, compute_uv=False), ord=p))


def power(a, exponent):
    check(sn(a - adj(a)) <= TOL, "non-Hermitian input to positive power")
    values, basis = np.linalg.eigh(a)
    check(values.min() >= -TOL, "negative input to positive power")
    # The pure-state tests have exact zeros. Tiny eigenvalues would otherwise
    # be magnified by the fractional powers. All full-rank inputs are separated.
    check(not np.any((values > 1e-14) & (values < 1e-11)), "ambiguous support")
    return (basis * (np.where(values > 1e-14, values, 0.) ** exponent)) @ adj(basis)


def place(a, sites, n):
    """Embed a matrix on ordered qubit sites in the register A, B, R[, E]."""
    order = [*sites, *(i for i in range(n) if i not in sites)]
    perm = [order.index(i) for i in range(n)]
    full = np.kron(a, np.eye(2 ** (n - len(sites))))
    axes = perm + [n + i for i in perm]
    return full.reshape([2] * (2 * n)).transpose(axes).reshape(full.shape)


def lift(a):
    return np.kron(a, I)


def reference(rho):
    return rho.reshape(4, 2, 4, 2).trace(axis1=0, axis2=2)


def expectation(rho, t):
    z = np.trace(rho @ t)
    check(abs(z.imag) <= TOL and -TOL <= z.real <= 1 + TOL, "invalid probability")
    return float(z.real)


def weighted(rho, t, p=P):
    r = power(rho, 1 / p)
    return sn(r @ t @ r, p // 2)


def gamma(k, a, u=U):
    return expm(u * k) @ a @ expm(-u * k)


def gibbs(k):
    t = expm(-k)
    return t / np.trace(t)


def bell_input():
    return place(BELL, [0, 2], 3) @ place(ZERO, [1], 3)


def gaussian_bath(k):
    """A finite symmetric set of filter centres plus a directed cycle.

    All operators act on AB. The cycle preserves Gibbs populations without
    pairwise balance. Its diagonal loss makes no contribution to the drift.
    """
    e, v = np.linalg.eigh(k)
    gaps = e[:, None] - e[None, :]
    jumps = []
    for a in (YI, (IX + IZ) / np.sqrt(2)):
        for r, w in ((0., .7), (-1.25, .33), (1.25, .33)):
            f = np.exp(-.5 * (gaps - r) ** 2 - gaps / 4)
            jumps.append(np.sqrt(w) * v @ (f * (adj(v) @ a @ v)) @ adj(v))
    for i in range(4):
        j = (i + 1) % 4
        jumps.append(.6 * np.exp((e[i] - e[-1]) / 2) * np.outer(v[:, j], v[:, i].conj()))
    loss = sum(adj(j) @ j for j in jumps)
    h = .5j * v @ (np.tanh(gaps / 4) * (adj(v) @ loss @ v)) @ adj(v)
    check(sn(h - adj(h)) <= TOL, "non-Hermitian drift")
    g = -1j * h - loss / 2
    check(sn(g + adj(g) + loss) <= TOL, "trace preservation")
    return e, v, [lift(j) for j in jumps], lift(g), lift(h)


def generator(rho, js, g):
    return g @ rho + rho @ adj(g) + sum(j @ rho @ adj(j) for j in js)


def energy_windows(k1):
    e, v, js, g, h = gaussian_bath(k1)
    k = lift(k1)
    thermal = np.kron(gibbs(k1), I / 2)
    stationary = sn(generator(thermal, js, g), 1)
    no_drift = sn(generator(thermal, js, g + 1j * h), 1)
    check(stationary <= TOL and no_drift > 1e-5, "Gibbs drift control")
    tilted = [gamma(k, j, .5) for j in js]
    gt = gamma(k, g, .5)
    balance = sn(gt + adj(gt) + sum(j @ adj(j) for j in tilted))
    check(balance <= TOL, "tilted stationarity")

    def window(weights):
        return lift((v * weights) @ adj(v))

    # A taper between zero and one distinguishes q from q^2.
    pi, q = window([1, 1, 0, 0]), window([1, 1, .45, 0])
    cut = [q @ j @ q for j in tilted]
    drift = q @ (gt + adj(gt)) @ q
    total = drift + sum(j @ adj(j) for j in cut)
    lost = sum(q @ j @ (ONE - q @ q) @ adj(j) @ q for j in tilted)
    residual = sn(total + lost)
    wrong_taper = sn(total + sum(q @ j @ (ONE - q) @ adj(j) @ q for j in tilted))
    top = float(np.linalg.eigvalsh(total).max())
    reversed_top = float(np.linalg.eigvalsh(drift + sum(adj(j) @ j for j in cut)).max())
    check(max(residual, top) <= TOL and sn(lost) > 1e-4, "window order")
    check(wrong_taper > 1e-4, "dropping the square of the taper should be visible")
    check(reversed_top > 1e-4, "reversing gain order should break the inequality")
    # Column-stacked superoperator, checked against direct matrix products below.
    duration = .37
    matrix = np.kron(ONE, g) + np.kron(g.conj(), ONE) + sum(np.kron(j.conj(), j) for j in js)
    channel = expm(duration * matrix)
    test = ONE - place(BELL, [0, 2], 3)

    def apply(m, a):
        return (m @ a.ravel(order="F")).reshape(a.shape, order="F")

    pulled = apply(adj(channel), test)
    evolved_thermal = sn(apply(channel, thermal) - thermal, 1)
    check(evolved_thermal <= TOL, "finite-time Gibbs invariance")
    report = dict(energies=e.tolist(), gibbs_trace_residual=stationary,
                  without_drift_trace_residual=no_drift, tilted_balance_op=balance,
                  window_identity_op=residual, window_max_eigenvalue=top,
                  lost_gain_op=sn(lost), reversed_gain_max_eigenvalue=reversed_top,
                  unsquared_taper_error=wrong_taper, duration=duration,
                  evolved_gibbs_trace_error=evolved_thermal)

    def evaluate(omega):
        d, root = power(omega, U), power(omega, .5)
        actual = generator(omega, js, g)
        check(abs(np.trace(actual)) <= TOL, "nonzero derivative of trace")
        check(sn(apply(matrix, omega) - actual, 1) <= TOL, "generator vectorization")
        out = apply(channel, omega)
        distance = sn(out - omega, 1)
        check(distance <= duration * sn(actual, 1) + TOL, "finite-time change")
        check(sn(reference(out) - reference(omega)) <= TOL, "bath acted on reference")
        check(abs(expectation(omega, pulled) - expectation(out, test)) <= TOL,
              "adjoint of finite-time bath")
        slack = weighted(out, test) - weighted(omega, pulled)
        check(slack >= -TOL, "weighted contraction for finite-time bath")
        # Compare the compressed derivative to a nonpositive matrix. Audit
        # the half-power substitution independently by telescoping small powers.
        cost = 0.
        worst = 0.
        for a in [*js, g]:
            c = q @ a @ q
            x, y = pi @ a @ root, pi @ root @ gamma(k, c, .5)
            telescope = np.zeros_like(k, dtype=complex)
            bound = sn(pi @ a @ (ONE - q))
            for i in range(P // 2):
                shifted = gamma(k, c, i * U)
                f = shifted @ d - d @ gamma(k, shifted)
                telescope += np.linalg.matrix_power(d, i) @ f @ np.linalg.matrix_power(d, P // 2 - 1 - i)
                bound += sn(f, P)
            worst = max(worst, sn(x - y - pi @ a @ (ONE - q) @ root - pi @ telescope, 2))
            check(sn(x - y, 2) <= bound + TOL, "compressed half-power cost")
            cost += sn(x - y, 2) * (2 * sn(pi @ root, 2) if a is g else sn(x, 2) + sn(y, 2))
        compression = pi @ actual @ pi
        substitute = pi @ root @ total @ root @ pi
        positive = float(np.maximum(0, np.linalg.eigvalsh(compression)).sum())
        check(worst <= TOL and sn(compression - substitute, 1) <= cost + TOL
              and positive <= cost + TOL, "compressed derivative")
        lo, hi = window([1, .5, 0, 0]), window([0, 0, .5, 1])
        far = sn(lo @ omega @ hi, 1)
        far_bound = sn(k @ omega - omega @ k, 1) / (e[2] - e[1])
        check(far <= far_bound + TOL, "separated windows")
        return dict(derivative_trace_norm=sn(actual, 1), evolved_trace_distance=distance,
                    bath_contraction_slack=slack, telescope_hs_residual=worst,
                    positive_trace=positive, substitution_cost=cost,
                    far_trace_norm=far, far_bound=float(far_bound))

    return report, evaluate


def transfer():
    k = .78 * ZI @ IZ + .64 * XI - .51 * IY + .37 * ZI + .42 * XI @ IZ + .31 * YI @ IX
    k1 = k + .43 * YI - .36 * IX + .17 * ZI @ IX
    k2 = k - .24 * YI + .27 * IX - .22 * ZI @ IX
    bath, evaluate = energy_windows(k1)
    source = np.kron(gibbs(k), I / 2)
    target = np.kron(gibbs(k1), I / 2)
    k, k1, k2 = map(lift, (k, k1, k2))
    commutator = sn(k @ k1 - k1 @ k)
    check(commutator > .1, "commuting Hamiltonians")
    q1, q2 = (expm(-U * a / 2) @ expm(U * k / 2) for a in (k1, k2))
    h1, h2 = (expm(U * k) @ expm(-U * a) for a in (k1, k2))
    change = np.linalg.solve(h2, h1)
    check(sn(gamma(k, q1) @ adj(q1) - h1) <= TOL, "order of Q")
    check(sn(change - expm(U * k2) @ expm(-U * k1)) <= TOL, "change of H")
    # If K2 = K1 - I, normalized states agree. Omitting the ratio of
    # normalizers would falsely contract even the identity effect.
    shifted = k1 - ONE
    q0 = expm(-U * shifted / 2) @ expm(U * k / 2)
    h0 = expm(U * k) @ expm(-U * shifted)
    raw = sn(np.linalg.solve(h0, h1)) ** 2
    d0 = power(source, U)
    corrected = raw * (sn(q0 @ d0 @ adj(q0), P) / sn(q1 @ d0 @ adj(q1), P)) ** 2
    check(abs(corrected - 1) <= TOL and raw < .8, "normalization for scalar shift")
    local = [lift(a) for a in LOCAL]
    twist = max(sn(gamma(k, a) @ h1 - h1 @ gamma(k1, a)) for a in local)
    check(twist <= TOL, "intertwining")
    wrong = expm(U * k / 2) @ expm(-U * k1 / 2)
    reversed_error = sn(wrong @ power(source, U) @ adj(wrong) - power(source, U) @ h1, P)
    check(reversed_error > 1e-6, "reversing Q must be visible")
    t = ONE - place(BELL, [0, 2], 3)
    rows = []
    for weight in (0., 1e-7, 1e-4, .1, .95):
        rho = (1 - weight) * source + weight * bell_input()
        check(sn(reference(rho) - I / 2) <= TOL, "reference marginal")
        d = power(rho, U)
        b, b2 = (q @ d @ adj(q) for q in (q1, q2))
        z, z2 = sn(b, P), sn(b2, P)
        check(1 / sn(np.linalg.inv(q1)) ** 2 - TOL <= z <= sn(q1) ** 2 + TOL, "normalizer")
        omega, omega2 = (np.linalg.matrix_power(a / scale, P) for a, scale in ((b, z), (b2, z2)))
        err = b - d @ h1
        check(sn(err - (q1 @ d - d @ gamma(k, q1)) @ adj(q1), P) <= TOL, "power movement")
        old, new = [], []
        for a in local:
            f = a @ d - d @ gamma(k, a)
            at = gamma(k1, a)
            moved = a @ power(omega, U) - power(omega, U) @ at
            check(sn(z * moved - f @ h1 - a @ err + err @ at, P) <= TOL, "moved defect")
            old.append(sn(f, P))
            new.append(sn(moved, P))
            rhs = sn(at) ** 2 * weighted(omega, t) + (1 + sn(at)) * sn(moved, P)
            check(weighted(omega, adj(a) @ t @ a) <= rhs + TOL, "local backward step")
        # Sandwich B_1 T B_1 using B_2 H_2^{-1} H_1 on the right and its
        # adjoint on the left. B_2 H_2^{-1} H_1 need not be Hermitian.
        approx = b2 @ change
        switch_cost = sn(b - approx, P) * (z + sn(approx, P)) / z ** 2
        switch_bound = (z2 / z * sn(change)) ** 2 * weighted(omega2, t) + switch_cost
        check(weighted(omega, t) <= switch_bound + TOL, "backward switch")
        row = dict(bell_fraction=weight, source_defect=max(old), moved_defect=max(new),
                   movement_error=sn(err, P), switch_cost=switch_cost, z=z,
                   reference_change=sn(reference(omega) - I / 2, 1), **evaluate(omega))
        if weight == 0:
            row["thermal_transfer_trace_error"] = sn(omega - target, 1)
            check(max(row["thermal_transfer_trace_error"], row["derivative_trace_norm"],
                      max(new), switch_cost) <= TOL, "exact thermal comparison")
        if weight == .95:
            pt = rho.reshape(4, 2, 4, 2).transpose(0, 3, 2, 1).reshape(8, 8)
            row["partial_transpose_min"] = float(np.linalg.eigvalsh(pt).min())
            check(row["partial_transpose_min"] < -.1, "entangled reference stress case")
        rows.append(row)
    return dict(commutator_op=commutator, intertwining_op=twist, reversed_q_error=reversed_error,
                shift_without_normalizers=raw, shift_with_normalizers=corrected, bath=bath, rows=rows)


def random_matrix(rng, m, n):
    return rng.standard_normal((m, n)) + 1j * rng.standard_normal((m, n))


def random_state(rng, n, rank):
    a = random_matrix(rng, n, rank)
    b = a @ adj(a)
    return b / np.trace(b)


def isometry(rng, m, n):
    q, r = np.linalg.qr(random_matrix(rng, m, n))
    # Fix arbitrary column phases for replay across linear algebra libraries.
    diagonal = np.diag(r)
    return q * (diagonal / np.abs(diagonal))


def effects(rng):
    rows = []
    for p in (4, 6, 8):
        margins = []
        for i in range(64):
            rho = random_state(rng, 8, [1, 4, 12][i % 3])
            # Isometry AB -> output qutrit x three Kraus labels, leaving R untouched.
            js = [lift(a) for a in isometry(rng, 9, 4).reshape(3, 3, 4)]
            check(sn(sum(adj(j) @ j for j in js) - ONE) <= TOL, "channel completeness")
            out = sum(j @ rho @ adj(j) for j in js)
            t = random_state(rng, 6, 1 + i % 6)
            t /= sn(t)
            back = sum(adj(j) @ t @ j for j in js)
            score = expectation(out, t)
            check(abs(score - expectation(rho, back)) <= TOL, "adjoint test")
            lhs, rhs = weighted(rho, back, p), weighted(out, t, p)
            check(score - TOL <= lhs <= rhs + TOL and rhs <= score ** (2 / p) + TOL,
                  "weighted contraction or interpolation")
            delta = 1e-4
            nearby = (1 - delta) * out + delta * np.eye(6) / 6
            check(abs(rhs - weighted(nearby, t, p)) <= 2 * sn(nearby - out, 1) ** (1 / p) + TOL,
                  "state variation")
            margins.append(rhs - lhs)
        rows.append(dict(p=p, trials=len(margins), minimum_slack=min(margins)))
    # Reset A, but evaluate a successful reset with the pre-channel weight.
    reset = [place(np.outer([1., 0.], v), [0], 3) for v in I]
    rho, t = bell_input(), place(ZERO, [0], 3)
    pull = weighted(rho, sum(adj(j) @ t @ j for j in reset))
    correct = weighted(sum(j @ rho @ adj(j) for j in reset), t)
    stale = weighted(rho, t)
    check(max(abs(pull - 1), abs(correct - 1), abs(stale - .5)) <= TOL, "reset control")
    return dict(rows=rows, reset_pulled=pull, reset_output=correct, reset_input=stale)


def discard_e(rho):
    return rho.reshape(8, 2, 8, 2).trace(axis1=1, axis2=3)


def depolarize_a(rho):
    return np.kron(I / 2, rho.reshape(2, 4, 2, 4).trace(axis1=0, axis2=2))


def visits(initial, fault_one, middle, fault_two):
    actual, comparison = initial, discard_e(initial)
    margins = []
    for visit, fault in enumerate((fault_one, fault_two), start=1):
        gate = place(fault, [0, 3], 4)
        actual = gate @ actual @ adj(gate)
        comparison = depolarize_a(comparison)
        margin = float(np.linalg.eigvalsh(4 ** visit * comparison - discard_e(actual)).min())
        check(margin >= -TOL, "reused environment comparison")
        margins.append(margin)
        if visit == 1:
            actual = lift(lift(middle)) @ actual @ adj(lift(lift(middle)))
            comparison = lift(middle) @ comparison @ adj(lift(middle))
    return discard_e(actual), comparison, min(margins)


def faults(rng):
    initial = bell_input()
    actual, comparison, _ = visits(np.kron(initial, ZERO), SWAP, SWAP, SWAP)
    check(max(sn(actual - initial), sn(comparison - ONE / 8)) <= TOL, "swap witness")
    failure = float(np.linalg.eigvalsh(actual - 4 * comparison).max())
    check(abs(failure - .5) <= TOL, "distinct-site shortcut")
    margins = []
    for i in range(32):
        joint = random_state(rng, 16, 1 + i % 5)
        gates = [isometry(rng, 4, 4) for _ in range(3)]
        a, b, margin = visits(joint, *gates)
        check(sn(reference(a) - reference(b)) <= TOL, "fault touched reference")
        margins.append(margin)
    return dict(trials=len(margins), minimum_slack=min(margins),
                actual=expectation(actual, initial), depolarized=expectation(comparison, initial),
                depolarized_bell_only=expectation(comparison, place(BELL, [0, 2], 3)),
                counting_once_violation=failure)


def compare(fresh, stored, path="data"):
    check(type(fresh) is type(stored), f"{path} type changed")
    if isinstance(fresh, dict):
        check(fresh.keys() == stored.keys(), f"{path} keys changed")
        for key in fresh:
            compare(fresh[key], stored[key], f"{path}.{key}")
    elif isinstance(fresh, list):
        check(len(fresh) == len(stored), f"{path} length changed")
        for i, (a, b) in enumerate(zip(fresh, stored, strict=True)):
            compare(a, b, f"{path}[{i}]")
    elif isinstance(fresh, float):
        check(math.isclose(fresh, stored, rel_tol=TOL, abs_tol=TOL), f"{path} changed")
    else:
        check(fresh == stored, f"{path} changed")


def main(record):
    digest = hashlib.sha256(HERE.read_bytes()).hexdigest()
    rng = np.random.default_rng(SEED)
    data = dict(sources={HERE.name: digest}, seed=SEED, tolerance=TOL,
                u=U, transfer=transfer(), effects=effects(rng), faults=faults(rng))
    encoded = json.dumps(data, allow_nan=False, indent=2) + "\n"
    check(hashlib.sha256(HERE.read_bytes()).hexdigest() == digest, "script changed during run")
    target = ROOT / "runs" / "stability.json"
    if record:
        scratch = ROOT / "work" / "stability-checks"
        scratch.mkdir(parents=True, exist_ok=True)
        path = scratch / "stability.new"
        path.write_text(encoded)
        path.replace(target)
    compare(json.loads(encoded), json.loads(target.read_text()))
    print("Recorded" if record else "Rechecked", "stability.json, script SHA-256", digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    main(parser.parse_args().record)
