"""Deterministic finite checks of weak fields and quantum side information.
./run experiments/sideinfo.py rechecks runs/sideinfo.json. Only --record updates it.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import expm, expm_frechet
from scipy.special import expit, rel_entr, roots_hermitenorm


HERE = Path(__file__).resolve()
ROOT = HERE.parents[1]
TOL = 2e-11
I, X, Y, Z = np.eye(2), np.array([[0., 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1.])
XI, IY, ZI, IZ, XX, ZZ = [np.kron(a, b) for a, b in ((X, I), (I, Y), (Z, I), (I, Z), (X, X), (Z, Z))]
PINNED = -.8 * XX - .45 * (ZI + IZ)
H, T = .125, .5


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def op(a):
    return float(np.linalg.norm(a, 2))


def mean(rho, a):
    z = np.trace(rho @ a)
    check(abs(z.imag) < TOL, "non-real expectation")
    return float(z.real)


def gibbs(k):
    w = expm(-k)
    return w / np.trace(w)


def binary(p):
    return -p * math.log(p) - (1 - p) * math.log1p(-p)


def dlog(diag, a):
    """Frechet derivative of log at a diagonal matrix, including repeated entries."""
    d = diag[:, None] - diag
    l = np.log(diag)
    weights = np.divide(l[:, None] - l, d, out=np.ones_like(d) / diag, where=d != 0)
    return weights * a


def gaussian_cost(eps, b, j, nodes):
    """log E Tr exp(log sigma + t G b), divided by t^2 J.

    b is off-diagonal. Compute the two eigenvalue shifts before exponentiating,
    so the excess over 1 remains visible even for eps = 10^-120.
    """
    g, w = roots_hermitenorm(nodes)
    w /= w.sum()
    gap = math.log1p(-eps) - math.log(eps)
    x = T * g * abs(b[0, 1])
    shift = 2 * x**2 / (np.hypot(gap, 2 * x) + gap)
    extra = (1 - eps) * np.expm1(shift) + eps * np.expm1(-shift)
    cost = math.log1p(w @ extra)
    if eps == .1 and nodes == 64:
        log_s = np.diag(np.log([1 - eps, eps]))
        direct = sum(v * np.trace(expm(log_s + T * z * b)).real for z, v in zip(g, w))
        check(abs(math.log(direct) / cost - 1) < TOL, "trace exponential quadrature")
    return cost / (T**2 * j)


def purification(tau, local, digits):
    eps = 10. ** (-digits)
    p, entropy = 1 - eps, binary(eps)
    s = np.array([p, eps])
    m = local[0] - local[1]
    a = (local[0] - eps / 2) / p
    # Columns are the coefficients of |0>_R and |1>_R. Both site marginals
    # equal the pinned one. Purity then gives I(site:R) = S(R) exactly.
    psi = np.array([[np.sqrt(p * a), 0], [0, np.sqrt(eps / 2)],
                    [0, np.sqrt(eps / 2)], [np.sqrt(p * (1 - a)), 0]])
    joint = psi.reshape(2, 2, 2)
    xr = np.einsum("abr,cbs->arcs", joint, joint)
    check(op(np.trace(xr, axis1=1, axis2=3) - np.diag(local)) < TOL, "site marginal")
    check(op((psi.T @ psi) / s - I) < TOL, "reference marginal")
    full = mean(psi @ psi.T, PINNED) + math.log(np.trace(expm(-PINNED))) + entropy
    check(full >= 2 * entropy, "joint relative entropy")

    # The Z coefficient is evaluated algebraically to avoid subtracting
    # two order-one probabilities. The other two probe the reference coherences.
    mx, my = (np.einsum("ca,arcs->rs", o, xr) for o in (X, Y))
    moments = (mx, my, eps * m * Z)
    bs = [dlog(s, moment) for moment in moments]
    js = [mean(moment, b) for moment, b in zip(moments, bs)]
    check(max(map(op, bs)) <= 2 and min(js) > 0, "logarithmic probes")
    inverse_error = max(op(expm_frechet(np.diag(np.log(s)), b, compute_expm=False) - moment)
                        / op(moment) for b, moment in zip(bs, moments))
    check(inverse_error < TOL, "inverse derivative of logarithm")
    bx, by = (b / op(b) for b in bs[:2])
    check(abs(op(bx @ by - by @ bx) - 2) < TOL, "reference probes must anticommute")
    delta = sum(np.kron(o, moment) for o, moment in zip((X, Y, Z), moments)) / 2
    check(op(delta + np.diag(np.kron(local, s)) - xr.reshape(4, 4)) < TOL, "Pauli expansion")
    q = mean(delta, dlog(np.kron(local, s), delta)) / entropy
    q0 = mean(delta, dlog(np.tile(s, 2), delta)) / entropy
    check(abs(q0 - sum(js) / (2 * entropy)) < TOL, "basis normalization")
    check(1 <= q <= q0 / local.min() + TOL, "entropy Hessian comparison")
    if digits == 1:
        # The input has Schmidt rank two across 1R | 2. Check its site
        # relative entropy directly where subtracting entropies is well conditioned.
        eigen = np.linalg.eigvalsh(xr.reshape(4, 4))[-2:]
        direct = eigen @ np.log(eigen) - mean(xr.reshape(4, 4), np.diag(np.log(np.kron(local, s))))
        check(abs(direct / entropy - 1) < TOL, "site relative entropy")

    # Under tau the two measured signs are independent and fair. Multiplying
    # each by an independent |G| gives the comparison channel explicitly.
    scale = np.sqrt(s[:, None] * s)
    for x in (-1, 1):
        for y in (-1, 1):
            proj = np.kron(I + x * X, I + y * Y) / 4
            cond = 4 * psi.T @ proj.T @ psi
            check(abs(mean(tau, proj) - .25) < TOL, "equilibrium sign law")
            check(op((cond - np.diag(s) - x * mx - y * my) / scale) < TOL, "conditional state")
            check(abs(abs(cond[0, 1])**2 / (p * eps) - 1) < TOL, "conditional purity")
    outputs = []
    for b, j, moment in zip(bs[:2], js[:2], moments[:2]):
        # Entropy of the single-sign conditional state via its smaller eigenvalue.
        det = p * eps - abs(moment[0, 1])**2
        small = 2 * det / (1 + np.sqrt(1 - 4 * det))
        actual = 1 - binary(small) / entropy
        cost = gaussian_cost(eps, b, j, 64)
        check(abs(cost - gaussian_cost(eps, b, j, 32)) < TOL, "Gaussian quadrature convergence")
        # The ordinary proxy has log E Tr sigma exp(t G b) = t^2 |b_01|^2/2.
        proxy = abs(b[0, 1])**2 / (2 * j)
        check(abs(proxy - math.log(p / eps) / (4 * (p - eps))) < TOL, "ordinary proxy")
        gain = T * math.sqrt(2 / math.pi)
        lower, naive = ((gain - T**2 * c) * j / entropy for c in (cost, proxy))
        check(0 < lower <= actual + TOL and cost <= proxy + TOL, "variational lower bound")
        outputs.append(dict(information_over_S=actual, J_over_S=j / entropy,
                            cost_over_t2J=cost, proxy_over_t2J=proxy,
                            bound_over_S=lower, proxy_bound_over_S=naive))
    totals = {k: sum(o[k] for o in outputs)
              for k in ("information_over_S", "bound_over_S", "proxy_bound_over_S")}
    check(totals["information_over_S"] <= 1 + TOL, "conditional subadditivity")
    if digits == 120:
        check(all(abs(o["cost_over_t2J"] - .5) < TOL for o in outputs)
              and totals["proxy_bound_over_S"] < -33, "tiny eigenvalue control")
    # Keep the exponentially small ratio visible to an absolute-tolerance replay.
    return dict(minus_log10_epsilon=digits, joint_relative_entropy=full,
                log_patch_sum_over_joint=math.log(2 * entropy / full), Q_over_S=q, Q0_over_S=q0,
                inverse_relative_error=inverse_error, X=outputs[0], Y=outputs[1], sums=totals)


def disturbance(tau):
    """Overlapping Pauli terms. Evaluate the rare-outcome cost in two ways."""
    a = XI + .6 * IY + .7 * ZZ
    v = 1 + .6**2 + .7**2
    eig, u = np.linalg.eigh(a - mean(tau, a) * np.eye(4))
    k, state = (u.conj().T @ m @ u for m in (PINNED, tau))
    log_z = math.log(np.trace(expm(-PINNED)))
    rows = []
    for offset in (0, 60):
        for slope in (.125, .25, .5):
            x = slope * eig - offset
            e, f = np.sqrt(expit(x)), np.sqrt(expit(-x))
            q = mean(state, np.diag(e**2))
            xi = e[:, None] * state * e / q
            p = np.linalg.eigvalsh(xi)
            relative = mean(xi, k) + log_z + p @ np.log(p)
            # Half squared distance of unit vectors avoids catastrophic
            # cancellation in E K E + F K F - K when q is very small.
            diff = sum((r[:, None] - r)**2 for r in (e, f))
            change = -.5 * diff * k
            weighted = change / np.outer(e, e)
            if offset == 0:
                direct = (np.outer(e, e) + np.outer(f, f) - 1) * k
                check(op(direct - change) < TOL, "unweighted disturbance")
            z = f / (1 + e)
            w = np.outer(z, z)
            schur = -4 * np.sinh((x[:, None] - x) / 4)**2 * 2 * w / (1 + w)**2 * k
            scale = slope**2 * v
            error = op(weighted - schur) / scale
            energy = mean(state, change) / q
            check(error < TOL and 0 < energy <= op(weighted) + TOL, "weighted disturbance")
            check(0 < relative <= binary(q) / q + energy, "postselection entropy")
            rows.append(dict(offset=offset, slope=slope, log_probability=math.log(q),
                             relative_entropy=relative, weighted_op_over_scale=op(weighted) / scale,
                             energy_over_q_scale=energy / scale, schur_error_over_scale=error))
    return rows


def signs(n):
    return 1. - 2. * ((np.arange(2**n)[:, None] >> np.arange(n)) & 1)


def information(joint):
    return float(rel_entr(joint, np.outer(joint.sum(axis=1), joint.sum(axis=0))).sum())


def ising(length, field):
    """Open L by L ferromagnet, coupling one. Split horizontally in half.
    The adjacent exterior row screens all rows beyond it by the Markov property.
    """
    spins = signs(length)
    between = np.exp(spins @ spins.T)
    row = np.exp((spins[:, 1:] * spins[:, :-1]).sum(axis=1) + field * spins.sum(axis=1))
    forward = [row]
    for _ in range(1, length // 2):
        forward.append(row * (between @ forward[-1]))
    boundary = between * np.outer(forward[-1], forward[-1])
    joint = boundary / boundary.sum()
    whole = information(joint)
    total = 0.
    for depth in reversed(range(len(forward))):
        check(abs(joint.sum() - 1) < TOL, "row probability")
        total += sum(information(np.stack([spin == 1, spin == -1]) @ joint) for spin in spins.T)
        if depth:
            conditional = forward[depth - 1][:, None] * between
            joint = (conditional / conditional.sum(axis=0)) @ joint
    if length == 4:
        # Independently sum all 65,536 configurations, retaining the full exterior.
        grid = signs(16).reshape(-1, 4, 4)
        bonds = (grid[:, 1:] * grid[:, :-1]).sum((1, 2)) + (grid[:, :, 1:] * grid[:, :, :-1]).sum((1, 2))
        probs = np.exp(bonds + field * grid.sum((1, 2))).reshape(256, 256)
        probs /= probs.sum()
        direct = sum(information(np.stack([spin == 1, spin == -1]) @ probs) for spin in signs(8).T)
        check(abs(information(probs) - whole) < TOL and abs(direct - total) < TOL, "direct enumeration")
    check(whole <= 2 * length, "ordinary area bound")
    if length == 8:
        check(total > 2 * length if field == 0 else total < 2 * length, "area control")
    return dict(L=length, field=field, twice_cut_weight=2 * length,
                block_information=whole, sum_site_information=total)


def experiment():
    tau = gibbs(PINNED)
    local = tau.reshape(2, 2, 2, 2).trace(axis1=1, axis2=3)
    check(op(local - np.diag(np.diag(local))) < TOL, "diagonal local profile")
    original = PINNED + H * (np.kron(local, I) + np.kron(I, local))
    check(op(original @ PINNED - PINNED @ original) > .01 and H * op(local) <= H, "weak field")
    return dict(h=H, t=T, field_norm=H * op(local), original_Z=mean(gibbs(original), ZI),
                pinned_Z=mean(tau, ZI), disturbance=disturbance(tau),
                reference=[purification(tau, np.diag(local), d) for d in (1, 6, 24, 120)],
                ising=[ising(n, f) for n in (2, 4, 6, 8) for f in (0., .05)])


def compare(a, b, path="data"):
    check(type(a) is type(b), f"{path} type changed")
    if isinstance(a, dict):
        check(a.keys() == b.keys(), f"{path} keys changed")
        for key in a:
            compare(a[key], b[key], f"{path}.{key}")
    elif isinstance(a, list):
        check(len(a) == len(b), f"{path} length changed")
        for i, (x, y) in enumerate(zip(a, b, strict=True)):
            compare(x, y, f"{path}[{i}]")
    elif isinstance(a, float):
        check(math.isclose(a, b, rel_tol=TOL, abs_tol=TOL), f"{path} changed")
    else:
        check(a == b, f"{path} changed")


def main(record):
    digest = hashlib.sha256(HERE.read_bytes()).hexdigest()
    data = dict(sources={HERE.name: digest}, tolerance=TOL, **experiment())
    encoded = json.dumps(data, allow_nan=False, indent=2) + "\n"
    check(hashlib.sha256(HERE.read_bytes()).hexdigest() == digest, "script changed during run")
    target = ROOT / "runs" / "sideinfo.json"
    if record:
        scratch = ROOT / "work" / "sidechecks"
        scratch.mkdir(parents=True, exist_ok=True)
        temp = scratch / "sideinfo.new"
        temp.write_text(encoded)
        temp.replace(target)
    compare(json.loads(encoded), json.loads(target.read_text()))
    print("Recorded" if record else "Rechecked", "sideinfo.json, script SHA-256", digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    main(parser.parse_args().record)
