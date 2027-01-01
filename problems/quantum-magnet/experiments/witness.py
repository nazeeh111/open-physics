"""Four-spin perturbation, Gibbs filters and transported witnesses.

./run experiments/witness.py recomputes the record without changing it.
Only --record replaces runs/witness.json. All checks use dense finite matrices.
"""
import argparse
import hashlib
import json
import math
from functools import reduce
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.linalg import eigvalsh, expm


HERE = Path(__file__).resolve()
ROOT = HERE.parents[1]
TOL = 3e-10
N, FIELD, COUPLING, P = 4, 1., .015, .1
D = 2**N
I, X, Z = np.eye(2), np.array([[0., 1.], [1., 0.]]), np.diag([1., -1.])
SITES = frozenset(range(N))
# Edge i carries X_i Z_{i+1}. The commuting part has only one-site terms.
EDGE = [frozenset((i, (i + 1) % N)) for i in range(N)]
SETS = [frozenset(a) for j in range(N + 1) for a in combinations(range(N), j)]


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def op(a):
    return float(np.linalg.norm(a, ord=2))


def comm(a, b):
    return a @ b - b @ a


def site(i, a):
    return reduce(np.kron, (a if j == i else I for j in range(N)))


def support(a):
    return frozenset().union(*(EDGE[i] for i in a))


def components(a):
    rest = set(a)
    parts = []
    while rest:
        part = frozenset([min(rest)])
        while True:
            more = frozenset(i for i in rest - part if EDGE[i] & support(part))
            if not more:
                break
            part |= more
        rest -= part
        parts.append(part)
    return tuple(parts)


PARTS = {a: components(a) for a in SETS}
CLUSTERS = [a for a in SETS if len(PARTS[a]) == 1]


def weights():
    # Each vertex subset corresponds to one collection of connected components.
    z = {u: sum((-1)**len(PARTS[a]) * P**len(a) for a in SETS if a <= u)
         for u in SETS}
    ratios = [z[u] / z[u - {i}] for u in SETS for i in u]
    check(.5 <= min(ratios) <= max(ratios) <= 1, "signed partition ratios")
    w = {}
    for a in SETS:
        free = frozenset(i for i in SITES if not EDGE[i] & support(a))
        w[a] = P**len(a) * z[free]
    err = max(abs(sum(w[b] for b in SETS if set(PARTS[a]) <= set(PARTS[b]))
                  - P**len(a)) for a in SETS)
    check(min(w.values()) > 0 and err < TOL, "cluster law or inclusion probability")
    return w, dict(min_partition_ratio=min(ratios), min_weight=min(w.values()),
                   max_inclusion_error=err)


def filters(k0, terms):
    """Compute the scaled inclusion-exclusion differences without cancellation.

    F_a(t) = p^(-|a|) sum_{b subset a} (-1)^(|a|-|b|) exp(-t K_b).
    Differentiate before taking differences. Only F_empty(0) is nonzero.
    Direct exponentials for every subset independently check the result.
    """
    half, inv = expm(k0/2), expm(-k0/2)
    blocks = {a: slice(i*D, (i+1)*D) for i, a in enumerate(SETS)}
    generator = np.zeros((len(SETS)*D,)*2)
    direct = {}
    for a, ix in blocks.items():
        k = k0 + sum(terms[i] for i in a)
        direct[a] = half @ expm(-k) @ half
        generator[ix, ix] = -k
        for i in a:
            generator[ix, blocks[a - {i}]] = -terms[i]/P
    columns = expm(generator)[:, :D]
    diff = {a: half @ columns[ix] @ half for a, ix in blocks.items()}
    errors = []
    for a in SETS:
        raw = sum((-1)**len(a - b) * direct[b] for b in SETS if b <= a)
        errors += [op(P**len(a)*diff[a] - raw), op(diff[a] - diff[a].T)]
        factored = reduce(np.matmul, (diff[g] for g in PARTS[a]), np.eye(D))
        errors.append(op(diff[a] - factored))
        check(op(diff[a]) <= (math.expm1(math.exp(FIELD)*COUPLING)/P)**len(a) + TOL,
              "ordered word norm bound")
    qnorm, r = {}, {}
    nearest, nonunitary, eigenvalues = [], [], []
    for g in CLUSTERS:
        q = np.eye(D) + diff[g]
        vals, vecs = np.linalg.eigh(q)
        eigenvalues.extend(vals.tolist())
        check(0 < vals.min() <= vals.max() < 2, "filter positivity")
        qnorm[g] = float(vals[-1])
        r[g] = inv @ (vecs * np.sqrt(vals)) @ vecs.T @ half
        errors.append(op(r[g] @ inv @ inv @ r[g].T - inv @ q @ inv))
        for i in SITES - support(g):
            errors.extend(op(comm(r[g], site(i, a))) for a in (X, Z))
        nearest.append((op(r[g] - np.eye(D)) +
                        op(np.linalg.inv(r[g]) - np.eye(D)))**(1/len(g)))
        if len(g) == 1:
            nonunitary.append(op(r[g].T @ r[g] - np.eye(D)))
    check(max(errors) < TOL and max(nearest) < .5 and min(nonunitary) > .1,
          "filter factorization, locality or distance from identity")
    return r, qnorm, dict(clusters=len(CLUSTERS), max_residual=max(errors),
                          q_eigenvalue_range=[min(eigenvalues), max(eigenvalues)],
                          max_near_identity_root=max(nearest),
                          min_singleton_nonunitarity=min(nonunitary))


def purification(tau0):
    # S_0,...,S_3,E_0,...,E_3. Every dressed penalty uses all four E spins.
    phase = np.array([(-1)**math.comb(x.bit_count(), 2) for x in range(D)])
    dress = np.tile(phase, D)
    psi = np.diag(np.sqrt(np.diag(tau0)) * phase).reshape(-1)
    pair = expm(-FIELD*Z/2).reshape(-1)
    penalty = np.eye(4) - np.outer(pair, pair) / (pair @ pair)
    projectors = []
    for i in range(N):
        order = [i, N+i] + [j for j in range(2*N) if j not in (i, N+i)]
        perm = [order.index(j) for j in range(2*N)]
        a = np.kron(penalty, np.eye(D*D//4))
        a = a.reshape([2]*(4*N)).transpose(perm + [j+2*N for j in perm]).reshape(a.shape)
        projectors.append(dress[:, None] * a * dress[None, :])
    for i, a in enumerate(projectors):
        check(np.linalg.norm(a - a.T) < TOL and np.linalg.norm(a @ psi) < TOL,
              "reference penalty")
        check(np.linalg.norm(comm(a, np.kron(site(i, X), np.eye(D)))) > .1,
              "penalty misses its physical spin")
        for j in range(N):
            check(np.linalg.norm(comm(a, np.kron(np.eye(D), site(j, X)))) > .1,
                  "missing shared discarded spin")
            if j != i:
                for b in (X, Z):
                    check(np.linalg.norm(comm(a, np.kron(site(j, b), np.eye(D)))) < TOL,
                          "reference physical support")
    return psi, projectors


def transport(a, r, psi, projectors):
    """Inspect the joint system, including the shared discarded spins."""
    transform = np.kron(r, np.eye(D))
    inverse = np.kron(np.linalg.inv(r), np.eye(D))
    v = transform @ psi
    v /= np.linalg.norm(v)
    m = [transform @ p @ inverse for p in projectors]
    errors = [np.linalg.norm(b @ b - b) for b in m]
    errors.extend(np.linalg.norm(b @ v) for b in m)
    c = np.zeros((N, N))
    for i, b in enumerate(m):
        touching = [g for g in PARTS[a] if i in support(g)]
        allowed = frozenset([i]).union(*(support(g) for g in touching))
        for j in SITES - allowed:
            for u in (X, Z):
                errors.append(np.linalg.norm(comm(b, np.kron(site(j, u), np.eye(D)))))
        for j in range(i):
            errors.append(np.linalg.norm(comm(b, m[j])))
            mixed = comm(b, m[j].T)
            if j not in allowed:
                errors.append(np.linalg.norm(mixed))
            c[i, j] = c[j, i] = op(mixed)
    row = float(c.sum(axis=1).max())
    g = sum(b.T @ b for b in m)
    strength = sum(op(b)**2 for b in m)
    check(N-TOL <= strength <= 2*N, "total witness strength")
    spec = np.linalg.eigvalsh(g)
    errors.append(abs(spec[0]))
    margin = float(np.linalg.eigvalsh(g @ g - (1-row)*g)[0])
    check(max(errors) < TOL and margin >= -TOL and row < .5 and spec[1] >= 1-row-TOL,
          "transported idempotents, support or spectral inequality")
    # The adjoint cannot substitute for the inverse in the similarity.
    wrong = max(np.linalg.norm(transform @ p @ transform.T @ v) for p in projectors)
    if a == frozenset([0]):
        check(wrong > .01 and row > .1, "inactive adjoint or mixed commutator test")
    column = v.reshape(D, D)
    return column @ column.T, dict(edges=sorted(a), row_sum=row, gap=float(spec[1]),
                                   filter_condition=float(np.linalg.cond(r)), strength=strength,
                                   square_margin=margin, max_residual=float(max(errors)),
                                   adjoint_instead_of_inverse=float(wrong))


def controls(tau, trial):
    # Delete the least populated energy eigenstate, then normalize.
    values, basis = np.linalg.eigh(tau)
    bad = (tau - values[0]*np.outer(basis[:, 0], basis[:, 0])) / (1-values[0])
    dist = float(np.abs(np.linalg.eigvalsh(bad - tau)).sum())
    lower = float(eigvalsh(bad, tau)[0])
    check(abs(dist - 2*values[0]) < TOL and abs(lower) < TOL and
          dist < np.abs(np.linalg.eigvalsh(trial - tau)).sum(),
          "trace-closer control should destroy the lower comparison")
    return dict(trace_norm=dist, lower_order=lower)


def experiment():
    k0 = FIELD * sum(site(i, Z) for i in SITES)
    terms = [COUPLING * site(i, X) @ site((i+1) % N, Z) for i in range(N)]
    k = k0 + sum(terms)
    for i, term in enumerate(terms):
        check(abs(op(comm(term, k0)) - 2*FIELD*COUPLING) < TOL and
              abs(op(comm(term, terms[(i+1) % N])) - 2*COUPLING**2) < TOL,
              "inactive physical perturbation")
    half, inv = expm(k/2), expm(-k/2)
    tilt = max(op(half @ site(i, b) @ inv) for i in SITES
               for b in (X, Z, 1j*X@Z, (X+Z@X)/2))
    bound = math.exp(FIELD)/(1-2*COUPLING*math.exp(FIELD))
    check(1 < tilt < bound, "one-site half tilt")
    w, law = weights()
    r, qnorm, report = filters(k0, terms)
    gibbs, g0 = expm(-k), expm(-k0)
    tau, tau0 = gibbs/np.trace(gibbs), g0/np.trace(g0)
    psi, projectors = purification(tau0)
    kept, lost = np.zeros_like(k), np.zeros_like(k)
    rows, errors = [], []
    for a in SETS:
        f = reduce(np.matmul, (r[g] for g in PARTS[a]), np.eye(D))
        branch = w[a] * f @ g0 @ f.T
        reduced, row = transport(a, f, psi, projectors)
        errors.append(op(reduced - branch/np.trace(branch)))
        row["retained"] = all(len(g) <= 1 for g in PARTS[a])
        row["thermal_mass"] = float(np.trace(branch)/np.trace(gibbs))
        rows.append(row)
        if row["retained"]:
            kept += branch
        else:
            lost += branch
    errors.append(op(kept + lost - gibbs))
    check(max(errors) < TOL, "physical Gibbs identity or partial trace")
    # Delete one offending cluster. For each fixed g the deletion is injective.
    ceiling = sum(qnorm[g] * max(w[a] / w[a-g] for a in SETS if g in PARTS[a])
                  for g in CLUSTERS if len(g) > 1)
    mass = float(np.trace(lost)/np.trace(gibbs))
    tail = float(eigvalsh(lost, gibbs)[-1])
    check(0 < mass < tail < ceiling < .5, "discarded operator comparison")
    trial = kept/np.trace(kept)
    rel = eigvalsh(trial, tau)
    check((1-ceiling)/(1-mass) <= rel[0] <= 1 <= rel[-1] <= 1/(1-mass),
          "normalized retained state comparison")
    kept_rows = [x for x in rows if x["retained"]]
    check(len(kept_rows) == 7 and len(rows) == 16 and
          min(x["filter_condition"] for x in rows if len(x["edges"]) == 1) > 1.1 and
          abs(rows[0]["gap"]-1) < TOL, "branch coverage or unfiltered gap")
    return dict(spins=N, field=FIELD, coupling=COUPLING, p=P, cutoff=1,
                largest_tested_tilt=tilt, tilt_bound=bound, law=law, filters=report,
                gibbs_and_marginal_residual=max(errors), lost_mass=mass,
                lost_relative_max=tail, deletion_bound=ceiling,
                trial_trace_norm=float(np.abs(np.linalg.eigvalsh(trial - tau)).sum()),
                trial_order=[float(rel[0]), float(rel[-1])],
                trace_control=controls(tau, trial), branches=rows)


def compare(a, b, path="data"):
    check(type(a) is type(b), f"{path} type changed")
    if isinstance(a, dict):
        check(a.keys() == b.keys(), f"{path} keys changed")
        for key in a:
            compare(a[key], b[key], f"{path}.{key}")
    elif isinstance(a, list):
        check(len(a) == len(b), f"{path} length changed")
        for i, (new, old) in enumerate(zip(a, b, strict=True)):
            compare(new, old, f"{path}[{i}]")
    elif isinstance(a, float):
        check(math.isclose(a, b, rel_tol=TOL, abs_tol=TOL), f"{path} changed")
    else:
        check(a == b, f"{path} changed")


def main(record):
    digest = hashlib.sha256(HERE.read_bytes()).hexdigest()
    data = dict(sources={HERE.name: digest}, tolerance=TOL, **experiment())
    encoded = json.dumps(data, indent=2, allow_nan=False) + "\n"
    check(hashlib.sha256(HERE.read_bytes()).hexdigest() == digest, "script changed during run")
    target = ROOT / "runs" / "witness.json"
    if record:
        scratch = ROOT / "work" / "witness-checks"
        scratch.mkdir(parents=True, exist_ok=True)
        path = scratch / "witness.new"
        path.write_text(encoded)
        path.replace(target)
    compare(json.loads(encoded), json.loads(target.read_text()))
    print("Recorded" if record else "Rechecked", "witness.json, script SHA-256", digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    main(parser.parse_args().record)
