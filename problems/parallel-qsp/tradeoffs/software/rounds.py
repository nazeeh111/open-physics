"""Run the nonlinear parallel estimator on aggregate cyclic measurement data.

The simulator samples group label counts and histograms, without creating an
array for every nominal copy. Its outputs are simulated sufficient statistics,
not experimental data. Only the simulation and the point fit need NumPy.
"""
import argparse
from fractions import Fraction as Q
from math import comb, cos, pi
from pathlib import Path
import check
from check import insist
from confidence import aggregate, at, certified, outward
from poly import save

BASE = Path(__file__).resolve().parent.parent/"statistics"


def probabilities(q, values, gap=False):
    import numpy as np
    theta = np.arccos(values)
    if gap:
        p = (1-np.cos(q*theta))/2
        return np.stack([1-p, p], axis=1)
    size = 4*q+1
    phase = 2*pi*np.arange(size)/size

    def f(x):
        z = np.exp(1j*x[:, :, None]*np.arange(2*q))
        return np.abs(z.sum(axis=2))**2/(2*q)
    p = (f(theta[:, None]+phase)+f(theta[:, None]-phase))/(2*size)
    insist(np.max(abs(p.sum(axis=1)-1)) < 2e-13, "pointer normalization")
    return p/p.sum(axis=1)[:, None]


def compositions(n, r):
    if r == 1:
        yield (n,)
        return
    for a in range(n+1):
        for rest in compositions(n-a, r-1):
            yield (a,)+rest


def batch(rng, m, q, values, count, gap):
    """Simulate the exact label description using double-precision probabilities."""
    import numpy as np
    rank = len(values)
    insist(comb(m+rank-1, rank-1) <= 20000, "use a small simulated spectrum")
    types = list(compositions(m, rank))
    weights = []
    for occupancy in types:
        prob, total = 1.0, 0
        for n, x in zip(occupancy, values):
            total += n
            prob *= comb(total, n)*x**n
        weights.append(prob)
    weights = np.array(weights)
    insist(abs(weights.sum()-1) < 1e-12, "sampling probabilities")
    drawn = rng.multinomial(count, weights/weights.sum())
    # A fixed constant label around the cycle forces +. Otherwise the sign is fair.
    mono = np.max(types, axis=1) == m
    plus = np.where(mono, drawn, rng.binomial(drawn, .5))
    p = probabilities(q, values, gap)

    def outcomes(nums):
        labels = np.asarray(nums) @ np.asarray(types)
        return np.sum([rng.multinomial(n, law) for n, law in zip(labels, p)], axis=0).tolist()

    return dict(rounds=count, positive_signs=int(plus.sum()),
                plus=outcomes(plus), minus=outcomes(drawn-plus))


def sample(k, q, spectrum, coeffs, seed, budget):
    import numpy as np
    rng = np.random.default_rng(seed)
    insist(sum(spectrum) == 1 and min(spectrum) > 0, "not a spectrum")
    values = np.array(list(map(float, spectrum)))
    m, n = k//2, budget*k
    mass = int(rng.binomial(budget, (1+sum(values**k))/2))
    return dict(k=k, q=q, chebyshev=coeffs, failure="1/20",
                mass=dict(rounds=budget, positive_signs=mass),
                pointer=batch(rng, m, q, values, n, False),
                gap=batch(rng, m, q, values, n, True))


def estimate(data, grid=4096):
    """Practical grid fit. The confidence calculation is independent of this step."""
    import numpy as np
    k, q, means, y, z = aggregate(data)
    (_, u), (n, vy), (_, vz) = means
    v, w = float(vy), float(vz)
    # Coarse minimization plus repeated refinement of each local minimum.
    y = np.array(list(map(float, y)))
    t = 1/(k*n)**.5
    z = float(z)

    def value(a):
        c = np.cos(a[:, None]*np.arange(1, q+1))
        f = np.sqrt(np.mean((v*c-y)**2, axis=1))
        g = abs(z-w*(1-c[:, -1]))/(t+np.minimum(1, q*a))
        return np.maximum(f, g)
    size = max(128*q, grid)
    x = np.linspace(0, pi/2, size+1)
    res = value(x)
    keep = (np.r_[np.inf, res[:-1]] >= res) & (np.r_[res[1:], np.inf] >= res)
    # A plateaulike objective may have many ties. Keep a bounded set of candidates.
    x, res = x[keep], res[keep]
    x = x[np.argsort(res)[:2*q+4]]
    step = pi/(2*size)
    for _ in range(6):
        trial = np.clip(x[:, None]+step*np.linspace(-1, 1, 33), 0, pi/2)
        local = value(trial.ravel()).reshape(trial.shape)
        x = trial[np.arange(len(x)), np.argmin(local, axis=1)]
        step /= 16
    phi = x[np.argmin(value(x))]
    return max(0., float(u))*sum(float(Q(a))*cos(l*phi) for l, a in data["chebyshev"])


def examples():
    # The near-pure spectra have kq arccos(lambda) close to sqrt(2/3).
    for i, (k, q) in enumerate([(8, 1), (16, 4), (32, 1), (32, 8), (64, 8)]):
        m = 3*(k*q)**2
        yield f"edge-{k}-{q}", k, q, [Q(m, m+1), Q(1, m+1)], 19043+i
    yield "interior-16-4", 16, 4, [Q(29, 32), Q(2, 32), Q(1, 32)], 19200
    yield "flat-16-2", 16, 2, [Q(1, 3)]*3, 19300
    yield "pure-32-4", 32, 4, [Q(1)], 19400


def row(name, data, state):
    from report import decimal
    k, q = data["k"], data["q"]
    alpha = data["chebyshev"]
    ideal = sum(p**k*sum(Q(a)*at(l, p) for l, a in alpha) for p in state)
    lo, hi, nodes = certified(data)
    lo, hi = outward(lo, hi)
    ua, ya, za = (data[s]["rounds"] for s in ("mass", "pointer", "gap"))
    return dict(case=name, k=k, q=q, true_lo=decimal(ideal, lower=True), true_hi=decimal(ideal),
                confidence_lo=decimal(lo), confidence_hi=decimal(hi), width=decimal(hi-lo),
                covered=lo <= ideal <= hi, nodes=nodes, rounds=ua+ya+za,
                copies=k*ua+(k//2)*(ya+za), walks_upper=(k//2)*((2*q-1)*ya+q*za))


def study(root, simulate=False, use_fit=False, only=None):
    from report import as_csv
    root = Path(root)
    if simulate:
        root.mkdir(parents=True, exist_ok=True)
    rows = []
    for name, k, q, state, seed in examples():
        if only and name not in only:
            continue
        path = root/(name+".json")
        response = [[0, "1/2"], [2*k*q, "1/2"]]
        size = 1000000
        if simulate:
            record = sample(k, q, state, response, seed, size)
            if path.exists():
                insist(check.load(path) == record, "record changed, choose a new --root")
            else:
                save(path, record)
        data = check.load(path)
        n = size*k
        insist((data["k"], data["q"], data["chebyshev"]) == (k, q, response)
               and data["failure"] == "1/20" and data["mass"]["rounds"] == size
               and data["pointer"]["rounds"] == data["gap"]["rounds"] == n, "case changed")
        result = row(name, data, state)
        rows.append(result)
        if use_fit:
            fit = estimate(data)
            lower, upper = (float(result[x]) for x in ("confidence_lo", "confidence_hi"))
            out = f"fit={fit:.10g} clipped={min(max(fit, lower), upper):.10g}"
        else:
            out = ""
        print(name, result["true_lo"], result["confidence_lo"], result["confidence_hi"],
              result["nodes"], out, flush=True)
    insist(rows, "nothing selected")
    if not only:
        csv = as_csv(rows)
        dest = root/"confidence.csv"
        if simulate and not dest.exists():
            dest.write_text(csv)
        insist(dest.read_bytes() == csv.encode(), "confidence report mismatch")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--simulate", action="store_true")
    ap.add_argument("--fit", action="store_true")
    ap.add_argument("--case", action="append")
    ap.add_argument("--root", type=Path, default=BASE)
    ap.add_argument("--record", type=Path, help="Fit one record instead of the benchmark")
    a = ap.parse_args()
    if a.record:
        data = check.load(a.record)
        fit = estimate(data)
        lo, hi, nodes = certified(data)
        lower, upper = outward(lo, hi)
        clipped = min(max(Q(fit), lower), upper)
        print("fit", fit, "clipped", float(clipped), "interval", lower, upper,
              "failure <=", data["failure"], "nodes", nodes)
    else:
        study(a.root, a.simulate, a.fit, a.case)
