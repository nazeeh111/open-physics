"""Verify the best continuous cost among sampled balanced partitions to a stated gap."""
from math import prod
from random import Random
from search import Proposals, canonical


def certify(data, job, gap=24):
    k = job["k"]
    b, extra = divmod(data.n, k)
    rng = Random(job["seed"])
    ids = sorted(range(data.n), key=lambda i: data.z[i])
    plan = Proposals(data, k)
    d = 1 << gap
    cuts, index, choices = [], {}, []
    winner = job["baselines"]["sample"]
    best = prod(t[1] for t in winner["norms"])
    known = {}
    for _ in range(job["sample"]):
        rng.shuffle(ids)
        groups, start = [], 0
        for j in range(k):
            end = start+b+int(j < extra)
            groups.append(ids[start:end])
            start = end
        state = canonical(groups)
        if state not in known:
            pts = next(plan.suggest_points(state, ()))
            lhs = plan.cut(state, (), pts)*(d+1)*data.S**max(k-data.n, 0)
            if lhs < best*d*data.S**max(data.n-k, 0):
                w = data.witness(state)
                pts = tuple(t[2] for t in w["norms"])
                score = prod(t[1] for t in w["norms"])
                if score < best:
                    best, winner = score, w
            if pts not in index:
                index[pts] = len(cuts)
                cuts.append(list(pts))
            known[state] = index[pts]
        choices.append(known[state])
    job["baselines"]["pool"] = winner
    if best < prod(t[1] for t in job["best"]["norms"]):
        job["best"] = winner
    job["pool"] = dict(choices=choices, points=cuts, gap=gap)
