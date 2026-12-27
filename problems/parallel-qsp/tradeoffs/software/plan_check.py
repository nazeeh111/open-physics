"""Independent sample budget verifier and rational readout. Standard library only.

Run against the original target and user-specified external error assumptions.
The result minimizes a sufficient budget among the supplied candidates.
It does not certify either a physical device or the best possible estimator.
"""
from fractions import Fraction as Q
from math import comb, prod, ceil
import argparse
import json
import hashlib

import check
import walk_check
from check import insist, load, nat, rational

METHODS = ("exact", "carrier", "mesh", "matching", "effects")


def log_upper(x):
    """Upper bound log(x) by range reduction and a rational positive series."""
    x = Q(x)
    insist(x >= 1, "log domain")
    r = max(0, x.numerator.bit_length() - x.denominator.bit_length())
    if (1 << r) > x:
        r -= 1

    def part(v):
        insist(1 <= v <= 2, "log reduction")
        t = (v-1)/(v+1)
        return 2*(sum(t**j/j for j in range(1, 42, 2)) +
                  t**43/(43*(1-t*t)))

    return r*part(Q(2)) + part(x/(1 << r))


def upper(x, digits=72):
    """Outward rounding. The positive exponent adapts to small quantities."""
    x = Q(x)
    insist(x >= 0, "negative bound")
    den = 1 << max(0, digits+x.denominator.bit_length()-x.numerator.bit_length())
    return Q(ceil(x*den), den)


def laws(gates, q):
    """Actual walk probabilities in the monomial basis on [0,1].

    The independent norm reader will evaluate them with x=(1+t)/2, |t|<=1.
    Here we directly return polynomials in t.
    """
    for g in gates["gates"]:
        terms = walk_check.probability(g, 2*q)
        y, t, u = [0], [1], [Q(1, 2), Q(1, 2)]
        for c in terms:
            y = check.plus(y, [v*c for v in t])
            t, u = u, check.plus(check.multiply([1, 1], u), [-v for v in t])
        yield y


def dual_second(k, q, gates, dual):
    """Bound the product of k ordinary slot probabilities, without the scale."""
    weights = [rational(w) for w in dual["weights"]]
    insist(len(weights) == len(gates["gates"]) == k and min(weights) > 0,
           "invalid geometric mean weights")
    total = [Q(0)]
    for p, w in zip(laws(gates, q), weights):
        total = check.plus(total, [w*v for v in p])
    _, ub = check.enclosure(total, dual["norm"])
    # AM-GM first across slots, then maximize the weighted linear combination.
    return min(Q(1), (ub/k)**k / prod(weights))


def count_second(cert):
    """Bound each squared count table by its elevated Bernstein controls."""
    total = Q(0)
    for line in cert["rows"]:
        b = Q(line["local"]["bound"]) if line["local"] is not None else Q(1)
        t = list(map(Q, line["table"]))
        n, top = line["trials"], max(map(abs, t))
        insist(top > 0, "empty sampled row")
        d = 8*n
        bound = max(sum(t[i]**2*comb(n, i)*comb(d-n, j-i)
                        for i in range(max(0, j-d+n), min(n, j)+1))/comb(d, j)
                    for j in range(d+1))
        total += b*bound/top
    return Q(cert["bound"])*total


def parameters(eta, delta, tail):
    eta, delta, tail = map(rational, (eta, delta, tail))
    insist(0 < eta and 0 < delta < 1 and 0 <= tail < eta, "invalid error assumptions")
    return eta, delta, tail


def candidate(inp, method, payload, eta, delta, tail):
    k, q, _ = check.target(inp)
    eta, delta, tail = parameters(eta, delta, tail)
    cert, gates = payload["certificate"], payload["walk"]
    insist(method in METHODS, "unrecognized plan")
    if method == "effects":
        insist(cert["kind"] == "effects", "incorrect score class")
    else:
        name = "exact" if method == "matching" else method
        insist(cert["kind"] == "product" and cert["variant"] == name, "incorrect partition")
    # walk_check includes check.verify against the original target.
    actual = walk_check.verify(inp, cert, gates)
    if method == "matching":
        import pair_check
        pair_check.verify(inp, cert)
    raw = rational(cert["bound"] if method == "effects" else cert["compiled"]["amplitude"])
    if method == "effects":
        v = count_second(cert)
    else:
        v = raw**2 * dual_second(k, q, gates, payload["dual"])
    insist(0 <= v <= raw**2, "invalid second-moment certificate")
    # A zero bound means the output is a.s. zero in this experiment.
    # The max with a tiny positive floor keeps the rational readout defined.
    v = min(raw**2, upper(max(v, Q(1, 1 << 200))))
    bias = upper(actual["total_bias"]+tail)
    slack = eta-bias
    if slack > 0:
        mult = 2*log_upper(2/delta)/slack**2
        count = ceil(mult*v)
        hoeffding = ceil(mult*raw**2)
        tilt = slack/v
    else:
        count, hoeffding, tilt = None, None, None
    depth = actual["depth"]
    return dict(shots=count, copies=None if count is None else count*k,
                calls=None if count is None else depth*k*count, depth=depth,
                range_shots=hoeffding, bound=upper(raw), second=v, bias=bias, tilt=tilt)


def verify(inp, plan, eta=Q(1,40), delta=Q(1,20), tail=Q(0), expect=()):
    """All guarantees are relative to the external target and error parameters."""
    eta, delta, tail = parameters(eta, delta, tail)
    insist(plan["format"] == "pqsp-program-1", "program format")
    pool = plan["candidates"]
    insist(type(pool) is dict and pool and set(expect).issubset(pool), "missing candidate")
    info = {m: candidate(inp, m, payload, eta, delta, tail) for m, payload in pool.items()}
    eligible = [(r["shots"], r["depth"], m) for m, r in info.items() if r["shots"] is not None]
    selected = min(eligible)[2] if eligible else None
    return selected, info


def fingerprint(payload):
    # This is a mix-up check, not an attestation of the sampling procedure.
    buf = json.dumps(payload, default=str, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(buf).hexdigest()


def sampling(payload):
    """Each tuple contains row probability and the signed count-table base."""
    cert = payload["certificate"]
    if cert["kind"] == "product":
        return [(Q(1), [Q(0), Q(cert["compiled"]["amplitude"])])]
    a = Q(cert["bound"])
    out = []
    for line in cert["rows"]:
        b = Q(line["local"]["bound"]) if line["local"] is not None else Q(1)
        t = list(map(Q, line["table"]))
        top = max(map(abs, t))
        out.append((b*top/a, [a*s/top for s in t]))
    insist(sum(r for r, _ in out) == 1, "sampling distribution")
    return out


def readout(payload, budget, history):
    """Rows are arrays of [negative-sign count, positive-sign count]."""
    rows = sampling(payload)
    insist(len(history) == len(rows) and budget["shots"] is not None, "readout dimensions")
    count, result = 0, Q(0)
    t = budget["tilt"]
    for (_, scores), pairs in zip(rows, history):
        insist(len(scores) == len(pairs), "count table dimensions")
        for value, pair in zip(scores, pairs):
            minus, plus = map(nat, pair)
            count += minus + plus
            result += (plus-minus)*6*value/(6+(t*value)**2)
    insist(count == budget["shots"], "shot count mismatch")
    return result/count


def estimate_bounds(x, eta, bits=96):
    """Serialize even a long sum of rational scores without enormous denominators."""
    den = 1 << bits
    low = Q((x*den)//1, den)
    high = Q(ceil(x*den), den)
    return dict(estimate_enclosure=[low, high], interval=[low-eta, high+eta])


def arguments(p):
    p.add_argument("input")
    p.add_argument("plan")
    p.add_argument("--eta", type=Q, default=Q(1,40), help="total absolute error")
    p.add_argument("--delta", type=Q, default=Q(1,20), help="failure probability")
    p.add_argument("--tail", type=Q, default=Q(0), help="external deterministic error allowance")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    arguments(p)
    p.add_argument("--expect", action="append", choices=METHODS)
    p.add_argument("--method", choices=METHODS, help="choose this instrument for the readout")
    p.add_argument("--histogram", help="read actual signs and counts of the selected instrument")
    args = p.parse_args()
    inp, plan = load(args.input), load(args.plan)
    if not isinstance(plan, dict) or plan.get("format") != "pqsp-program-1":
        raise SystemExit("Expected a plan. For a saved study use menus.py --export CASE --output FILE.")
    selected, reports = verify(inp, plan, args.eta, args.delta, args.tail, args.expect or ())
    if args.method:
        insist(args.method in reports and reports[args.method]["shots"] is not None,
               "requested instrument unavailable")
        selected = args.method
    output = dict(selected=selected, candidates=reports)
    if selected is not None:
        output["program"] = fingerprint(plan["candidates"][selected])
    if args.histogram:
        history = load(args.histogram)
        insist(selected is not None and history["method"] == selected, "chosen program differs")
        insist(history["program"] == output["program"], "histogram from another program")
        x = readout(plan["candidates"][selected], reports[selected], history["rows"])
        output.update(estimate_bounds(x, args.eta))
    print(json.dumps(output, indent=2, default=str))
    if selected is None:
        raise SystemExit("no candidate meets the supplied budget")


if __name__ == "__main__":
    main()
