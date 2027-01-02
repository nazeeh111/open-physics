"""Verify endpoint assignments, bounded discrepancy and continuous norm ratios."""
import argparse
from fractions import Fraction as Q
from math import isqrt

from bounds import Norms, log_dyadic
from cutoff import at_least
from packet_io import digest, encode, problem, read, require


def counts(k, n, sites, rows):
    require(type(rows) is list and len(rows) == k, "bad table height")
    for row in rows:
        require(type(row) is list and len(row) == len(sites) and
                all(type(x) is int and x >= 0 for x in row), "bad count")
        require(n//k <= sum(row) <= (n+k-1)//k, "unbalanced packet")
    for (_, _, c), col in zip(sites, zip(*rows), strict=True):
        require(sum(col) == c, "changed root multiplicity")


def log_ratio(value, bits):
    """Bounds for 2^bits log(value)."""
    x, y = log_dyadic((value.numerator, 0), bits)
    a, b = log_dyadic((value.denominator, 0), bits)
    return x-b, y-a


def select(total, k, squares, sites, bits):
    """Independently bracket logarithmic votes, resolving close ties exactly."""
    l2, h2 = log_ratio(Q(2), bits)
    charges = [log_ratio(1/sq, bits) if sq else None for sq in squares]
    t = 6
    while k << t <= total:
        t += 1
    for depth in range(t-1, 5, -1):
        budget = total//(1 << depth)-k
        cap = Q(1, 1 << (2*depth))
        for positive in (True, False):
            vals, low, high = [], 0, 0
            for sq, charge, (x, _, count) in zip(squares, charges, sites):
                if not x or (x < 0) != positive:
                    continue
                a, b = charge if sq > cap else (2*depth*l2, 2*depth*h2)
                low += count*a
                high += count*b
                vals.append((max(sq, cap), count))
            shift = 2*depth*budget
            if high <= shift*l2 or (low <= shift*h2 and at_least(vals, shift)):
                return depth
    return 0


def audit(data, rows, aligned=True, cut=None, pivots=False):
    """Independently check allocation properties. No sorting or pivot replay."""
    k, n, sites = problem(data)
    require(type(aligned) is bool, "bad allocation mode")
    counts(k, n, sites, rows)
    beta, regular, t2 = [], [], []
    minority = [0, 0]
    for x, h, c in sites:
        denominator = (1+abs(x))**2+h
        beta.append(4*(1+abs(x))/denominator)
        t2.append(((1-abs(x))**2+h)/denominator)
        regular.append(t2[-1] >= Q(1, 4))
        if x:
            minority[int(x > 0)] += c
    total = sum(b*c for b, (_, _, c) in zip(beta, sites))
    bits = n.bit_length()+20
    require(type(pivots) is bool, "invalid regular mode")
    if cut is not None:
        require(type(cut) is int, "invalid cutoff")
    diagnostic = -1 if cut == -1 else select(total, k, t2, sites, bits)
    cyclic = cut == -2
    if cyclic:
        require(aligned and not pivots, "wrong cyclic mode")
        # Independently count residue-class intersections of each sorted run.
        # This proves the prefix property simultaneously for every threshold.
        restart = sum(c for (_, _, c), ok in zip(sites, regular) if ok) >= 3*k
        offset = 0
        for positive in (True, False):
            if restart:
                offset = 0
            indices = [i for i, (x, _, _) in enumerate(sites)
                       if not regular[i] and (x > 0) == positive]
            for i in sorted(indices, key=lambda j: (t2[j], j)):
                end = offset+sites[i][2]
                for j, row in enumerate(rows):
                    require((end-1-j)//k-(offset-1-j)//k == row[i], "broken cyclic prefix")
                offset = end
    else:
        require(cut is None or cut == diagnostic, "wrong dyadic threshold")
        cut = diagnostic
    facts = {"minority": min(minority), "branch": "small", "cut": cut, "t": diagnostic}
    if not cyclic and cut <= 0 and total <= 64*k:
        return facts

    if cyclic:
        delta = Q(1, 1 << max(6, diagnostic))
    else:
        delta = Q(1, 1 << cut) if cut > 0 else k/total
    cutoff = delta**2
    scale = 1 << bits
    tau, _ = log_ratio(1/delta, bits)
    tolerance = scale//1024
    # Work with twice the vote scale to avoid a rounded division by two.
    # One downward log approximation per site, plus checked aggregate slack.
    signed = [[0]*k for _ in range(4)]
    share_beta = [Q(0)]*k
    full_beta = Q(0)
    places = [0]*k
    negative = positive = nr = 0
    for i, (x, _, c) in enumerate(sites):
        if regular[i]:
            nr += c
            full_beta += beta[i]*c
            for j, row in enumerate(rows):
                share_beta[j] += row[i]*beta[i]
                places[j] += row[i]
        else:
            negative += c*(x > 0)
            positive += c*(x < 0)
            col = [row[i] for row in rows]
            require(max(col)-min(col) <= 2, "nonregular site spread")
        if not x:
            continue
        value = t2[i] if regular[i] else max(t2[i], cutoff)
        low, high = log_ratio(1/value, bits)
        require((high-low)*4*n < tolerance, "vote precision")
        board = signed[2*int(regular[i])+int(x > 0)]
        for j, row in enumerate(rows):
            board[j] += low*row[i]
    crossing = bool(negative and positive and (negative-1)//k == (negative+nr)//k)
    paired = aligned and nr >= 3*k
    mode = ("short" if nr < 8*k else "split") if pivots else "rows"
    facts.update(branch=("aligned-" if paired else "")+mode, crossing=crossing)
    if cyclic:
        facts["branch"] = "restart" if restart else "through"
    for j, row in enumerate(rows):
        require(abs(k*places[j]-nr) <= 4*k, "regular places")
        require(abs(k*(sum(row)-places[j])-(n-nr)) <= 3*k, "nonregular places")
        require(abs(k*share_beta[j]-full_beta) <= (88 if pivots else 60)*k, "regular beta error")
        require(k*(sum(b*c for b, c in zip(beta, row))+91) >= 3*total/16,
                "insufficient packet decay")
    for i, votes in enumerate(signed):
        avg = sum(votes)
        bound = 4*tau if i < 2 else (48 if pivots else 20)*scale
        require(max(abs(k*v-avg) for v in votes) <= k*(bound+tolerance),
                "vote imbalance")
    if paired:
        for board in signed[:2]:
            peak = 0
            for entry in reversed(board):
                peak = max(peak, entry)
                require(peak-entry <= tolerance, "side profiles out of order")
            require(max(board)-min(board) <= 2*tau+tolerance, "unsigned span")
        # Substitute the mean regular contributions before testing E_k.
        a, b = sum(signed[2]), sum(signed[3])
        mass = min(sum(signed[0])+a, sum(signed[1])+b)
        overlap = sum(min(k*p+a, k*m+b) for p, m in zip(signed[0], signed[1]))
        budget = max(min(2*j*tau, mass)*(k-j) for j in range(k//2+1))
        require(k*mass-overlap <= budget+k*tolerance, "finite profile inequality")
    w = [p-m for p, m in zip(signed[0], signed[1])]
    wide = not paired if cyclic else crossing
    require(max(w)-min(w) <= (4 if wide else 2)*tau+tolerance,
            "signed span")
    return facts


def sqrt_bound(x, y, up):
    """Outward millionths of the amplitude. For giant ratios report logs alone."""
    a, b, e = x[0], y[0], x[1]-y[1]
    if e+a.bit_length()-b.bit_length() > 500:
        return None
    if e+a.bit_length()-b.bit_length() < -2:
        return 0 if not up else 1000000
    if e > 0:
        a <<= e
    else:
        b <<= -e
    val = isqrt((a*10**12)//b)
    return val+int(up and val*val*b < a*10**12)


def assess(data, rows, bits=20, witnesses=None):
    """Recompute a continuous enclosure for an arbitrary feasible table."""
    k, n, sites = problem(data)
    counts(k, n, sites, rows)
    require(type(bits) is int and 4 <= bits <= 60, "bits outside 4..60")
    engine = Norms(k, n, sites, bits)
    total = [c for _, _, c in sites]
    if witnesses is None:
        samples = [None]*(k+1)
    else:
        require(type(witnesses) is list and len(witnesses) == k+1 and
                all(type(a) is int for a in witnesses), "bad witnesses")
        samples = witnesses
    seen, proof, visits = {}, [], 0
    for row, x in zip([total]+rows, samples, strict=True):
        key = (tuple(row), x)
        if key not in seen:
            seen[key] = engine.row(row, x)
            visits += seen[key][3]
        proof.append(seen[key])
    full_lo, full_hi = proof[0][:2]
    cap_lo, cap_hi = engine.endpoints(total)
    packet_lo = packet_hi = (1, 0)
    for lo, hi, _, _ in proof[1:]:
        packet_lo = engine.math.multiply(packet_lo, lo, False)
        packet_hi = engine.math.multiply(packet_hi, hi, True)

    def logs(lo, hi):
        work = bits+26
        l = log_dyadic(lo, work)[0]-log_dyadic(full_hi, work)[1]
        h = log_dyadic(hi, work)[1]-log_dyadic(full_lo, work)[0]
        # The ratio is at least one and is still squared.
        low, high = max(0, l >> 21), -((-h) >> 21)
        require(0 <= high-low <= 64, "log tolerance exceeded")
        return [low, high]

    k_lo, k_hi = sqrt_bound(packet_lo, full_hi, False), sqrt_bound(packet_hi, full_lo, True)
    amplitude = None if k_lo is None or k_hi is None else [max(10**6, k_lo), k_hi]
    result = {"log_cost": logs(packet_lo, packet_hi), "log_loss": logs(cap_lo, cap_hi),
              "amplitude_millionths": amplitude, "witnesses": [row[2] for row in proof]}
    return result, visits


def witness_encoding(result):
    """Keep ordinary records unchanged. Giant grid indices have a canonical hex form."""
    points = result["witnesses"]
    if any(x.bit_length() > 2048 for x in points):
        result["witnesses"] = [hex(x) for x in points]
        return "ends-5"
    return "ends-4"


def fraction_string(value):
    """A computed auxiliary bound may have twice the bit length of the input."""
    a, b = value.numerator, value.denominator
    if max(a.bit_length(), b.bit_length()) <= 2048:
        return str(value)
    return hex(a)+"/"+hex(b)


def certify(data, rows, bits, aligned=True, cut=None, pivots=False):
    facts = audit(data, rows, aligned, cut, pivots)
    result, _ = assess(data, rows, bits)
    return {"version": witness_encoding(result), "input": digest(data), "bits": bits,
            "rows": rows, "aligned": aligned, "cut": facts["cut"],
            "pivots": pivots, "bounds": result}


def verify(data, proof):
    require(type(proof) is dict and
            set(proof) == {"version", "input", "bits", "rows", "bounds", "aligned", "cut", "pivots"} and
            proof["version"] in ("ends-4", "ends-5") and proof["input"] == digest(data),
            "wrong case or certificate format")
    require(type(proof["cut"]) is int, "missing allocation cutoff")
    facts = audit(data, proof["rows"], proof["aligned"], proof["cut"], proof["pivots"])
    result = proof["bounds"]
    require(type(result) is dict and type(result.get("witnesses")) is list,
            "missing interval witnesses")
    points = result["witnesses"]
    if proof["version"] == "ends-5":
        require(all(type(x) is str for x in points), "expected hexadecimal grid indices")
        points = [int(x, 16) for x in points]
    checked, cells = assess(data, proof["rows"], proof["bits"], points)
    require(witness_encoding(checked) == proof["version"], "noncanonical witness format")
    require(encode(checked) == encode(result), "bounds do not reproduce")
    return facts, checked, cells


def classification(data, proof):
    """Give a provable sufficient loss parameter H and its finite exponent."""
    k, n, sites = problem(data)
    p = n.bit_length()+32
    one = 1 << p
    lower = upper = 0
    for a, h, c in sites:
        radius = a*a+h
        root = isqrt((radius.numerator << (2*p))//radius.denominator)
        lower += c*one**3//(one+root+1)**2
        upper += -((-c*one**3)//(one+root)**2)
    l, _ = log_ratio(2+Q(lower, k*one), p)
    require(l > 0, "invalid denominator bound")
    loss = Q(proof["bounds"]["log_loss"][1], 1 << (proof["bits"]+6))
    h = loss*one/(k*l)
    exponent = max(min(j, k*h)*Q(k-j, k) for j in range(k//2+1))
    return Q(lower, one), Q(upper, one), h, exponent


def wins(base, challenger):
    """Use a challenger only after separating the two certified log costs."""
    lower = base["bounds"]["log_cost"][0]
    upper = challenger["bounds"]["log_cost"][1]
    return (upper << base["bits"]) < (lower << challenger["bits"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("proof")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--assignment-only", action="store_true")
    mode.add_argument("--challenger", help="also verify an alternative certificate")
    args = parser.parse_args()
    data, proof = read(args.input), read(args.proof)
    if args.assignment_only:
        require(set(proof) == {"input", "rows", "aligned", "cut", "pivots"} and digest(data) == proof["input"],
                "bad assignment")
        require(type(proof["cut"]) is int, "missing allocation cutoff")
        print(encode(audit(data, proof["rows"], proof["aligned"], proof["cut"], proof["pivots"])))
        return
    facts, result, cells = verify(data, proof)
    if args.challenger:
        other = read(args.challenger)
        alt = verify(data, other)
        require(proof["aligned"] and proof["cut"] != -1, "expected adaptive aligned record first")
        if wins(proof, other):
            proof = other
            facts, result, cells = alt
            print("selected", args.challenger)
        else:
            print("selected", args.proof)
    print(encode(facts))
    for key in ("log_cost", "log_loss"):
        display = [fraction_string(Q(x, 1 << (proof["bits"]+6))) for x in result[key]]
        print(key, *display)
    print("amplitude_millionths", result["amplitude_millionths"])
    print("visited_cells", cells)
    print("Z_lower Z_upper H_sufficient E_k", *map(fraction_string, classification(data, proof)))


if __name__ == "__main__":
    main()
