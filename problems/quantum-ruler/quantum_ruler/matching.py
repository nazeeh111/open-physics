"""Conservative entanglement yield for a measured matching of spin pairs.

The search is illustrative. The proof only needs the chosen short schedule.
Its rational replay uses integer Bell populations and certified entropy bounds.
"""
from fractions import Fraction as Q
from math import log2, gcd
from functools import reduce


def step(p, partner, size):
    """One recurrence on Bell weights. The output need not be normalized."""
    if len(p) != 4 or not 1 <= partner <= 3 or not 2 <= size <= 5:
        raise ValueError("invalid recurrence")
    a, b = p[0], p[partner]
    c, d = [p[i] for i in range(1, 4) if i != partner]
    def split(u, v):
        return [(u+v)**size + (u-v)**size, (u+v)**size - (u-v)**size]
    # A common factor of two is kept until the success probability is computed.
    return sorted(split(a, b)+split(c, d), reverse=True)


def search(fidelity, depth=10, breadth=96):
    """Beam search over Bell relabelings and recurrence lengths, no optimality claim."""
    f = float(fidelity)
    if not .5 < f <= 1:
        raise ValueError("requires a singlet fraction above one half")
    work = [(1., [f]+[(1-f)/3]*3, ())]
    best = (0., ())
    for k in range(depth+1):
        next_states = {}
        for rate, p, ops in work:
            value = rate*(1+sum(x*log2(x) for x in p if x > 0))
            if value > best[0]:
                best = value, ops
            if k == depth or rate/2 <= best[0] or p[0] <= .5:
                continue
            for size in (2,3,4,5):
                if rate/size <= best[0]:
                    continue
                for partner in (1,2,3):
                    w = step(p, partner, size)
                    total = sum(w)
                    u = tuple(x/total for x in w)
                    r = rate*total/(2*size)
                    if u[0] <= .5 or r <= best[0]:
                        continue
                    key = tuple(round(x, 11) for x in u)
                    if key not in next_states or next_states[key][0] < r:
                        next_states[key] = (r, u, ops+((partner, size),))
        if not next_states:
            break
        work = sorted(next_states.values(),
                      key=lambda v:v[0]*(2*v[1][0]-1)**3, reverse=True)[:breadth]
    return best[1]


def _ln_interval(x):
    """Bounds for ln x on [1,2] from 2 atanh((x-1)/(x+1))."""
    if not Q(1) <= x <= 2:
        raise ValueError("needs a reduced argument")
    z = (x-1)/(x+1)
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(15))
    return lo, lo+2*z**31/(31*(1-z*z))


def entropy_upper(weights):
    """Return a dyadic upper bound on the Shannon entropy, in bits."""
    total = sum(weights)
    ln2lo, _ = _ln_interval(Q(2))
    scale = 1<<44
    h = Q(0)
    for a in weights:
        if a == 0:
            continue
        # Compute log2(total/a). Round reduced argument up to keep the
        # logarithm check small even when the exact protocol weights are huge.
        b = (total//a).bit_length()-1
        m = a<<b
        x = Q((total*scale+m-1)//m, scale)
        lg = b+_ln_interval(x)[1]/ln2lo
        up = -((-lg.numerator*scale)//lg.denominator)
        h += Q(a*up,total*scale)
    return h


def replay(fidelity, schedule):
    if not isinstance(fidelity, Q) or not Q(1, 2) < fidelity <= 1:
        raise ValueError("need an exact useful fidelity")
    a, b = fidelity.numerator, fidelity.denominator
    w = [3*a]+[b-a]*3
    rate = Q(1)
    for partner, size in schedule:
        if max(w).bit_length()*size > 200000:
            raise ValueError("schedule too large for this checker")
        y = step(w, partner, size)
        p = Q(sum(y), 2*sum(w)**size)
        if not 0 < p <= 1:
            raise ArithmeticError("invalid success probability")
        rate *= p/size
        factor = reduce(gcd, y)
        w = [x//factor for x in y]
    return rate*max(Q(0), 1-entropy_upper(w))


def matching(dot_magnitude, cut=Q(1)):
    """Bounds per original dimer, not just per dimer crossing the cut."""
    if not 0 < cut <= 1 or dot_magnitude > Q(3,4):
        raise ValueError("inconsistent matching")
    f = max(Q(0), 1-(Q(3,4)-dot_magnitude)/cut)
    fraction = cut*max(Q(0),2*f-1)
    ops = search(f) if f > Q(1,2) else ()
    rate = cut*replay(f, ops) if f > Q(1,2) else Q(0)
    return dict(cut_fraction=str(cut), singlet_on_cut_lower=str(f),
                entangled_fraction_lower=str(fraction), schedule=ops,
                ebits_per_dimer_lower=str(Q((rate*10**10).__floor__(), 10**10)))
