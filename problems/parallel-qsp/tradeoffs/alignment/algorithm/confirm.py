"""Check a balanced layout and its exact ratio or continuous comparison.

This reader does not import the selection or dynamic programming routines.
Its exact endpoint certificates carry lower bounds for residual multisets.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod

from certify import counts, log_ratio, verify, wins
from packet_io import problem, digest, encode, require

SCHEME = "balanced-1"
MAX_SMALL = 16
MAX_EXPAND = 4096


def fraction_text(x):
    return hex(x.numerator) + "/" + hex(x.denominator)


def fraction_value(s):
    require(type(s) is str and s.count("/") == 1, "bad rational record")
    a, b = map(lambda x: int(x, 16), s.split("/"))
    require(a > 0 and b > 0, "nonpositive numerator or denominator")
    x = Q(a, b)
    require(s == fraction_text(x), "noncanonical fraction")
    return x


def sizes(k, n):
    return [n//k + int(i < n % k) for i in range(k)]


def test_weights(sites):
    """Return the exact squared endpoint ratios for a common strip or common log chords."""
    # These two tests use different interpolations and must hold list-wide.
    strip = all(2*x*x <= 1 for x, _, _ in sites)
    ratios = []
    for x, h, _ in sites:
        a = abs(x)
        big, small = (1+a)**2+h, (1-a)**2+h
        if not small:
            return None
        # log(U/V) <= (U-V)/sqrt(UV) gives a rational sufficient condition.
        if not strip and (1+2*a)*h < (2*a-1)*(1+a)**2:
            upper = log_ratio(big/small, 128)[1]
            if upper*big > (4 << 128)*(1+a):
                return None
        ratios.append(((1-x)**2+h)/((1+x)**2+h))
    return ratios


def endpoint_value(rows, ratios):
    values = [prod((z**c for z, c in zip(ratios, row, strict=True)), start=Q(1))
              for row in rows]
    return prod(max(1, v) for v in values), max(1, prod(values))


def expand(sites, ratios):
    return [r for (_, _, count), r in zip(sites, ratios, strict=True) for _ in range(count)]


def dual_check(items, loads, lines, expected):
    """Induction over decreasing remaining size. Unlisted sets use the common lower bound."""
    n = len(items)
    require(n <= MAX_SMALL and type(lines) is list, "invalid residual size")
    times = {sum(loads[i:]): i for i in range(len(loads))}
    given, previous = {}, -1
    for line in lines:
        require(type(line) is list and len(line) == 2, "invalid lower record")
        mask, value = line
        require(type(mask) is int and previous < mask < (1 << n)
                and mask.bit_count() in times, "duplicate, unordered or impossible subset")
        previous = mask
        given[mask] = fraction_value(value)

    @lru_cache(None)
    def base(mask):
        return max(1, prod((x for i, x in enumerate(items) if mask & (1 << i)), start=Q(1)))

    for mask, lower in given.items():
        t = times[mask.bit_count()]
        require(lower > base(mask), "redundant or invalid bound")
        live = [i for i in range(n) if (mask >> i) & 1]
        # If all capacities agree, some packet contains the first live item.
        anchor = int(loads[t] == loads[-1])
        start = (1 << live[0]) if anchor else 0
        for choice in combinations(live[anchor:], loads[t]-anchor):
            part = start + sum(1 << i for i in choice)
            rest = mask ^ part
            bound = given[rest] if rest in given else base(rest)
            require(lower <= base(part)*bound, "residual bound exceeds a split")
    whole = (1 << n)-1
    require(given.get(whole, base(whole)) == expected, "lower bound misses claimed price")


def validate_pairs(sites, rows):
    """Check a common interior maximum for every reflected quadratic pair."""
    c = (min(a for a, _, _ in sites)+max(a for a, _, _ in sites))/2
    require(-1 < c < 1, "center outside interval")
    for row in rows:
        balance = {}
        for count, (a, h, _) in zip(row, sites, strict=True):
            if count:
                require(2*((a-c)**2-h) >= (1+abs(c))**2, "no common central maximum")
                balance[a, h] = balance.get((a, h), 0)+count
        for (a, h), count in balance.items():
            require(count == balance.get((2*c-a, h), 0), "unmatched reflection")
    return c


def check(data, plan):
    k, n, sites = problem(data)
    fields = {"version", "input", "method", "rows", "certificate"}
    require(type(plan) is dict and set(plan) == fields
            and plan["version"] == SCHEME and plan["input"] == digest(data),
            "wrong input or record")
    rows, method, cert = plan["rows"], plan["method"], plan["certificate"]
    counts(k, n, sites, rows)
    out = {"method": method, "optimal": False}
    if method == "common":
        require(cert == {} and (all(a >= 0 for a, _, _ in sites)
                                or all(a <= 0 for a, _, _ in sites)), "different ends")
        out.update(optimal=True, squared="1")
    elif method == "center":
        require(cert == {}, "unexpected central evidence")
        c = validate_pairs(sites, rows)
        try:
            center = str(c)
        except ValueError:
            # The midpoint can have a longer denominator than either input.
            center = fraction_text(c)
        out.update(optimal=True, squared="1", center=center)
    elif method in ("opposites", "unit", "residual", "endpoint"):
        require(n <= MAX_EXPAND, "exact product limit")
        ratios = test_weights(sites)
        require(ratios is not None, "no endpoint dominance")
        numerator, denominator = endpoint_value(rows, ratios)
        require(type(cert) is dict and set(cert) == {"lower", "squared"}
                and fraction_value(cert["squared"]) == Q(numerator, denominator),
                "wrong squared cost")
        if method != "residual":
            require(cert["lower"] == [], "extraneous lower evidence")
        if method == "unit":
            require(numerator == denominator, "not a unit allocation")
        elif method == "opposites":
            require(n == 2*k, "expected quadratic packets")
            seq = sorted(expand(sites, ratios))
            price = prod(max(1, seq[i]*seq[-1-i]) for i in range(k))
            require(numerator == price, "does not attain opposite pairing")
        elif method == "residual":
            require(n <= MAX_SMALL, "too many entries for this reader")
            dual_check(expand(sites, ratios), sizes(k, n), cert["lower"], numerator)
        out.update(optimal=(method != "endpoint" or n == k), squared=cert["squared"])
    elif method == "interval":
        require(type(cert) is dict and set(cert) == {"options", "selected"}
                and type(cert["options"]) is list and 1 <= len(cert["options"]) <= 4
                and type(cert["selected"]) is int, "bad comparison")
        options = cert["options"]
        best = 0
        for j, candidate in enumerate(options):
            verify(data, candidate)
            if j and wins(options[best], candidate):
                best = j
        require(cert["selected"] == best and rows == options[best]["rows"],
                "wrong comparison winner")
        entry = options[best]
        out.update(bits=entry["bits"]+6, log_cost=entry["bounds"]["log_cost"],
                   amplitude_millionths=entry["bounds"]["amplitude_millionths"],
                   compared=len(options), selected=best)
    else:
        raise ValueError("unknown plan method")
    return out


if __name__ == "__main__":
    import argparse
    from packet_io import read
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case")
    parser.add_argument("plan")
    args = parser.parse_args()
    print(encode(check(read(args.case), read(args.plan))))
