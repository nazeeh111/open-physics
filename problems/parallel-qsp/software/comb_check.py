#!/usr/bin/env python3
"""Replay the Gaussian comb proof and optionally check fully expanded schedules."""

import itertools
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import isqrt

from comb_bound import Y, prove_suprema
from comb_dual import certify
from verify import integer, read, require


def parameters(m, p):
    require(
        integer(m, 4) % 4 == 0 and integer(p, 32) % 2 == 0 and 4 * m <= p,
        "family parameters",
    )
    return p + m // 2


def digest(terms):
    h = sha256()
    for w, v in sorted(terms.items()):
        h.update((",".join(map(str, w)) + "=" + hex(v) + "\n").encode("ascii"))
    return h.hexdigest()


@lru_cache(maxsize=2)
def walk(p):
    """Symmetric Laurent coefficients after 2p multiplications by 6 - z - z^-1."""
    a = [1]
    for _ in range(2 * p):
        b = a + [0, 0]
        a = [6 * b[0] - 2 * b[1]] + [
            6 * b[j] - b[j - 1] - b[j + 1] for j in range(1, len(b) - 1)
        ]
    require(a[0] + 2 * sum(a[1:]) == 4 ** (2 * p), "walk normalization")
    return a


def target(m, p):
    a = walk(p)

    def v(j):
        return a[abs(j)] if abs(j) < len(a) else 0

    return [3 * v(j) + v(j + m) + v(j - m) for j in range(2 * p + m + 1)]


def column(word):
    # W_j has coefficients (1,2,1)/4 at frequencies -j,0,j.
    c = {0: 1}
    for j in word:
        nxt = defaultdict(int)
        for i, w in c.items():
            nxt[i - j] += w
            nxt[i] += 2 * w
            nxt[i + j] += w
        c = nxt
    return {i: w for i, w in c.items() if i >= 0}


def eliminate(d, b):
    """Determine the coefficients by removing the unique highest frequency."""
    r = d.copy()
    out = {}
    for j in range(len(d) - 1, -1, -1):
        if r[j]:
            word = (j - b, b) if j > b else ((j,) if j else ())
            c = column(word)
            require(c[j] == 1, "triangular coefficient")
            v = r[j]
            out[word] = v * 4 ** len(word)
            for i, h in c.items():
                r[i] -= v * h
    require(not any(r), "triangular residual")
    return out


def appendix_words(d, b):
    """Collect equal even refractions and telescope the odd-frequency recurrence."""
    out = defaultdict(int)
    v = 0
    for j in range(b, 0, -1):
        y = 2 * d[2 * j]
        for w, h in (((), 1), ((j,), -8), ((j, j), 8)):
            out[w] += h * (y - 2 * v)
            out[(1,) + w] += 4 * h * v
        v = 2 * d[2 * j - 1] - v
    out[(1,)] += 2 * v
    out[()] += d[0] - v
    return {k: t for k, t in out.items() if t}


def price(word):
    if len(word) <= 2:
        return max(word, default=0)
    a, b, c = word
    return max(a + b, c)


def verify_words(words, b, d):
    v = [0] * (2 * b + 1)
    for w, u in words.items():
        require(
            len(w) <= 3 and tuple(sorted(w)) == w and all(integer(x, 1) for x in w),
            "word",
        )
        require(price(w) <= b and integer(u), "empty coefficient or depth")
        for i, h in column(w).items():
            v[i] += u * h * 4 ** (3 - len(w))
    require(v == [64 * x for x in d], "word identity")


def odd_series(d, b):
    # q=x R_{<s}.  At degree b-1 take d_{s-1}, not d_{s-1}+d_s.
    low = [*d[: b // 2], 0]
    return {
        (2 * j + 1,): v + w for j, (v, w) in enumerate(itertools.pairwise(low)) if v + w
    }


def check_mixed(odd, parallel, d, b):
    s = b // 2
    truncated = [0] * s + d[s:]
    verify_words(parallel, b, truncated)
    for j in range(2 * b + 1):
        due = d[j] - truncated[j]
        if j < 2 * b:
            due += d[j + 1] - truncated[j + 1]
        require(odd.get((2 * j + 1,), 0) == due, "overlap or missing odd coefficient")
    require(
        all(
            len(w) == 1 and 0 < integer(w[0]) < b and w[0] % 2 and integer(v)
            for w, v in odd.items()
        ),
        "serial degree",
    )


def mass(u):
    return sum(map(abs, u.values()))


def trials(a):
    x = 73780 * a * a
    return -(-x.numerator // x.denominator)


def weight(groups, Z):
    """Interval for the squared sum of weighted masses of a particular schedule."""
    M = 1 << 44
    a = b = 0
    for words in groups:
        for w, v in words.items():
            n = (price(w) + 1) * M**2
            j = isqrt(n)
            a += j * abs(v)
            b += (j + (j * j < n)) * abs(v)
    return Q(a, Z * M) ** 2, Q(b, Z * M) ** 2


def check_terms(terms, m, p, Z, qnorm, sched):
    require(
        terms["format"] == "pqsp-comb-terms-1"
        and (integer(terms["m"]), integer(terms["p"])) == (m, p),
        "schedule parameters",
    )
    require(integer(terms["denominator"]) == Z, "word denominator")
    bound = terms["serial_bound"]
    require(
        type(bound) is list
        and len(bound) == 2
        and Q(integer(bound[0], 1), integer(bound[1], 1)) == qnorm,
        "serial bound",
    )
    supplied = terms["terms"]
    require(
        type(supplied) is dict and supplied.keys() == sched.keys(), "expected schedules"
    )
    for name, words in sched.items():
        entries = supplied[name]
        require(type(entries) is list and len(entries) == len(words), "list size")
        for entry, (word, value) in zip(entries, sorted(words.items()), strict=True):
            require(
                type(entry) is list
                and len(entry) == 2
                and type(entry[0]) is list
                and tuple(map(integer, entry[0])) == word
                and integer(entry[1]) == value,
                "term mismatch",
            )


def check(doc, expected=None, terms=None):
    require(doc["format"] == "pqsp-comb-1", "certificate format")
    m, p = doc["m"], doc["p"]
    b = parameters(m, p)
    if expected is not None:
        require((m, p) == tuple(expected), "input mismatch")
    # The m-degree block is (2T_m+i)/sqrt(5). The second factor is V^v.
    require(type(doc["direct"]) is list, "direct record")
    u, v = [integer(x, 0) for x in doc["direct"]]
    require(u + v == p and 2 * u + m == 2 * v == b, "direct exponents")
    lo, hi, count = prove_suprema(m, p, doc["norms"])
    d = target(m, p)
    Z = 5 * 8 ** (2 * p)
    s = b // 2
    signed = eliminate(d, b)
    app = appendix_words(d, b)
    remainder = eliminate([0] * s + d[s:], b)
    serial = odd_series(d, b)
    check_mixed(serial, remainder, d, b)
    tail = Q(2 * sum(abs(v) for v in d[s:]), Z)
    qnorm = Q(hi[0], Y) + tail
    lower = Q(lo[0], Y)
    if "tight" in doc:
        serial, remainder, qnorm, dual, extra = certify(doc["tight"], signed, b, d, Z)
        count += extra
        lower = max(lower, dual)
    sched = {"signed": signed, "appendix": app, "serial": serial, "parallel": remainder}
    require(
        doc["schedules"] == {k: digest(v) for k, v in sched.items()}, "schedule digests"
    )
    verify_words(signed, b, d)
    verify_words(app, b, d)
    # A matching dual test applies even if the set of words is enlarged.
    require(
        all((a > 0) == all(j % 2 == 0 for j in w) for w, a in signed.items()),
        "dual sign",
    )
    require(Q(mass(signed), Z) == 2 - Q(1, 4**p), "dual amplitude")
    A = qnorm + Q(mass(remainder), Z)
    require(lower <= A <= Q(hi[0], Y) + 22 * tail, "mixed overhead")
    if terms is not None:
        check_terms(terms, m, p, Z, qnorm, sched)
    return {
        "m": m,
        "p": p,
        "cap": b,
        "intervals": count,
        "S": (Q(lo[0], Y), Q(hi[0], Y)),
        "split": (max(1, Q(lo[1], Y)), Q(hi[1], Y)),
        "tail": tail,
        "qscale": qnorm,
        "mix": A,
        "mix_lower": lower,
        "signed": Q(mass(signed), Z),
        "appendix": Q(mass(app), Z),
        "mean_copies_mix": 2 - qnorm / A,
        "serial_only_amplitude": Q(mass(serial), Z),
        "mean_queries_mix": (
            qnorm * (b - 1) + Q(sum(abs(v) * sum(w) for w, v in remainder.items()), Z)
        )
        / A,
        "mean_queries_signed": Q(
            sum(abs(v) * sum(w) for w, v in signed.items()), mass(signed)
        ),
        "mean_queries_appendix": Q(
            sum(abs(v) * sum(w) for w, v in app.items()), mass(app)
        ),
        "W_signed": weight([signed], Z),
        "W_mix": weight([serial, remainder], Z),
        "W_appendix": weight([app], Z),
    }


def main():
    a = ArgumentParser(description=__doc__)
    a.add_argument("proof")
    a.add_argument("m", type=int)
    a.add_argument("p", type=int)
    a.add_argument("--terms", help="optional full integer schedules to check")
    args = a.parse_args()
    entries = None
    if args.terms is not None:
        entries = read(args.terms)
        require(type(entries) is dict, "full schedule object required")
    result = check(read(args.proof), (args.m, args.p), entries)
    print("Number of intervals tested", result["intervals"])
    for name in ("signed", "appendix", "mix"):
        print(name, "sufficient trials", trials(result[name]))
    print("mixed lower bound on the rule", trials(result["mix_lower"]))


if __name__ == "__main__":
    main()
