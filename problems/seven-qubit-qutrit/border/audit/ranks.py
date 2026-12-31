"""Independent proof table using local matrix units and rational row spaces.

The state of each qubit is a character in a string, in site order.
Deletion of the test coordinates on the OUTPUT side replaces adjoining
new columns. No source or stored report from the first calculation is used.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, combinations
import json
import sys


def verify(ok, evidence):
    if not ok:
        raise ArithmeticError(evidence)


def dimension(rows):
    lead = {}
    for r in sorted(rows, key=len):
        a = {k: Q(x) for k, x in r.items() if x}
        while a:
            k = max(a)
            factor = a.pop(k)
            if k not in lead:
                lead[k] = {j: x/factor for j, x in a.items()}
                break
            for j, x in lead[k].items():
                y = a.get(j, 0)-factor*x
                if y:
                    a[j] = y
                elif j in a:
                    del a[j]
    return len(lead)


# On a single occupied letter, each operator gives at most one letter.
ACTIONS = {
    "d": {"0": ("0", 1), "1": ("1", -1)},
    "u": {"0": ("1", 1)},
    "l": {"1": ("0", 1)},
}


def operators(n, full):
    yield ()
    if full:
        for a, i in product(ACTIONS, range(n)):
            yield ((i, a),)
    for a, b in product(ACTIONS, repeat=2):
        for i, j in combinations(range(n), 2):
            yield ((i, a), (j, b))


def rows(h, full=False):
    n = len(next(iter(h)))
    out = {}
    for k, op in enumerate(operators(n, full)):
        for source, coef in h.items():
            target = list(source)
            for i, a in op:
                if target[i] not in ACTIONS[a]:
                    break
                target[i], sign = ACTIONS[a][target[i]]
                coef *= sign
            else:
                key = "".join(target)
                out.setdefault(key, {})[k] = coef
    verify(k+1 == (154 if full else 190), (n, full, k))
    return out


def separated():
    patterns = set()
    # The three marked coordinates count mutual agreements, including
    # the sites at which all three agree.
    for e in (0, 1):
        for same in product(range(8), repeat=3):
            if min(same) < e or max(same) > 2:
                continue
            d = 7-sum(same)+2*e
            if d >= 0:
                patterns.add((*sorted(x-e for x in same), d, e))
    for label in sorted(patterns, key=lambda x: (x[4], x)):
        a, b, c, d, e = label
        words = ["0"*e+"1"*a+"0"*(b+c+d),
                 "0"*(e+a)+"1"*b+"0"*c+"1"*d,
                 "0"*(e+a+b)+"1"*c+"-"*d]
        states = []
        for w in words:
            states.append({"".join(z): (-1)**sum(x == "-" and y == "1"
                           for x, y in zip(w, z)) for z in product(
                               *(("0", "1") if x == "-" else (x,) for x in w))})
        blocks = list(map(rows, states))
        verify([dimension(b.values()) for b in blocks] == [29]*3, label)
        r = dimension([x for b in blocks for x in b.values()])
        vectors = []
        for j, k in combinations(range(3), 2):
            v = {}
            for string, z in states[k].items():
                comp = "".join("01"[int(b) == 0] for b in string)
                for m, value in blocks[j].get(comp, {}).items():
                    v[m] = v.get(m, 0)+(-1)**string.count("1")*z*value
            vectors.append(v)
        t = dimension(vectors)
        verify((r, t) == (84, 3), (label, r, t))
        yield ["far", *label, r, t]


def missing(M, predicate, size, r):
    reduced = [v for k, v in M.items() if not predicate(k)]
    return size+dimension(reduced)-r


def rays(d):
    return {"0"*i+"1"+"0"*(6-i): 1 for i in d}


def tangent_states(e):
    live = 7-e
    M = rows(rays(range(live)))
    r = dimension(M.values())
    z = missing(M, lambda k: k.count("1") <= 2, 29, r)
    verify(z == 0, "W")
    yield ["W", e, r, z]
    choices = {(i+j, i) for i, j in product(range(live+1), repeat=2)
               if 2 <= i+j <= 5 and live-j >= 2}
    for d, b in sorted(choices):
        center = "1"*d+"0"*(7-d)
        state = {**rays(range(b)), **rays(range(d, live)), center: -1}
        M = rows(state)
        r = dimension(M.values())
        a = missing(M, lambda k: k.count("1") <= 2, 29, r)
        z = missing(M, lambda k: sum(c != h for c, h in zip(k, center)) <= 2, 29, r)
        rec = ["II", e, d, b, r, a, z]
        if min(a, z) > 1:
            verify(e == 1 and all(k[-1] == "0" for k in state), rec)
            L = rows({k[:6]: v for k, v in state.items()}, full=True)
            m = dimension(L.values())
            i, j, word = ((d, d+1, "00") if d < 5 else (0, d, "10"))
            defect = missing(L, lambda k: k[i]+k[j] == word, 16, m)
            verify(defect == 0, (rec, defect))
            rec += [i, j, int(word[0])*(2**i), m, m+defect]
        yield rec
    for m in range(2, live+1):
        for ground in range(1+(m == live)):
            state = {"".join(s)+"0"*(7-m): 1 for s in product("01", repeat=m)
                     if s.count("1") == 2}
            state.update(rays(range(m, live)))
            if ground:
                state["0"*7] = 1
            M = rows(state)
            r = dimension(M.values())
            z = missing(M, lambda k: k.count("1") <= 2, 29, r)
            verify(z < 2, (e, m, ground))
            yield ["III", e, m, ground, r, z]


def main():
    data = [*separated(), *tangent_states(0), *tangent_states(1)]
    verify(len(data) == 64 and len(set(map(tuple, data))) == 64, len(data))
    if "--rows" in sys.argv:
        for row in data:
            print(*row)
    print("64 distinct cases recomputed by row deletion over the rationals.")
    print("SHA256", sha256(json.dumps(data, separators=(",", ":")).encode()).hexdigest())


if __name__ == "__main__":
    main()
