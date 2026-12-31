"""Exact small checks on the scalar bound, spin transfer and the product-slice equations."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def need(ok, name):
    if not ok:
        raise ArithmeticError(name)


def scalar():
    c = Q(413, 1000)
    a, b = Q(243, 100), Q(117, 1600)
    d = (1-c)*(5+7*c)
    value = a/d+b/c
    slope = a*(14*c-2)/(d*d)-b/(c*c)
    need(value > Q(70166, 100000) and Q(-38, 100000) < slope < 0, "tangent")
    line = value+slope*(Q(3, 5)-c)
    need(line > Q(701, 1000), "floor")
    need(Q(39, 40)**2/(1+Q(1, 84)) > Q(9, 10), "tie")
    need(7*Q(9, 10)**2/12+7*Q(3, 40)*Q(39, 40)/2 > Q(18, 25), "small z")
    r = Q(3, 5)
    need(Q(39, 40)**2*(7*r*r+10*r-5)/(12*r*r) > Q(77, 100), "large r")
    # Interpolate the cleared cost polynomial of degree three at four integers.
    for r in range(4):
        p = 8000*(a*r+(b-Q(701, 1000)*r)*(1-r)*(5+7*r))
        need(p == 39256*r**3-15311*r**2-7430*r+2925, "cleared curve")
        need(p == Q(319276351, 31250000)+Q(1335499, 125000)*(r-c)
             + (39256*r+Q(2139307, 125))*(r-c)**2, "positive expansion")
    print("Supporting line at the right endpoint", line)


def channel():
    values = []
    for j in range(8):
        k = sum((-1)**h*3**(2-h)*comb(j, h)*comb(7-j, 2-h) for h in range(3))
        values.append((1+(-1)**j)*(3+k))
    need(values == [384, 0, 128, 0, 0, 0, 0, 0], "seven-site spin multipliers")
    print("Spin multipliers", *values)


def mapped(label, word):
    # I or one letter. A phase is encoded by the exponent of i modulo four.
    a, b = label
    return word ^ a, (int(bool(a & b))+2*(word & b).bit_count()) % 4


def transfer():
    fields = [(0, 0)]
    for i in range(6):
        a = 1 << i
        fields.extend([(a, 0), (0, a), (a, a)])
    count = 0
    for first, second in product(fields, repeat=2):
        parity = ((first[0] ^ second[0]) | (first[1] ^ second[1])).bit_count() % 2
        for word in range(64):
            # The reversed state gives the transpose after conjugation by J.
            # On six sites J is real and signs at complements agree.
            j, e = mapped(second, word)
            out, h = mapped(first, j)
            p, r = mapped(second, 63-out)
            q, s = mapped(first, p)
            phase = (r+s+2*(out.bit_count()+word.bit_count())) % 4
            need(q == 63-word and phase == (e+h+2*parity) % 4, "reversed matrix unit")
            count += 1
    print("Checked all 361 ordered products on", count, "basis inputs.")


def slice_rows():
    # The three transitions after subtracting the vacuum projection on i.
    tests = 0
    for i, j in product(range(6), repeat=2):
        if i == j:
            continue
        a, b = 1 << i, 1 << j
        for m in range(7):
            rows = [set() for k in range(3)]
            lower = set()
            projected = set()
            for word in range(64):
                if word.bit_count() != m:
                    continue
                if not (word & (a | b)):
                    rows[0].add(word | a)
                if (word & b) and not (word & a):
                    rows[1].add((word ^ b) | a)
                if word & b:
                    lower.add(word ^ b)
                    if not (word & a):
                        projected.add(word ^ b)
            rows[2] = lower-projected
            for l, row in enumerate(rows):
                got = {t for t in row if t.bit_count() >= 2}
                expected = {t for t in range(64) if t & a and not t & b and
                            t.bit_count() >= 2 and t.bit_count()+l-1 == m}
                need(got == expected, "Hankel row")
                tests += 1
    need(tests == 630, "case count")
    print("Checked", tests, "Hankel row identities on weight sums.")


def rank(vs):
    pivots = {}
    for v in vs:
        v = dict(v)
        while v:
            i = min(v)
            if i not in pivots:
                pivots[i] = {k: Q(x, v[i]) for k, x in v.items()}
                break
            w = pivots[i]
            v = {k: y for k in v.keys() | w.keys() if (y := v.get(k, 0)-v[i]*w.get(k, 0))}
    return len(pivots)


def sample():
    # A concrete saturating rank-one restriction in the six-qubit calculation.
    letters = {0: ((0, 1), (1, 1)), 1: ((1, 1), (0, 0)),
               2: ((0, 0), (0, 1)), 3: ((0, 1), (1, -1))}

    def field(word, ops):
        val = 1
        for j, e in ops:
            bit, x = letters[e][(word >> j) & 1]
            val *= x
            word = (word & ~(1 << j)) | (bit << j)
        return word, val

    def images(n, vector, levels):
        for level in levels:
            for sites in combinations(range(n), level):
                for kind in product([1, 2, 3], repeat=level):
                    ops = list(zip(sites, kind))
                    out = {}
                    for t, z in vector.items():
                        j, e = field(t, ops)
                        out[j] = out.get(j, 0)+e*z
                    yield {k: v for k, v in out.items() if v}

    v = {k: 1 for k in range(64) if k.bit_count() == 3}
    test = list(images(6, v, [0, 1, 2]))
    span = []
    for t in range(64):
        span.append({t | (1 << j): 1 for j in range(6) if not t & (1 << j)})
    need((rank(test), rank(test+span)) == (57, 58), "collective field")
    ball = [{i: 1} for i in range(128) if i.bit_count() <= 2]
    for w, want in [(v | {64: 1}, 0), (v | {63: 1, 64: 1}, 1)]:
        got = list(images(7, w, [0, 2]))
        need(rank(got+ball)-rank(got) == want, "product slice")
    print("Six-site ranks 57 and 58. Seven-site neighborhood increments 0 and 1.")


if __name__ == "__main__":
    scalar()
    channel()
    transfer()
    slice_rows()
    sample()
