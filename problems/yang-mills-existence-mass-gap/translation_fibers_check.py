"""Exact label averaging with mixed stabilizers and a complex character."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def squared_mean(nums, mass):
    return Q(sum(n*int(w.real) for n,w in nums)**2
             +sum(n*int(w.imag) for n,w in nums)**2, mass)


def check():
    H = 4
    labels = list(product(range(H), repeat=3))
    values = [tuple((k,a) for k in kinds for a in range(k))
              for kinds in [(4,), (2,4), (4,)]]
    states = list(product(*values))

    def shifted(x,s):
        return tuple((k,(a+b)%k) for (k,a),b in zip(x,s))

    def f(x):
        return (1j**x[0][1])*(1+x[1][0]+(x[2][1]-x[0][1])%H) + (
                3*1j**x[2][1])*(1+(x[1][1]-x[2][1])%x[1][0])

    def edge(a,b):
        k,r = a
        j,t = b
        return (k+j)*(10000+(t-r)%min(k,j))

    prob = {x:edge(x[0],x[1])*edge(x[1],x[2])*edge(x[2],x[0])
            for x in states}
    out = Counter()
    wrong = Counter()
    fibers = 0
    for x in states:
        rows = {s:shifted(x,s) for s in labels}
        weights = {s:prob[y] for s,y in rows.items()}
        mass = sum(weights.values())
        assert squared_mean([(weights[s],f(y)) for s,y in rows.items()],mass)==0
        for s,y in rows.items():
            out[y] += Q(prob[x]*weights[s],mass)
            wrong[y] += Q(prob[x],len(labels))
        norm = sum(w*int(f(rows[s]).real**2+f(rows[s]).imag**2)
                   for s,w in weights.items())
        residual = Q()
        for j in range(3):
            grouped = {}
            for s,y in rows.items():
                grouped.setdefault(s[:j]+s[j+1:],[]).append((weights[s],f(y)))
            residual += norm-sum(squared_mean(z,sum(w for w,v in z))
                                 for z in grouped.values())
        assert norm <= 2*residual
        fibers += 1
    assert out==prob
    wrong_rows = sum(wrong[y]!=prob[y] for y in states)
    assert wrong_rows > 0
    return fibers, len(labels), wrong_rows


if __name__ == "__main__":
    print("base points, labels, wrong-uniform failures:",*check())
