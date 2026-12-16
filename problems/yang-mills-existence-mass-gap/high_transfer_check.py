"""Rational controls on the two telescopes and the positive transfer use."""
from fractions import Fraction as F
from itertools import product

states = tuple(product((-1, 1), repeat=2))


def run(a, b, mask, depth=3):
    def kernel(s, t):
        return (1 + a*(s[0]*t[0]+s[1]*t[1]) + b*t[0]*t[1])/4
    assert min(kernel(s, t) for s, t in product(states, repeat=2)) > 0
    assert all(sum(kernel(s,t) for t in states)==1 for s in states)
    # W_{i,j} = a^(depth-j) s_i. The terminal labels are s_0 and s_1.
    def W(path, i, j):
        return a**(depth-j)*path[j][i]
    paths = tuple(product(states,repeat=depth+1))
    def measure(path):
        return prod(kernel(s,t) for s,t in zip(path,path[1:]))/4
    un = [F(0) for _ in range(depth+1)]
    st = un[:]
    err = un[:]
    live = un[:]
    for path in paths:
        mu = measure(path)
        y = F(1,2) + F(1,4)*path[0][0] + F(1,8)*path[0][1]
        stop = [next((j for j in range(1,depth) if path[j][i] == mask[i]), depth)
                for i in range(2)]
        for j in range(depth+1):
            raw = prod(W(path,i,j) for i in range(2))
            stopped = prod(W(path,i,min(j,stop[i])) for i in range(2))
            un[j] += mu*y*raw
            st[j] += mu*y*stopped
            if j:
                s = path[j-1]
                # Only the both-active conditional difference is nonzero.
                bias = a**(2*(depth-j))*(b-a*a*s[0]*s[1])
                err[j] += mu*y*bias
                if j <= min(stop):
                    live[j] += mu*y*bias
    assert st[0]==un[0]
    for j in range(1,depth+1):
        assert st[j]-st[j-1]==live[j]
        assert un[j]-un[j-1]==err[j]
    assert un[-1]-st[-1]==sum(err)-sum(live)
    return un[-1]!=st[-1]


if __name__ == "__main__":
    from math import prod
    raw_failures = 0
    cases = 0
    for a,b in product((F(1,5),F(1,4),F(1,3)),(F(-1,8),F(1,8))):
        for mask in states:
            raw_failures += run(a,b,mask)
            cases += 1
    print("two-telescope cases, naive stopping failures:",cases,raw_failures)
    # B off-diagonal in a two-level energy basis, with nonnegative entries.
    # The operator norm squared is m=max(x²,y²). The cyclic unreflected
    # power has trace 2(xy)^Q, and the reflected one has x^(2Q)+y^(2Q).
    good = bad = 0
    for x,y,Q in product(range(6),range(6),(1,3,5,9,15)):
        m=max(x*x,y*y)
        assert m**Q <= x**(2*Q)+y**(2*Q)
        good+=1
        bad+=m**Q > 2*(x*y)**Q
    print("reflected powers, unreflected failures:",good,bad)
