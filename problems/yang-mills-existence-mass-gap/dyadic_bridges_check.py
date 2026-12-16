"""Finite exact tests for transported interpolation and scale allocations."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod

# Quaternion units are encoded by signed absolute values 1, 2, 3, 4.
MUL = ((1,2,3,4), (2,-1,4,-3), (3,-4,-1,2), (4,3,-2,-1))


def mul(x,y):
    return MUL[abs(x)-1][abs(y)-1] * (1 if x*y > 0 else -1)


def inv(x):
    return x if abs(x) == 1 else -x


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def at(v,i,m=1):
    return tuple(x+(i == j)*m for j,x in enumerate(v))


def gauge(v,H):
    a,b,c = (x % H for x in v)
    n = (a*b + 3*b*c + 5*c + 7*a + 4) % 8
    return (n % 4 + 1)*(1 if n<4 else -1)


def transport(x,y,H):
    u = 1
    v = x
    for i in range(3):
        while v[i] != y[i]:
            z = at(v,i,1 if v[i] < y[i] else -1)
            u = mul(u,mul(inv(gauge(v,H)),gauge(z,H)))
            v = z
    assert u == mul(inv(gauge(x,H)),gauge(y,H))
    return u


def parent_choices(x,alpha,s):
    options = [(v,) if (v-a)%(2*s) == 0 else (v-s,v+s) for v,a in zip(x,alpha)]
    w = Q(1,prod(map(len,options)))
    return [(y,w) for y in product(*options)]


def refinement(H,t):
    @lru_cache(None)
    def coeff(x,alpha,s):
        assert all((u-v)%s == 0 for u,v in zip(x,alpha))
        if s == t:
            return {(x,1):Q(1)}
        ans = {}
        for y,w in parent_choices(x,alpha,s):
            g = transport(x,y,H)
            for (z,h),r in coeff(y,alpha,2*s).items():
                entry = (z,mul(g,h))
                ans[entry] = ans.get(entry,0)+w*r
        return ans

    checks = count = wrong = 0
    for x in ((0,1,2),(H-1,H-2,3),(-2,5,H+1)):
        for alpha in product(range(t),repeat=3):
            row = coeff(x,alpha,1)
            assert len(row) <= 8 and sum(row.values()) == 1
            assert sum(v*v for v in row.values()) >= Q(1,8)
            for z,h in row:
                assert h == mul(inv(gauge(x,H)),gauge(z,H))
            shift = (H,0,-H)
            other = tuple((a+b)%t for a,b in zip(alpha,shift))
            translated = {(add(z,shift),h):w for (z,h),w in row.items()}
            assert coeff(add(x,shift),other,1) == translated
            wrong += coeff(add(x,shift),alpha,1) != translated
            for i in range(3):
                y = at(x,i)
                child = coeff(y,alpha,1)
                def paths(r):
                    return {z:p for (z,h),p in r.items()}
                def diff(C,D):
                    return sum((C.get(k,0)-D.get(k,0))**2 for k in C.keys()|D.keys())
                left = diff(paths(row),paths(child))
                # A flat field recovers linear interpolation of the same
                # terminal seed coefficients after transport.
                direct = Q(0)
                for z in paths(row).keys()|paths(child).keys():
                    def weight(v):
                        return prod(max(0,1-Q(abs(a-b),t)) for a,b in zip(v,z))
                    direct += (weight(x)-weight(y))**2
                assert left == direct
                assert left <= Q(2,t*t)
                checks += 1
            count += 1
    coeff.cache_clear()
    return checks,count,wrong


def weight_tests():
    count = 0
    for p in (2,3,4,6,8,12):
        for flags in product((0,1),repeat=8):
            terms = [Q(1,2**i) for i,a in enumerate(flags) if a]
            assert sum(terms)**p <= 2**p * sum(t**p for t in terms)
            count += 1
        for r in range(1,11):
            x = [Q(1+i,3+r) for i in range(r)]
            A = sum(v**p for v in x)
            b = [v**(p+1) for v in x]
            eta = [v**p/A for v in x]
            assert sum(eta)==1
            assert sum((v/s)**p for v,s in zip(b,eta)) == A**(p+1)
    return count,60


def rates():
    count = 0
    for n in range(1,65):
        q = 2**(2*n)
        beta = q*q
        for u in (2**(2*j) for j in range(n+1)):
            v = Q(u,q)
            exponent = (Q(1,u*u) * Q(2**((u.bit_length()-1)//2),2**n))
            assert exponent*v >= Q(1,beta)
            count += 1
    return count


if __name__ == "__main__":
    results = [refinement(H,t) for H,t in ((11,2),(11,4),(12,4),(15,4))]
    print("flat edge recursions, seed sets, incorrect seam labels:",
          *(sum(r) for r in zip(*results)))
    print("dyadic support bounds, threshold optimizers:", *weight_tests())
    print("weighted exponential rates:", rates())
