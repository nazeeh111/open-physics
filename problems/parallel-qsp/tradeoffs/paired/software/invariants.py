"""Count identities, reserve inequalities and weighted tree updates.

The log-distance samples use 355-digit arithmetic. The combinatorial and
weighted count checks use integers and rational numbers.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from decimal import Decimal as De, localcontext


def ensure(condition, case):
    if not condition:
        raise AssertionError(case)


def check_prefixes():
    cases = pairs = 0
    for k in range(2, 13):
        for entries in combinations_with_replacement(range(6), k - 1):
            C = entries[::-1] + (0,)
            c = next((i + 1 for i in range(k - 1) if C[i] > C[i+1]), 0)
            N = 2 * max(1, C[0]) - 1
            for j in range(1, k + 1):
                earned = 0
                for p in range(1, j):
                    pairs += 1
                    earned += p <= c < j
                    gap = 2 * (C[p-1] - C[j-1])
                    ensure(gap <= N + 1, (C, p, j))
                    ensure(gap <= N - 1 + 2*(p <= c < j), (C, p, j, c))
                ensure(earned == c * (c < j), (C, j, earned))
            cases += 1
    print('prefix vectors', cases, 'ordered pairs checked', pairs)


def grids():
    count = 0
    for k in list(range(2, 45)) + [64, 100, 140]:
        b = list(range(k))
        v = [[2*c-2*k*(j < c) for j in range(k)] for c in range(k)]
        w = [[v[c][j] if j < c else max(v[c][j], j)
              for j in range(k)] for c in range(k)]
        alpha = max(sum(max(x, y) for x,y in zip(row, b)) for row in v)
        gamma = 0
        for a,c in combinations_with_replacement(range(k),2):
            area = sum(max(x,y) for x,y in zip(w[a],w[c]))
            base = sum(max(x,y) for x,y in zip(b,v[c]))
            ensure(area <= base, (k, a, c, area, base))
            ensure(2*(base-area) >= a, (k, a, c))
            gamma = max(gamma, sum(max(x,y,z) for x,y,z in zip(b,v[a],v[c])))
            count += 1
        ensure(3*alpha < 2*k*k, k)
        if k in [2,3,4,5,10,100]:
            print('k',k,'alpha, gamma',F(alpha,2*k),F(gamma,2*k))
    print('signed envelope cases', count)


def cyclic():
    states = pairs = 0
    for k in range(2, 13):
        for lengths in combinations_with_replacement(range(k), 4):
            C = [sum(j < length for length in lengths) for j in range(k)]
            c = next((i for i in range(1,k) if C[i-1] > C[i]),0)
            for p in range(k):
                if p < c:
                    ensure(C[p] >= 1 and c in lengths, (k, lengths, p))
                credit = sum(h < c <= p for h in range(p))
                debit = sum(p < c <= h for h in range(p+1,k))
                ensure(credit - debit == c - k*(p<c), (k,lengths,p))
                ensure(p >= c or p - 2*c + 2*k <= 2*k, (k,c,p))
                pairs += 1
            states += 1
    print('cyclic states',states,'labels',pairs)


def far():
    # Complex coordinates approaching the imaginary axis, large and small.
    # Arithmetic stays at least 90 decimal places beyond the smallest variation.
    count = 0
    with localcontext() as ctx:
        ctx.prec=355
        l,h=De(-1),De(1)
        for R in [De('0.1'),De('0.001')]:
            for y in [De('-0.999999999'),De('-0.5'),De('0')]:
                d = (l+y)/2
                for offset in [De(0),De('0.1'),De(1),De(10)**33]:
                    for v in [R, De(1),De(10)**10,De(10)**120]:
                        re = d-offset
                        mag = (re*re+v*v).sqrt()
                        size = (1+abs(re))/(1+mag)**2
                        def f(x):
                            return ((x-re)**2+v*v).ln()/2
                        H = f(h)-f(l)
                        ensure(H >= De('0.19')*size,(R,y,re,v,H,size))
                        for j in range(13):
                            x = y + (h-y)*j/12
                            ensure(f(l) <= f(x)+De('1e-340'),(y,re,v,x))
                            ensure(f(x) <= f(h)+De('1e-340'),(y,re,v,x))
                            deriv = abs((x-re)/((x-re)**2+v*v))
                            ensure(deriv <= 10*size/R**2,(y,re,v,x))
                            count += 1
    print('reserve coordinate checks',count)


def weighted_rounding():
    # Verify the two identities on which the small-beta rounding induction rests.
    # Fractions and all balance checks are exact. No randomized tail bound is inferred.
    cuts = 0
    for k in [3,4,7,9]:
        N=6*k
        for exponent in [1,60,250]:
            weights = [F(1,10**(exponent+i%7)) for i in range(N)]
            B = sum(weights)
            beta = B/N
            eps = F(1,10**20)
            rows = [[F(1,k)+eps*(2*(i%2)-1)*(2*p-k+1) for p in range(k)]
                    for i in range(N)]
            def A(z,C): return sum(rows[z][p] for p in C)
            def cut(C,Z):
                nonlocal cuts
                if len(C)<2: return
                left = C[:len(C)//2]
                for D,Y in [(left,Z[:6*len(left)]),(C[len(left):],Z[6*len(left):])]:
                    u = {i:A(i,D)/A(i,C) for i in Z}
                    Delta = sum(u.values())-len(Y)
                    correction = -Delta/len(Z)
                    ensure(sum(u[i]+correction for i in Z)==len(Y), (C,D))
                    ensure(sum(abs(correction)*weights[i] for i in Z)<=
                           k*beta*abs(Delta), (C,D))
                    for p in D:
                        eta={i:rows[i][p]/A(i,D)-F(1,len(D)) for i in Z}
                        delta0=sum(rows[i][p]/A(i,C) for i in Z)-6
                        delta1=sum(rows[i][p]/A(i,D) for i in Y)-6
                        tail=sum((int(i in Y)-u[i])*eta[i] for i in Z)
                        ensure(delta1==delta0-Delta/len(D)+tail,(C,D,p))
                    cuts+=1
                    cut(D,Y)
            # Deterministically skew the received row lists to give nonzero corrections.
            ids=list(range(0,N,2))+list(range(1,N,2))
            cut(list(range(k)),ids)
    print('exact weighted tree cuts',cuts)


if __name__ == "__main__":
    check_prefixes()
    grids()
    cyclic()
    far()
    weighted_rounding()
