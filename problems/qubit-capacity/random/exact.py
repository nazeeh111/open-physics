"""Exact checks for the finite statements in main.tex. Standard library only."""

from collections import Counter
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

Q = F(4873, 20000)
T = 1 - F(4, 3)*Q


def log_bounds(x):
    """Enclose ln(x) using 128 terms and a geometric tail after removing powers of 2."""
    def near_one(y):
        z = (y-1)/(y+1)
        partial = sum(2*z**(2*i+1)/(2*i+1) for i in range(128))
        return partial, partial+2*z**257/(257*(1-z*z))

    assert x >= 1
    e = 0
    while x >= 2:
        e += 1
        x /= 2
    u, v = near_one(x)
    a, b = near_one(F(2))
    return u+e*a, v+e*b


def log2_bounds(x):
    l, u = log_bounds(x)
    l2, u2 = log_bounds(F(2))
    return l/u2, u/l2


def constants():
    a, b = log2_bounds(1/(1-Q))
    c, d = log2_bounds(3*(1-Q)/Q)
    assert F(".1872337089") < a+Q*c-1 < b+Q*d-1 < F(".1872337090")
    assert F("1.38195346")**2 < Q*(1-Q)*c*c < Q*(1-Q)*d*d < F("1.38195347")**2
    assert (1+3*F(71,100))/(1-F(71,100)) == F(313,29) < 11
    assert sum(F(5)**k/factorial(k) for k in range(10)) > 121
    assert 1-T/F(71,100) > F(30,1024)
    assert 1-T/F(169,250) > F(30,32768)
    assert F(1,71) > F(30*6,16384)
    assert max(F(1,1024), F(1,32768), F(6,16384)) <= F(1,64*6)
    assert F(63,64)*F(31,32) > F(4,5)
    a, b = 1-Q, Q/3
    even = [a*a+b*b, 2*a*b, 2*b*b, 2*b*b]
    odd = [b*(a+b)]*4
    assert sum(even+odd) == 1
    assert 4*(min(even)+min(odd)) == 4*b == 1-T
    assert round(max(even)+max(odd),6) == F(".646686")
    # Replacing the minimum by a row average would violate Choi positivity.
    assert sum(even)/4 > min(even)
    print("Entropy, dispersion, heat intervals and the two-site example passed.")


def finite_codes():
    """Integer comparisons for both the tail cutoff and the finite extension bound."""
    n=60000
    denominator=60000**n
    denom_tail=20000**n
    rows=((9000,14036,23,8192,10),(9600,14223,13,128,6),
          (9900,14316,8,16,4),(10000,14347,7,8,4))
    for k,m,d,j,exc in rows:
        cutoff = n+k+360
        p0 = 45381**(n-m-1)*4873**m
        assert (p0*4873 << cutoff) <= denominator < (p0*45381 << cutoff)
        z = F(m*15127,(n-m+1)*4873)
        assert z < 1
        error = F(1,2**24)+F(2*(k+40)+1,2**40)+F(2*6**40,2**136)
        budget = (F(1,2**d)-error)*(1-z)
        prob_num = comb(n,m)*4873**m*15127**(n-m)
        assert prob_num*budget.denominator < budget.numerator*denom_tail
        assert F(j,2**d) == F(1,2**exc)
    print("The two adjacent weights and the extension bounds passed for all four 60000-site codes.")


def normal_curve():
    """Enclose the plotted Gaussian values by rational Taylor series."""
    def arctan_bounds(x):
        terms = [(-1)**j*x**(2*j+1)/(2*j+1) for j in range(31)]
        return sum(terms[:-1]), sum(terms)

    a, b = arctan_bounds(F(1,5))
    c, d = arctan_bounds(F(1,239))
    pi_lo, pi_hi = 16*a-4*d, 16*b-4*c
    lower, upper = F(".3989422804014326"), F(".3989422804014328")
    assert 2*pi_hi*lower*lower < 1 < 2*pi_lo*upper*upper
    tex = Path(__file__).with_name("main.tex").read_text(encoding="utf-8")
    points = tex.split("plot[smooth] coordinates {",1)[1].split("};",1)[0]
    data = [(F(x),F(y)) for x,y in re.findall(r"\(([-.0-9]+),([.0-9]+)\)",points)]
    assert [x for x,y in data] == [F(i,4) for i in range(-12,13)]
    for x,y in data:
        z = abs(x)
        terms = [(-1)**k*z**(2*k+1)/(2**k*factorial(k)*(2*k+1)) for k in range(41)]
        low = lower*sum(terms[:-1])
        high = upper*sum(terms)
        ordinate = F(1,2)-y if x >= 0 else y-F(1,2)
        assert ordinate-F(1,20_000_000) < low <= high < ordinate+F(1,20_000_000)
    print("All 25 coordinates of the limiting normal curve passed.")


def curvature():
    """Recompute the scalar comparisons in Yan and Gan, 2612.10259v1, section 4."""
    t = F(71,100)
    a, b = (1+3*t)/4, (1-t)/4
    c = b/a
    assert 1-t-t*t/(3*a) > F(1,400)
    # Increasing-degree coefficient lists for L(v) and (1+v)T(v).
    L = [(1-t)*c+t, (1-t)*c-t]
    U = [F(1,(2*i+1)*(2*i+3)) for i in range(6)] + [F(1,26)]
    poly = [F(0)]*15
    for j,w in enumerate(L):
        poly[j] += F(399,400)*w
        for i,coef in enumerate(U):
            for degree in (2*i,2*i+1):
                poly[degree+j] -= t*t*w*coef/a
    poly[0] -= t*t
    poly[1] += t*t
    coeffs = []
    for j in range(4):
        # Re-expand the polynomial at v=(j+y)/4 and then in the Bernstein basis.
        r = [sum(poly[d]*comb(d,i)*j**(d-i)/4**d for d in range(i,15))
             for i in range(15)]
        for k in range(15):
            coeffs.append(sum(r[i]*comb(k,i)/comb(14,i) for i in range(k+1)))
    assert len(coeffs)==60 and min(coeffs)>F(1,10000)
    print("Yan and Gan's 60 rational curvature coefficients exceeded 1/10000.")


def commute(x,y,n):
    mask = (1<<n)-1
    return not ((((x & (y>>n))^(y & (x>>n))) & mask).bit_count() % 2)


def dual(S,n):
    return tuple(x for x in range(4**n) if all(commute(x,y,n) for y in S))


def grow(S,x):
    return tuple(sorted((*S,*(y^x for y in S))))


def isotropic_spaces(n):
    spaces = {(0,)}
    for i in range(n+1):
        yield spaces
        if i<n:
            counts = Counter(grow(S,v) for S in spaces for v in dual(S,n) if v not in S)
            assert len(set(counts.values())) == 1
            spaces = set(counts)


def weight(x,n):
    return ((x | (x>>n)) & ((1<<n)-1)).bit_count()


def masses(group,weights):
    return [sum(weights[y^x] for y in group) for x in range(len(weights))]


def incidence():
    count = 0
    for n in (1,2,3):
        size = 4**n
        # A nonsymmetric nonproduct subprobability after normalization.
        weights = [((11*x+5)**2 % 31) if x%7 else 0 for x in range(size)]
        tot = sum(weights)
        for i,spaces in enumerate(isotropic_spaces(n)):
            count += len(spaces)
            k=n-i
            for orthogonal in (False,True):
                groups = [dual(S,n) if orthogonal else S for S in spaces]
                card = len(groups[0])
                assert all(len(S)==card for S in groups)
                hist = Counter(v for S in groups for v in S if v)
                assert all(hist[x]*(size-1)==len(groups)*(card-1) for x in range(1,size))
                cells = size//card
                square_sum = 0
                for S in groups:
                    row = masses(S,weights)
                    square_sum += sum(x*x for x in row)//card
                coll = F(card-1,size-1)
                assert F(square_sum,len(groups)) == (1-coll)*sum(x*x for x in weights)+coll*tot*tot
                assert F(square_sum,len(groups))-F(tot*tot,cells) <= max(weights)*tot
            for S in spaces:
                Sp = dual(S,n)
                assert set(S) <= set(Sp) and dual(Sp,n)==S
                assert len(Sp)==len(S)*4**k
                assert len(S)*len(Sp)==size
    assert count==4+31+514
    print("Both quotient collision calculations passed for all 549 spaces on one to three sites.")


def translates():
    n=3
    alphabet=range(4**n)
    marked={0,1,4,5,7,33,40,41}
    steps=0
    for i,spaces in enumerate(isotropic_spaces(n)):
        if i==n:
            break
        for S in spaces:
            candidates=[x for x in dual(S,n) if x not in S]
            assert len(candidates)*2**(i+1)>=len(alphabet)
            h=[2**sum((x^s) in marked for s in S)-1 for x in alphabet]
            mean=F(sum(h),len(alphabet))
            total=0
            for v in candidates:
                T=grow(S,v)
                steps+=1
                for x in alphabet:
                    hv=(1+h[x])*(1+h[x^v])-1
                    assert hv==2**sum((x^s) in marked for s in T)-1
                    total+=hv
            assert F(total,len(alphabet)*len(candidates))<=2*mean+2**(i+1)*mean*mean
    print(f"Affine potential identity and conditional recurrence passed for {steps} commuting steps.")


def word_law(multiplier,n):
    a,b=(1+3*multiplier)/4,(1-multiplier)/4
    return [a**(n-weight(x,n))*b**weight(x,n) for x in range(4**n)]


def tilted_weights():
    n=2
    labels=range(4**n)
    p=word_law(F(7,10),n)
    z=word_law(T/F(7,10),n)
    q=word_law(T,n)
    assert all(sum(p[x]*z[x^y] for x in labels)==q[y] for y in labels)
    for spaces in isotropic_spaces(n):
        for S in spaces:
            Sp=dual(S,n)
            b1,b=masses(Sp,p),masses(Sp,q)
            m1,m=masses(S,p),masses(S,q)
            first=F(0)
            for y in labels:
                # Independent replica in the formula for R_1.
                same=sum(p[a]*z[c] for a in labels for c in labels if y^a^c in Sp)
                assert same==b[y]
                first+=sum(p[x]*z[x^y]*same/b1[x] for x in labels)
                second=sum(p[x]*z[x^y]*(q[y]*m1[x])/(m[y]*p[x]) for x in labels)
                assert second==q[y]
            assert first==1
    print("Both tilted sampling identities passed on all two-site codes.")


if __name__=="__main__":
    constants()
    finite_codes()
    normal_curve()
    curvature()
    incidence()
    translates()
    tilted_weights()
    print("All exact checks passed.")
