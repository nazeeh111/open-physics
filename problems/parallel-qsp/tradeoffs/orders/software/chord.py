"""Exact checks supporting a local bound and regrouping algebra. Python stdlib only."""
from fractions import Fraction as F
from itertools import product
from random import Random


def check(condition, evidence):
    if not condition:
        raise ArithmeticError(evidence)


def chord():
    # Geometrically, eta = lambda*s/length of the horizontal witness segment.
    eta = F(1, 1000)
    # Outside the projection gap and to its left, t <= 2 eta.
    # For t <= -1/10, the end inflation costs at most 2 eta^2 / t^2.
    check(F(1, 9) - 242*eta*eta >= F(1, 10), "far curvature")
    # For -1/10 <= t <= 2 eta a uniform cap works for each smoothed end.
    L, R = F(101,1000), F(1101,1000)
    check(L*L >= F(1,100)+4*eta*eta and R*R >= F(121,100)+4*eta*eta, "end caps")
    for p in (1,2):
        ratio = (F(p,3)-2*eta)**3/(L**(3-p)*R**p)
        check(ratio > 2, ("endpoint",p,ratio))
        print("Endpoint", p, "/3 cubed ratio", ratio)
    # Distances of the right witness to any outside projection in units of l.
    check((F(5,8)+2*eta+1)/(1-4*eta) <= 3, "width")
    check(F(1,5) >= F(5,4)**2/90, "near constant")
    # Cost inside and out. The first five terms of exp(3) exceed 6(2+eta).
    check(1+3+F(9,2)+F(27,6)+F(81,24)>6*(2+eta), "log-integral cost")
    print("Explicit one-root gain at least (l/s)^2 / 90. Other roots cost at most 4 in mean.")


def schedules():
    # Prefix and pair tests for every binary word of length up to 14.
    tested = 0
    for b in range(2, 15):
        for row in product((0,1),repeat=b):
            p = sum(row)
            partial = [0]
            for bit in row:
                partial.append(partial[-1]+p-b*bit)
            check(partial[-1]==0 and max(partial)-min(partial)<=p*(b-p), (b,row))
            if row == (1,)*p+(0,)*(b-p):
                check(max(partial)-min(partial)==p*(b-p), ("extreme",row))
            tested += 1
    print(tested, "binary words, including all adjacent extremes.")


def split():
    # Rational test of the exact regrouping inequality. Deliberately avoid
    # regularity, positivity or any saturation assumption on the total logs.
    rng=Random(152223)
    cases=0
    for G in range(1,101):
        for b in range(2,9):
            widths=[rng.randrange(b,2*b) for _ in range(G)]
            d=sum(widths)
            for p in {1, max(1,G//2), G, min(G+1,d//2), d//2}:
                S = rng.sample(range(d),p)
                ps=[0]*G
                bounds=[]
                for i, w in enumerate(widths):
                    bounds += [i]*w
                for label in S:
                    ps[bounds[label]]+=1
                t=min(p,G)
                gamma=F(sum(w for w,k in zip(widths,ps) if k),d)
                check(F(p,d)<=gamma<=min(1,F(2*p,G)),("gamma",G,b,p))
                check(sum(F(k*(w-k),w) for k,w in zip(ps,widths))<=F(p*(d-p),d),("Cauchy",G,b,p))
                check(sum(F(k,w) for k,w in zip(ps,widths))<=F(p,b),("coarse",G,b,p))
                # Denominator log norm set to zero. Allow extremely negative test values.
                FX=G-rng.randrange(1<<100)
                FY=G-rng.randrange(1<<100)
                Ft=min(FY,t-rng.randrange(1<<100))
                lhs=F(p,d)*(FX-FY)+Ft+gamma*(FY-Ft)
                check(lhs<=(1-gamma)*t+gamma*G<=3*p, ("common",G,b,p))
                cases+=1
    print(cases,"recombination tests including large negative 100-bit controls.")


if __name__ == "__main__":
    chord()
    schedules()
    split()
