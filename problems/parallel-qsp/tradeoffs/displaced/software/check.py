"""Exact checks for displaced roots. This program supplements the proof."""
from fractions import Fraction as F
from random import Random
from itertools import combinations
from math import prod
from pathlib import Path
from subprocess import run, PIPE
from sys import executable
from boxes import solve, dyadic, rows


def check(statement, reason):
    if not statement:
        raise AssertionError(reason)


def counts(roots, x, r):
    return sum(r*r / (r*r+(x-t)**2+b*b) for t,b in roots)


def charging():
    """Check transfer of local counts from distinct primary occurrences."""
    rng = Random(173076)
    total = 0
    for n in range(1, 18):
        real, bad = [], []
        for _ in range(n):
            h = F(1, 2**rng.randrange(2, 11))
            j = rng.randrange(-40, 41)
            t = (j+F(rng.randrange(100),100))*h
            a = h*(1+F(rng.randrange(100),100))
            bad.append((t,a))
            real.extend(((j+F(rng.randrange(100),100))*h,
                         F(rng.randrange(100),100)*h) for _ in range(4))
        for i in range(45):
            x = F(rng.randrange(-100,101),100)
            r = F(1, 2**rng.randrange(1,17))
            check(4*counts(bad,x,r) <= 3*counts(real,x,r), (n,x,r))
            total += 1
    return total


def contact():
    """The running minimum and the derivative at sparse contact radii."""
    rng = Random(4)
    count = sparse = 0
    for j in range(70):
        radii = [F(1,2**q) for q in range(30,-1,-1)]
        roots = [(F(rng.randrange(51),51),F(1,2**rng.randrange(1,16)))
                 for _ in range(rng.randrange(8,18))]
        terms = [[r*r/(r*r+t*t+b*b) for t,b in roots] for r in radii]
        f = [sum(t)/r for t,r in zip(terms,radii)]
        p = [min(f[i:]) for i in range(len(f))]
        c = min(q/v for q,v in zip(p,f))
        L = 2
        while c*c*L <= 1:
            L *= 2
        B = 10*L
        for i, (t,r) in enumerate(zip(terms,radii)):
            count += 1
            if i:
                check(p[i]>=p[i-1], "monotonicity")
            if sum(a*a+b*b <= (B*r)**2 for a,b in roots)*100 > sum(t):
                continue
            sparse += 1
            check(p[i]==f[i], "contact")
            deriv = 1-2*sum(x*x for x in t)/sum(t)
            check(deriv >= F(24,25), (r,deriv))
    return count,sparse


def chords():
    """Endpoint probes of x^(2N) ((1+1/N)^2-x^2) times displaced factors."""
    total = 0
    for p in range(8,34):
        N = 2**p
        d = F(1,N)
        # The x derivative of x^(2N) times the quadratic is positive for x>0.
        check(N*((1+d)**2-1)>1, "endpoint maximum")
        height2 = 4*d
        gain = N*height2/(1+height2)
        check(gain > 1, "raw lift")
        for extra in (0,1,3,7,13):
            displaced = [(F(0),F(1,2**(i+1))) for i in range(extra)]
            Z = counts(displaced,F(0),F(1))
            real = 2*N+F(2)/(1+(1+d)**2)
            check(Z<=extra and 2*N>=(real+Z)/2, "middle count")
            total += 1
    return total


def no_middle():
    total = 0
    for p in range(6,60):
        m = 4**p
        check(12*m > 425*2**p, "strict endpoint maximum")
        check(10 > 3**2, "one marker beats Euler's number")
        total += 1
    return total


def general():
    """Compare the ordered sweeps with direct tests and enumerate band cuts."""
    rng = Random(211)
    total = 0
    for _ in range(400):
        k = F(rng.randrange(10),10)
        D = 1+rng.randrange(5)
        def row(real):
            t = F(rng.randrange(-40,41),32)
            h = F(rng.randrange(0 if real else 1,33),2**rng.randrange(5,12))
            return [str(t),str(h),rng.randrange(1,500000 if real else 5)]
        req = dict(primary=[row(True) for _ in range(8)],
                   displaced=[row(False) for _ in range(7)],
                   kappa=str(k),D=D,bands=1+rng.randrange(3))
        result = solve(req)
        a = list(rows(req["primary"],False))
        z = list(rows(req["displaced"],True))
        all_pairs = all(b <= k*abs(t-v)+D*r
                        for t,b,_ in a for v,r,_ in a+z)
        check(all_pairs == (result["height_failure"] is None), "height envelope")
        q = result["demand_per_occurrence"]
        for t,b,_ in z:
            h = dyadic(b)
            check(h <= b < 2*h, "dyadic")
            x = h*(t//h)
            supply = sum(l for v,r,l in a if x<=v<x+h and r<=h)
            need = q*sum(l for v,r,l in z if x<=v<x+h and r<2*h)
            if supply < need:
                check(result["box_failure"] is not None, "missing box rejection")
                break
        else:
            check(result["box_failure"] is None, "unexpected box rejection")
        heights = sorted({b for t,b,_ in z if t*t+b*b<=16 and F(1,result["n"]**3)<b<F(1,8)})
        if heights:
            def value(cuts):
                indices = (0,*cuts,len(heights))
                return prod(heights[j-1]/heights[i] for i,j in zip(indices,indices[1:]))
            best = min(value(c) for c in combinations(range(1,len(heights)),
                                                      min(req["bands"],len(heights))-1))
            calc = prod(F(v)/F(u) for u,v in result["height_bands"])
            check(calc==best, "band optimum")
        total += 1
    return total


def cli():
    here = Path(__file__).resolve().parent
    cases = here.parent/"cases"
    total = 0
    for name in ("bands","nested","varied"):
        p = run([executable,"-BSO",str(here/"boxes.py"),str(cases/(name+".json"))],
                stdout=PIPE,stderr=PIPE)
        check(p.returncode==0 and p.stdout==(cases/(name+"-answer.json")).read_bytes(),name)
        total += 1
    item = dict(kappa=0,D=1,bands=1,primary=[[0,0,2]],displaced=[])
    for key,value in (("D",False),("D","1e2"),("D","0.5"),("D",0),("bands",-1),("kappa",1),("kappa","1/0"),
                      ("primary",[[0,0,0]]),("displaced",[[1,0,1]]),("unused",0)):
        try:
            solve({**item,key:value})
        except (ValueError,ZeroDivisionError):
            continue
        raise AssertionError("invalid input")
    return total


if __name__ == "__main__":
    print("Box count comparisons",charging(),flush=True)
    print("Pressure windows and sparse contacts",contact(),flush=True)
    print("Chord comparisons",chords(),flush=True)
    print("Endpoint counterexamples",no_middle(),flush=True)
    print("Independent sweep and band-cut tests",general(),flush=True)
    print("Stored command outputs",cli(),flush=True)
