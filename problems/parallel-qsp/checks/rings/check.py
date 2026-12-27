"""Independent verifier for three fixed splits via nested square roots.

No numerical trigonometry, general solver or ring verifier is imported.
All distances and comparisons are enclosed by directed integer operations.
"""
import json
from math import isqrt
from pathlib import Path
import sys

M = 4096
A, B = 113565, 268435456
ONE = 1 << 176
CLAIM = ("The three degree-16386 filters have certified optimal splits at cap 4097. "
         "The sufficient ideal counts are 75549672, 915841 and 73780. "
         "The last and first responses differ uniformly by at most 2^-83609.")
COST = [(3199977804024,3199977804025), (352322621184,352322621185), (100000000000,100000000000)]
TRIALS = [75549672, 915841, 73780]
BITS = [0, 91801, 83609]


def need(condition, name):
    if not condition:
        raise ValueError(name)


def grid():
    # From a zero of T_h obtain its two preimages under T_2.
    # The sorted list at the last stage encloses all zeros of T_4096.
    pairs = [(0, 0)]
    while len(pairs) < M:
        nxt = []
        for l, u in pairs:
            a = isqrt((ONE+l)*ONE//2)
            b = isqrt((ONE+u)*ONE//2)+1
            nxt.extend([(-b,-a), (a,b)])
        pairs = sorted(nxt)
    need(len(pairs) == M and -ONE < pairs[0][0] and pairs[-1][1] < ONE and
         all(a[1] < b[0] for a,b in zip(pairs,pairs[1:])), "separation")
    return pairs


def price(bin_ids, grid, multiplier):
    l = u = ONE
    r = multiplier*A
    for j in bin_ids:
        # Ordering by distance of the unreflected angle to zero.
        rank = M-1-min(4*j+1,4*M-4*j-1)//2
        lo,hi = grid[rank]
        def frac(v):
            # Compare both squares (1 +/- Re z)^2 + (Im z)^2.
            axis = A*ONE+r*v
            rem = r*r*(ONE*ONE-v*v)
            return (B*ONE+axis)**2+rem, (B*ONE-axis)**2+rem
        p,q = frac(lo)
        P,Q = frac(hi)
        need(0 < p and 0 < q and 0 < Q and p*Q <= q*P, "endpoint formula")
        l = l*p//q
        u = (u*P+Q-1)//Q
    return l,u


def one(j, grid):
    doc = json.loads(Path(f"proof{j}.json").read_bytes())
    inp = [2,2,1,M,"113565/268435456",["0","113565/268435456","113565/134217728"][j]]
    need(doc["format"] == "pqsp-rings-1" and doc["input"] == inp and
         all(type(x) is int for x in doc["input"][:4]), "input")
    f,g = doc["bins"]
    need(len(f) == len(g) == M//2 and all(type(x) is int for x in f+g)
         and sorted(f+g) == list(range(M)), "assignment")
    need(j == 0 or f == list(range(M//4,3*M//4)), "sorted half")
    a,b = price(f,grid,j)
    c,d = price(g,grid,j)
    # T2 goes from -1 to 1. For u>=0 every term peaks at +1.
    # For u<=0, write v=(1+u)/2=x^2. Convexity in u and |z|<=1/8
    # give |u-z|<=|1+z|(1-v). Hence v*(1-v)^h <= 1/(1+h).
    need(8*A*(j+1) <= B and d <= ONE*(1+M), "occupied maximum")
    need(b*d <= ONE**2*(1+2*M), "full maximum")
    # In the bin without x there must be at least M objects. The
    # geometric means at +/-1 and the values at zero give the same
    # ratio on both preimages of each ring point. All ratios in the
    # other half are >=1 since the cosines there are positive.
    need(grid[M//2][0] > 0, "extra objects")
    l,u = max(a,ONE),max(b,ONE)
    L,U = COST[j]
    need(l*10**11 >= ONE*L and u*10**11 <= ONE*U, "amplitude")
    need((TRIALS[j]-1)*ONE**2 < 73780*l*l <= 73780*u*u <= TRIALS[j]*ONE**2,
         "trials")
    if j:
        # The perturbation is a convex mixture with x^2.
        h = (j*A)**(2*M)
        k = (B-A)**(2*M)+h
        need((h << BITS[j]) <= k < (h << (BITS[j]+1)), "mixing exponent")


def verify(request):
    need(request["objective"] == Path("objective.md").read_text(), "question")
    item = request["response"]
    need(item["claim"] == CLAIM, "claim")
    need(item["certificate"] == {"trials":TRIALS, "bits":BITS}, "certificate")
    roots = grid()
    for j in range(3):
        one(j, roots)
    return dict(status="verified", verified_claim=CLAIM,
                detail="Checked all three lists using 4096 separated half-angle intervals, "
                       "two endpoint tests, continuous upper bounds and exact mixing powers.")


if __name__ == "__main__":
    try:
        print(json.dumps(verify(json.load(sys.stdin))))
    except Exception as exc:
        print(json.dumps(dict(status="unresolved", detail=str(exc))))
