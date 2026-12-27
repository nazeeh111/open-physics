"""Exact scrutiny of two ways to trade Gaussian error for lower cost.

The generator is optional. All coefficients, isolating disks, objective
bounds, interpolation identities and strict price tests are replayed here.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt, prod
from check import cosine_bound, evaluate, individual, insist, multiply, nat
from check import plus, rational, root_list
from peak_check import distance, two_probes
import row_prices


def truncation(m):
    degree = 2*m+4
    f = [Q((-1)**(j//2), factorial(j//2)) if j%2==0 else Q(0)
         for j in range(2*degree+1)]
    return f, Q(1, factorial(degree+1))


def cosines(f):
    # (cos t)^j and a common set of denominators.
    c = [Q(0)]*len(f)
    for j,x in enumerate(f):
        if x:
            for i in range(j+1):
                c[abs(j-2*i)] += x*comb(j,i)/(1<<j)
    return c


def check_design(m,mode,l,a,proof):
    insist(nat(m,6)%6==0 and nat(l)%2==0 and l<m,"degrees")
    a = rational(a)
    n = m-l
    u = Q(0)
    f,tail = truncation(m)
    layers = proof["roots"]
    insist(len(layers)==1 and nat(layers[0]["multiplicity"],1)==1,"layer count")
    raw = layers[0]["f"]
    insist(len(raw)==2*n+1 and all(type(v) is int for v in raw),"core degree")
    core = [rational(proof["scale"])*v for v in raw]
    points = root_list(core,layers)
    insist(all(y>r for x,y,r in points) and len(points)==n,"nonreal core")
    response = core
    if mode=="shift":
        insist(l==0 and a>=1,"shift range")
        cf = cosines(f)
        expected = cf[:2*m+1]
        expected[-1] += (a**m-1)*abs(cf[2*m+2])
        insist(cosines(core)==expected,"wrong projection")
    else:
        insist(mode=="interpolate" and 0<l and 0<=a<2,"interpolation parameters")
        u = a*a/m
        # Check that the full response interpolates the truncation
        # at all zeros of T_{2n+2}. The multiplier never vanishes there.
        for _ in range(l):
            response = multiply(response,[Q(1),Q(0),-u])
        c = cosines(plus(f,[-x for x in response]))
        d = 2*n+2
        for j in range(len(c)-1,d,-1):
            c[abs(2*d-j)] -= c[j]
        insist(not any(c[:d]),"interpolation residual")
    diff = plus(f,[-x for x in response])
    bias = cosine_bound(diff)+tail
    witness = max(abs(evaluate(diff,t)) for t in (0,1))-tail
    insist(0<witness<=bias<Q(1,4),"error brackets")
    return core,points,u,witness,bias


def singles(core,points,u,l):
    """Opposite real roots can share a local interval probability."""
    # The core contributes exactly one conjugate pair to each active slot.
    # The other slots are constants or the l factors 1-u*x^2.
    cost = []
    for side in (0,1):
        cost.append(core[-1]*prod(max(distance(p,t)[side] for t in (-1,1))
                                  for p in points))
    w = 1<<112
    v = isqrt((u*w*w)//1)
    root = Q(v,w), Q(v+(v*v!=u*w*w),w)
    squares = [cost[j]*(1+root[j])**(2*l) for j in (0,1)]
    insist(cost[0]>0 and squares[1]<squares[0]*(1+Q(1,1<<52)),
           "wide singleton bounds")
    return cost,squares


def triples(core,points,proof):
    m = len(points)
    bins,peaks = proof["bins"],proof["peaks"]
    insist(len(bins)==m//3 and all(len(g)==3 for g in bins),"cubic groups")
    prices = row_prices.verify(points,bins,peaks,proof["dual"])
    floors,ceilings = [],[]
    for row,peak in zip(bins,peaks):
        lo,hi = individual(points,row,peak)
        insist(lo>max(prod(distance(points[i],t)[1] for i in row)
                      for t in (-1,1)),"interior maximum unproved")
        floors.append(lo)
        ceilings.append(hi)
    a,b = core[-1]*prod(floors),core[-1]*prod(ceilings)
    insist(0<a<=b<a*(1+Q(1,1<<48)),"wide cubic bounds")
    # An upper enclosure on the *exact* endpoint benchmark. Any candidate
    # choice of missed objects bounds the minimum of the endpoint products.
    tiny = core[-1]*two_probes(points,m//3,3)
    ends = [sorted(distance(p,t)[1] for t in (-1,1)) for p in points]
    ends.sort(key=lambda t:t[1]/t[0],reverse=True)
    large = core[-1]*prod(lo if i<m//3 else hi for i,(lo,hi) in enumerate(ends))
    insist(0<tiny<=large<a,"endpoint comparison")
    return (a,b), (tiny,large), prices


def audit(m,mode,l,a,proof):
    core,pts,u,lo,hi = check_design(m,mode,l,a,proof)
    formula = singles(core,pts,u,l)
    triple = triples(core,pts,proof) if mode=="shift" else None
    return lo,hi,formula,triple
