"""Integer and rational checks of the chain bounds in docs/vanadate.md."""
from fractions import Fraction as Q
import json
from math import factorial,lcm

from quantum_ruler.geometry import DATA,up,down
from quantum_ruler.entropy_paths import _log,TWO,R
from tools.heat_bounds import _moments

DATASET=json.loads((DATA/"chains.json").read_text())
CAP=DATASET["proof"]
ORDER=168


def _rows(n,weights,m):
    """Nonnegative form of sum w_i P_i on an even path or ring."""
    if len(weights) not in (n-1,n) or n%2 or any(type(w) is not Q or w<0 for w in weights):
        raise ValueError("an even antiferromagnetic ring or open segment is required")
    d=2*lcm(*(w.denominator for w in weights))
    basis={v:i for i,v in enumerate(x for x in range(1<<n) if x.bit_count()==m)}
    entries=[]
    for bits,i in basis.items():
        row={i:0}
        for k,w in enumerate(weights):
            mask=(1<<k)|(1<<((k+1)%n))
            if bits&mask not in (0,mask):
                val=w*d/2
                if val.denominator!=1:
                    raise ArithmeticError("nonintegral projector weight")
                row[i]+=int(val)
                j=basis[bits^mask]
                row[j]=row.get(j,0)+int(val)
        entries.append(tuple(row.items()))
    return entries,d


def power(n,weights,steps=180):
    rows,d=_rows(n,weights,n//2)
    x=[1]*len(rows)
    for _ in range(steps):
        y=[sum(w*x[j] for j,w in row) for row in rows]
        if min(y)<=0:
            raise ArithmeticError("positive vector required")
        x=y
    ratios=[Q(sum(w*x[j] for j,w in row),x[i]*d) for i,row in enumerate(rows)]
    return min(ratios),max(ratios)


def traces(n,weights):
    tr=[0]*(ORDER+1)
    for spin in range(n//2+1):
        rows,d=_rows(n,weights,spin)
        for k,z in enumerate(_moments(rows,ORDER)):
            tr[k]+=z*(1 if 2*spin==n else 2)
    if tr[0]!=2**n or Q(tr[1],d)!=sum(weights)*2**(n-2):
        raise ArithmeticError("trace check failed")
    return n,sum(weights),tr,d


def pressure(data,beta):
    """Enclose per-spin natural log of the partition function."""
    n,total,tr,d=data
    r=total*beta
    if not 0<=r<ORDER+2:
        raise ValueError("increase order")
    f=Q(1)
    value=Q(tr[0])
    for i in range(1,ORDER+1):
        f*=beta/(d*i)
        value+=tr[i]*f
    tail=2**n*r**(ORDER+1)/factorial(ORDER+1)/(1-r/(ORDER+2))
    return (_log(value)[0]-r/4)/n,(_log(value+tail)[1]-r/4)/n


def verify():
    u=Q(1)
    ring_weights=(u,)*8
    lower8=power(8,(u,)*7)[0]-Q(7,4)
    upper6=power(6,(u,)*5)[1]-Q(5,4)
    trial=(lower8-upper6)/2
    limit=(power(8,ring_weights)[1]-2)/8
    z=tuple(map(Q,CAP["center_weights"]))
    cost=power(6,z,steps=1100)[1]-sum(z)/2
    print("trial at least",down(trial,10),"ring ceiling",up(limit,10),
          "six sites at most",up(cost,10),flush=True)
    if (trial<Q(CAP["trial_gain"]) or limit>Q(CAP["bulk_gain_ceiling"]) or
        cost>Q(CAP["center_ceiling"]) or len(z)!=5 or z[2]!=1 or sum(z)>2):
        raise ArithmeticError("chain energy comparison")
    ring=traces(8,ring_weights)
    for b,upper in CAP["ring_pressures"].items():
        v=pressure(ring,Q(b))[1]
        if v>Q(upper):
            raise ArithmeticError((b,up(v,12),upper))
        print("ring",b,up(v,10),flush=True)
    a,b=Q(CAP["ratio"]),Q(CAP["example_beta"])
    block=traces(4,(u,)*3)
    lo,hi=pressure(block,b)[0],pressure(ring,a*b)[1]
    if lo<Q(CAP["block_pressure_lower"]) or hi>Q(CAP["ring_pressure_upper"]):
        raise ArithmeticError("warm feasibility example")
    s=(a*Q(CAP["block_pressure_lower"])-Q(CAP["ring_pressure_upper"]))/(a-1)
    print("uniform chain example at 20 K",down(R*s,8),"J/mol K",flush=True)
    if R*s<Q("5.58"):
        raise ArithmeticError("example entropy")
    print("PASS open-chain trial, bulk energy, six-site cost, ring pressures and warm example",flush=True)


if __name__=="__main__":
    verify()
