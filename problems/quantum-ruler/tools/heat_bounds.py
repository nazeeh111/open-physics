"""Prove three finite-temperature dimer bounds by integer trace moments.

There is no floating-point diagonalization. Each four-dimer chain can
be checked separately in arbitrary-precision arithmetic.
"""
from fractions import Fraction as Q
from math import factorial,lcm
from pathlib import Path
import json

from quantum_ruler import bridges as br
from quantum_ruler.geometry import DATA,down,up
from quantum_ruler.spectra import KB_UP

CAPS=json.loads((DATA/"heat.json").read_text())
M=4
ORDER=180


def _block(n,spin_up,strong,weak):
    """Integer matrix for C I - H in a fixed magnetization sector.

    Each local term contributes a positive multiple of a singlet projector.
    Return sparse rows and a common denominator.
    """
    denom=2*lcm(strong.denominator,weak.denominator)
    basis={state:i for i,state in enumerate(s for s in range(1<<n) if s.bit_count()==spin_up)}
    rows=[]
    for state,i in basis.items():
        row={i:0}
        for a in range(n-1):
            mask=3<<a
            if state&mask not in (0,mask):
                v=weak if a%2 else strong
                mul=(v*denom/2).__floor__()
                if 2*mul!=v*denom or mul<0:
                    raise ArithmeticError("nonintegral local projector")
                row[i]+=mul
                row[basis[state^mask]]=-mul
        rows.append(row)
    return [tuple(t.items()) for t in rows],denom


def _moments(rows,order):
    """Odd and even traces via Frobenius products of successive powers."""
    n=len(rows)
    a=[[int(i==j) for j in range(n)] for i in range(n)]
    values=[n]
    while len(values)<=order:
        b=[]
        for row in rows:
            out=[0]*n
            for j,w in row:
                out=[v+w*x for v,x in zip(out,a[j])]
            b.append(out)
        values.extend((sum(x*y for v,t in zip(a,b) for x,y in zip(v,t)),
                       sum(x*x for v in b for x in v)))
        a=b
    return values[:order+1]


def trace_check(strong,weak,cost,temperature,order=ORDER):
    if (not all(type(x) is Q and x>0 for x in (strong,weak,cost,temperature))
        or type(order) is not int or order<1):
        raise ValueError("positive coefficients, temperature and integer order required")
    n=2*M
    theta=KB_UP*temperature
    shift=M*strong+(M-1)*weak/4
    radius=M*strong+(M-1)*weak
    if radius/theta>=order+2:
        raise ValueError("increase Taylor order")
    tr=[0]*(order+1)
    for spin in range(M+1):
        rows,d=_block(n,spin,strong,weak)
        mult=1 if spin==M else 2
        for j,v in enumerate(_moments(rows,order)):
            tr[j]+=v*mult
    if tr[0]!=2**n or Q(tr[1],d)!=2**(n-2)*radius:
        raise ArithmeticError("magnetization multiplicities or first moment")
    # Bound Tr exp((shift-H)/theta) from above. All retained terms
    # are nonnegative. The remainder uses the full spectral interval.
    power=ONE=Q(1)
    val=Q(tr[0])
    rhs=term=ONE
    for i in range(1,order+1):
        power/=d*theta*i
        val+=tr[i]*power
        term*=(shift+M*cost)/(theta*i)
        rhs+=term
    end=radius/theta
    tail=(2**n)*end**(order+1)/factorial(order+1)/(1-end/(order+2))
    return dict(terms=order+1,integer_sector_max=70,
          pass_bound=val+tail<rhs,relative_slack_lower=down((rhs-val-tail)/rhs,12),
          relative_tail_upper=up(tail/rhs,25))


def verify():
    for name,b in CAPS['profiles'].items():
        k=br._weights(br.TABLE['scenarios'][name])[3]
        report=trace_check(Q(b['block_triplet_meV']),Q(M,M-1)*k,
                           Q(b['block_cost_meV']),Q(CAPS['maximum_cold_K']))
        if not report["pass_bound"]:
            raise ArithmeticError((name,report))
        print(name,report,flush=True)
    print("PASS three four-dimer free-energy comparisons by integer traces",flush=True)


if __name__=="__main__":
    verify()
