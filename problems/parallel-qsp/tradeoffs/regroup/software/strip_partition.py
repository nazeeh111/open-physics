"""Simultaneous greedy grouping on [-1,1] in the critical strip.

Each root is (a,b,c) for (a+i*b)/c, with integer entries, c>0.
Packets contain zero-based occurrence indices. All returned prices are
exact squared continuous norm ratios. Only standard Python is used.
"""
from fractions import Fraction
from math import prod


def _ratios(roots,d):
    n=len(roots)
    if type(d) is not int or d<2 or n<d or n%d:
        raise ValueError("expected d>=2 and d*q roots, q>=1")
    ratios=[]
    for z in roots:
        if (not isinstance(z,(list,tuple)) or len(z)!=3
                or any(type(t) is not int for t in z)):
            raise ValueError("expected an integer triple")
        a,b,c=z
        if c<=0 or 2*a*a>c*c:
            raise ValueError("bad denominator or root outside the critical strip")
        ratios.append(Fraction((c-a)**2+b*b,(c+a)**2+b*b))
    return ratios


def assign_strip(roots,d,row_order=None):
    """One partition for every size. Optional row_order permutes the q rows."""
    ratios=_ratios(roots,d)
    q=len(roots)//d
    if row_order is None:
        row_order=range(q)
    else:
        row_order=tuple(row_order)
        if (any(type(i) is not int for i in row_order)
                or sorted(row_order)!=list(range(q))):
            raise ValueError("expected a permutation of 0,...,q-1")
    ordered=sorted(range(len(roots)),key=ratios.__getitem__,reverse=True)
    loads=[Fraction(1)]*d
    packets=[[] for _ in range(d)]
    for row in row_order:
        slots=sorted(range(d), key=loads.__getitem__)
        for j,i in zip(slots,ordered[row*d:(row+1)*d]):
            packets[j].append(i)
            loads[j]*=ratios[i]
    return packets


def _prefix(roots, packets):
    d=len(packets)
    ratios=_ratios(roots,d)
    q=len(roots)//d
    ids=[i for p in packets for i in p]
    if (any(len(p)!=q for p in packets)
            or any(type(i) is not int for i in ids)
            or sorted(ids)!=list(range(len(roots)))):
        raise ValueError("invalid packet sizes or labels")
    loads=[prod(ratios[i] for i in p) for p in packets]
    order=sorted(range(d),key=loads.__getitem__,reverse=True)
    H=[Fraction(1)]
    for j in order:
        H.append(H[-1]*loads[j])
    return H,order


def squared_binary(roots,packets):
    """Exact squared worst costs for p=1,...,floor(d/2) in the given partition."""
    H,_=_prefix(roots,packets)
    den=max(H[0],H[-1])
    return [max(den,H[p],H[-1-p])/den for p in range(1,len(packets)//2+1)]


def regroup_certificate(roots,packets,allowed):
    """Return (exact squared worst cost, allowed-list index, grouped packet IDs).

    The grouped packet IDs are in the order of that particular list.
    Each allowed entry must be an iterable of positive integers summing to d.
    """
    H,order=_prefix(roots,packets)
    d=len(packets)
    best=None
    for idx,entry in enumerate(allowed):
        size=tuple(entry)
        if any(type(a) is not int or a<=0 for a in size) or sum(size)!=d:
            raise ValueError("invalid grouping")
        # Record the predecessor the first time each total becomes reachable.
        pred={0:None}
        for j,a in enumerate(size):
            for p in tuple(pred):
                pred.setdefault(p+a,(p,j))
        p=max(pred,key=H.__getitem__)
        if best is None or H[p]>best[0]:
            best=H[p],idx,size,p,pred
    if best is None:
        raise ValueError("empty grouping family")
    num,idx,size,p,pred=best
    positions=[p,0]
    selected=set()
    while p:
        p,j=pred[p]
        selected.add(j)
    groups=[]
    for j,a in enumerate(size):
        side=int(j in selected)
        start=positions[side]
        groups.append(order[start:start+a])
        positions[side]+=a
    return num/max(H[0],H[-1]),idx,groups


def regroup_worst(roots,packets,allowed):
    """Exact squared worst cost for the allowed grouping lists."""
    return regroup_certificate(roots,packets,allowed)[0]
