#!/usr/bin/env python3
"""Recover the query charges from a certified root allocation, including parity."""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from join_check import verify
from verify import certify_layers, check, positive_unit, read, require


def depths(p, core):
    """A matching pair of reflected disks identifies a pair of actual roots.

    Parity is available when the multiset can be made symmetric about zero
    by conjugating individual occurrences. A missing match is charged at
    the general cost, without assuming the disks ruled out every match.
    """
    B,z = certify_layers(p,core["roots"])
    require(B>0 and not any(p[1::2]),"even input required")

    def definite(g):
        counts=Counter(z[i] for i in g)
        return all(counts[-x,y]==n and (x!=0 or y==0 or n%2==0)
                   for (x,y),n in counts.items())

    return sorted(len(g)*(1 if definite(g) else 2) for g in core["job"]["best"]["bins"])


def at_left(B, z, g):
    """Prove max at x=-1 by lower bounding [Q(-1)-Q(2t-1)]/t on 0<=t<=1.

    The polynomial Q is the product of the monic squared distances, with
    each distance multiplied by B before squaring. The constant cancels.
    """
    poly=[(1,1)]
    for i in g:
        x,y=z[i]
        x+=B
        factors=[
            (max(0,abs(x)-4)**2+max(0,abs(y)-4)**2, (abs(x)+4)**2+(abs(y)+4)**2),
            (-4*B*(x+4), -4*B*(x-4)), (4*B*B,4*B*B)]
        nxt=[(0,0)]*(len(poly)+2)
        for j,(a,b) in enumerate(poly):
            for k,(u,v) in enumerate(factors):
                t=(a*u,a*v,b*u,b*v)
                lo,hi=nxt[j+k]
                nxt[j+k]=lo+min(t),hi+max(t)
        poly=nxt
    return positive_unit([-hi for _,hi in poly[1:]])


def halve(p):
    """S(u) = R(sqrt((1+u)/2)), for an even R."""
    require(not any(p[1::2]),"parity")
    d=len(p)//2
    return [sum(Q(p[2*i])*comb(i,j)/2**i for i in range(j,d+1)) for j in range(d+1)]


def direct(case,p,path,build=False):
    from bench import key
    name=key(case)
    n=case[1]
    cap=(n+1)//2
    doc=read(path/(name+".json"))["core"]
    ans=check(doc,p,2)
    raw=depths(p,doc)
    require(len(raw)==2 and case[2]==2 and cap==max(map(len,doc["job"]["best"]["bins"])),
            "two-thread input")
    source="allocation"
    charges=raw
    if name=="entropy-28-2-0":
        # Composing the reduced response with T2 gives even polynomials.
        source="composition"
        q=halve(p)
        file=path/"halved"/(name+".json")
        if build and not file.exists():
            from join import start, search
            file.parent.mkdir(exist_ok=True)
            job,data=start(q,sample=1024)
            search(job,data,file)
        proof=read(file)
        ans=verify(proof,q,complete=True)
        B,z=certify_layers(q,proof["core"]["roots"])
        bins=proof["core"]["job"]["best"]["bins"]
        require(all(at_left(B,z,g) for g in bins),"unproved endpoint maximum")
        charges=sorted(2*len(g) for g in bins)
    # In the cases with doubled charge no parity allocation at the
    # degree cap exists. Both bins have odd degree and R(0) is positive.
    if max(charges)>cap:
        require(n%2==0 and cap%2==1 and p[0]>0 and charges==[n,n],
                "need a separate parity search")
    else:
        require(charges==[n//2,cap],"unexpected depth")
    return ans["amplitude"],charges,raw,source


if __name__=="__main__":
    from reserve_batch import instance
    c=("entropy",28,2,0)
    amp,d,q,s=direct(c,instance(c)[0],Path(__file__).resolve().parent.parent/"joins")
    print(s,d,q,tuple(map(float,amp)))
