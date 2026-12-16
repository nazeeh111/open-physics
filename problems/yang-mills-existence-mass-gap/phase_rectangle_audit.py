"""Matrix and arithmetic controls for near-saturation of the phase count."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def mul(a,b):
    return [(x*b[0]+y*b[2]) if j==0 else x*b[1]+y*b[3]
            for x,y in ((a[0],a[1]),(a[2],a[3])) for j in (0,1)]


def tr(a):
    return a[0]+a[3]


def mat():
    count=control=0
    for a,b,c in product(range(1,5),range(4),range(1,5)):
        if a*c<b*b:
            continue
        K=[a,b,b,c]
        U=mul(K,K)
        Z=tr(mul(U,U))
        for mask in range(16):
            B=[[x if (j>>k)&1 else 0 for k,x in enumerate(K)] for j in (mask,15-mask)]
            p=max(Q(tr(mul(mul(A,K),U)),Z) for A in B)
            r=sum(Q(tr(mul(mul(A,A),U)),Z) for A in B)
            e=2*(1-r)
            # α²=p+4e+4√(pe). Keep rational and radical coefficients.
            w=p+4*e
            A,B=Q(1),Q(0)
            for k in range(2,9):
                power=mul(U,U)
                for _ in range(k-1):
                    power=mul(power,mul(U,U))
                value=Q(tr(power),Z**k)
                A,B=w*A+4*p*e*B,w*B+4*A
                delta=value-p**(k-1)-16*k*k*e*A
                assert delta<=0 or delta**2 <= (16*k*k*e*B)**2*p*e
                if value>p**(k-1):
                    control+=1
                count+=1
    return count,control

def geometry():
    count=0
    for t,a in product((4,8,12,16,20),(1,3,7,11)):
        for l in range(t*a,4*t*a+1):
            u=4*((l+4*a-1)//(4*a))
            assert Q(l,a)<=u<=4*t and Q(l,a*u)>=Q(t,t+4)
            count+=1
    return count


if __name__=="__main__":
    print("Power controls, errors if ε omitted",mat())
    print("Mesh rounding",geometry())
