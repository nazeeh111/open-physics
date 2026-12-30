"""Exact finite challenges for the clearance, shell and quadrature inputs.

Representative synthetic circles and point sets isolate the finite tests.
This program does not construct a polynomial at the asymptotic threshold.
"""
from fractions import Fraction as R
from itertools import product
from math import comb, factorial, isqrt, prod

def need(t,name):
    if not t:raise ArithmeticError(name)


def equation():
    # A rational bracket for e^2 and certified signs of one-variable
    # squared product equations with an exact norm.
    U=sum(R(2**k, factorial(k)) for k in range(70))
    V=U+2*R(2**70,factorial(70))
    need(V-U<R(1,10**64),"e^2")
    tested=0
    cap=0
    for n in (2,4,7,12):
        for a in (R(0), R(1), R(1,3), R(2**340+1,2**420), R(2**160+1,3)):
            # Roots all a+i/3 with a>=0, peak at -1.
            b=R(1,3)
            M2=((1+a)**2+b*b)**n
            for x in (R(-1), R(-2,3), R(0), R(1,7), R(1)):
                d=(x-a)**2+b*b
                boxes=[]
                for t in ((1-R(1,n**22))**2*U*(1-R(1,n**23)),U,V,V*(1+R(1,n**23))):
                    need(t>4,"log excess lower")
                    lo,hi=R(0),R(1)
                    if (d+1)**n<=t*M2:
                        lo=hi
                        cap+=1
                    else:
                        for _ in range(22*n.bit_length()+4):
                            h=(lo+hi)/2
                            if (d+h*h)**n<t*M2:lo=h
                            else:hi=h
                        need((d+lo*lo)**n<t*M2<=(d+hi*hi)**n,"root bracket")
                        need(2*n*lo*lo>=d+lo*lo,"derivative lower")
                    need(hi-lo<R(1,n**22),"precision")
                    boxes.append((lo,hi))
                    tested+=1
                need(boxes[-1][1]-boxes[0][0]<=R(5,n**22),"height stability")
    print("Certified",tested,"rational height brackets with",cap,"capped, including large and tiny coordinates.")


def packing():
    n=32
    # Coordinates on a common integer lattice. Distance comparisons are
    # exact. Heights and minimizing distances are rounded to n^-22.
    den=n**4
    r=den//4
    box=n**18
    probes=[(j*den//128, den//(n*n)*(1+j%3)) for j in range(-60,61)]
    def d2(z,p):
        x,y=z
        t,h=p
        return (x-t)**2+y*y+h*h
    def test(group):
        selected=[]
        for z in group:
            sel=min(probes,key=lambda p:isqrt(d2(z,p)*box**2))
            selected.append((sel[0]*box,sel[1]*box+1))
        c=8
        passed=True
        u=1
        while u<=16*r:
            for p in selected:
                k=sum(d2((x*box,y*box),p)<=(u*box)**2 for x,y in group)
                passed&= k*r<=c*len(group)*u
            u*=2
        hits=0
        for p in probes:
            distances=[d2(z,p) for z in group]
            order=sorted(distances)
            for w2 in set(order):
                if w2>r*r:continue
                # A true probe with this radius sees every point in its
                # ball from each member's rounded minimizing probe at a
                # dyadic radius between 4w and 8w.
                u=1
                while u*u<16*w2:u*=2
                need(u<=16*r and u*u<=64*w2,"sample radius")
                group_ids=[j for j,v in enumerate(distances) if v<=w2]
                for j in group_ids:
                    for i in group_ids:
                        x,y=group[i]
                        need(d2((x*box,y*box),selected[j])<=(u*box)**2,"rounded center coverage")
                if passed:
                    need((len(group_ids)*r)**2<=(8*c*len(group))**2*w2,"global packing")
                hits+=1
        return passed,hits
    g=[((2*j+1-n)*den//128,(j%5)*den//4096) for j in range(n)]
    cluster=[(0,0)]*n
    a,b=test(g)
    c,d=test(cluster)
    need(a and not c,"packing discriminator")
    print("Packing accepted dispersed group, rejected repeated cluster.",b+d,"nonempty probe radii checked.")


def shell():
    # Conservative complexity bounds permitting a coarse rejection
    # |f(a)|<1/n. On retained shells require log(B)<=n and |f(a)|>=1/n.
    # Pointwise error after normalization is separately set to n^-16.
    for n in (16,256,10**6,10**24):
        # f'(t) here denotes the derivative of b0(t), not the transform.
        # <= n^2 * (2n endpoints * n^20 / 2), since |sech'|<=1.
        stripped=R(2*n*n**2,n**20)
        mesh=R(4*n**23,n**40)
        sampled=R(4,n**16)
        final_round=R(1,n**13)
        need(stripped+mesh+sampled+final_round<R(1,n**12),"integral guard")
        need(n*R(1,n**12)<R(1,n**2),"primitive error")
    # For rational inputs test exact |f(a)| via ratio, independent of signs.
    for t in range(1,96):
        x=R(t,4)
        f=(x-1)/(x+1)
        for n in range(2,40):
            y=x*x
            threshold=R((n+1)**2,(n-1)**2)
            need((abs(f)>=R(1,n))==(max(y,1/y)>=threshold),"coarse threshold")
            need(2*x/(1+y)==2*(1/x)/(1+1/y),"sech reflection")
    print("Four quadrature guards and 3610 rational normalization/reciprocity comparisons passed.")


def coloring():
    # Derandomize three overlapping demands in the exact rational model.
    n=240
    p=[R(1,3),R(1,3),R(1,3)]
    sets=[(frozenset(range(n)),0,52),(frozenset(range(0,n,2)),1,23),
          (frozenset(range(25,180)),2,29),(frozenset(range(100,n)),1,29)]
    table={}
    def tail(r,k):
        if k<=0:return 0
        if k>r:return 1
        if (r,k) not in table:
            table[r,k]=R(sum(comb(r,j)*2**(r-j) for j in range(k)),3**r)
        return table[r,k]
    def E(prefix):
        return sum(tail(sum(i>=len(prefix) for i in members),
                        quota-sum(i<len(prefix) and prefix[i]==col for i in members))
                   for members,col,quota in sets)
    pref=[]
    need(E(pref)<1,"union bound")
    for _ in range(n):
        scores=[E(pref+[j]) for j in range(3)]
        need(sum(a*b for a,b in zip(p,scores))==E(pref),"conditional averages")
        pref.append(scores.index(min(scores)))
        need(E(pref)<1,"greedy choice")
    need(E(pref)==0,"simultaneous demands")
    print("Conditional expectations on",n,"occurrences, simultaneous overlapping quotas verified.")

if __name__=="__main__":
    equation()
    packing()
    shell()
    coloring()
