"""Diagnostics on finite arithmetic from §§5-7 of the paper.
These tests use synthetic residues, not polynomial samples. No floating
point result or assertion hidden under -O is used to pass a check.
"""
from fractions import Fraction as Q
from collections import defaultdict
from math import ceil
from random import Random
from itertools import accumulate

def require(p):
    if not p:
        raise ArithmeticError("failed diagnostic")

def gap_choices():
    random = Random(170)
    n_gaps = 0
    n_nodes = 0
    for _ in range(40):
        sums = defaultdict(Q)
        # A sequence of disjoint branch lists at one generation.
        for _ in range(36):
            n = random.randrange(3,30)
            parity = [random.randrange(2) for _ in range(n)]
            loads = [Q(random.randrange(-120,120), random.randrange(2,17)) for _ in range(n)]
            raw = sum(parity) - sum(loads)
            e = raw % 2 + 2*random.randrange(-3,3)
            require(abs(e)<=6)
            E = [Q(0)]
            gaps = []
            for j in range(1,n):
                residue = (sum(parity[:j])-sum(loads[:j])-j*e/n)%2
                h = Q(1,2**random.randrange(1,12))
                w = h*(1+Q(random.randrange(32),32))
                y = residue-2 if sums[h]>0 else residue
                require(y*sums[h]<=0 and abs(y)<=2)
                sums[h] += y*w
                require(abs(sums[h])<=4*h)
                E.append(y)
                gaps.append(w)
                n_gaps += 1
            E.append(Q(0))
            children = [e/n+E[j+1]-E[j] for j in range(n)]
            require(sum(children)==e and max(map(abs,children))<=6)
            for r,t,m in zip(children,parity,loads):
                require((r+m-t)%2==0)
            x = [Q(0),*accumulate(gaps)]
            c = sum(x)/n
            for a in [1,2,3]:
                lhs = sum(m*u**a for m,u in zip(children,x))-e*c**a
                rhs = e*(sum(u**a for u in x)/n-c**a)
                rhs += sum(E[j]*(x[j-1]**a-x[j]**a) for j in range(1,n))
                require(lhs==rhs)
            n_nodes+=1
    print("Residues, running primitives, cubic telescoping",n_nodes,"lists",n_gaps,"gaps")

def moment_pairs():
    rng=Random(27)
    p = Q(1,2**14)
    q = p/2**7
    s,t = Q(-1,2),Q(1,2)
    total=Q()
    for _ in range(512):
        m1 = p*Q(rng.randrange(-4096,4097),256)
        m2 = p*Q(rng.randrange(-4096,4097),256)
        sign = 1 if total<=0 else -1
        r=(-m1+sign*16*q)/2
        d1=(-m2/4-t*r)/(s-t)
        d2=r-d1
        steps = [round(d/q) for d in (d1,d2)]
        require(max(abs(k*q) for k in steps)<=10*p)
        for pos,k in zip((s,t),steps):
            if k==0:continue
            # Fine positions on a q-lattice plus bounded centroid movement.
            x=pos+q*int(-k//2)+q*Q(rng.randrange(-4,5),100)
            y=pos+q*(int(-k//2)+k)+q*Q(rng.randrange(-4,5),100)
            require(max(abs(x-pos),abs(y-pos))<12*p)
            m1+=2*(y-x)
            m2+=2*(y*y-x*x)
        require(0<sign*m1<=20*q and abs(m2)<=8*q)
        total+=m1
        require(abs(total)<=20*q)
    print("Fine-grid moment corrections and prefix control",512,"cases")

def lengths():
    # All depths below are integer binary logarithms. Bounds are rounded
    # inward to allow the nonintegral value of log_2 100.
    b=10000
    L=2_000_000
    top=b*L
    ratio=top//100
    count=0
    for width in (top,top+ratio):
        x0 = width+4*b+7
        for c in (1, b-1, b, b+1, 20*b, 400*b, 1024*b):
            J = (c+b-1)//b
            guard=4*c.bit_length()+1
            for j in sorted({0,1,J//2,J}):
                if j>J:continue
                maximum=x0+j*b-1
                for D in [top//2-5, top-b//100, x0-1, (x0+maximum)//2,maximum]:
                    if D>maximum:continue
                    spans=[(7,min(D-7,top-b//100))]
                    for i in range(j):
                        x=x0+i*b
                        spans.append((x+7,min(D-7,x+b-2*b//100-1,x0+c-guard)))
                    spans=[(x,y) for x,y in spans if x<=y]
                    require(all(y<u for (x,y),(u,v) in zip(spans,spans[1:])))
                    require(2*sum(y-x+1 for x,y in spans)>=D)
                    count+=1
    print("Conservative dyadic length counts",count,"cases")

def envelopes():
    e=Q(1,1000)
    for a in (Q(1,2**20),Q(1,2**80),Q(1,2**512)):
        tol=a/100
        cap=1+tol
        require(Q(1,2)+e+tol<1-5*a)
        require((5*a+2*tol)/(1-e)<6*a)
        require(2*(5*a+2*tol)<11*a)
        require(2*(1-5*a-6*e*a)>2*cap-16*a+tol)
        u=1-3*a/2
        lower0=u-6*e*a-cap-tol
        require(lower0-Q(1,2)-e>=-1-17*a/10)
        require(lower0-cap-12*e*a>=-1-17*a/10)
        require((1-5*a+tol)+(1+17*a/10)+tol<=2-29*a/10)
    print("Shallow and deep envelope margins",3,"scales")

if __name__=="__main__":
    gap_choices()
    moment_pairs()
    lengths()
    envelopes()
