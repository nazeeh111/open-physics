"""Exact controls for biased independent choices with shared output errors."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

def h(rows,keys):
    counts=defaultdict(int)
    for row,n in rows: counts[tuple(row[k] for k in keys)]+=n
    total=sum(counts.values())
    d=1
    for n in counts.values(): d*=n**n
    return F(total**total,d)

def mi(rows,X,Y): return h(rows,X)*h(rows,Y)/h(rows,X+Y)

tests=strict=0
for k in (2,3):
    X=list(range(k))
    Y=list(range(k,2*k))
    for biases in product((1,2,3),repeat=k):
        for noise in (1,2,3):
            rows=[]
            for x in product((0,1),repeat=k):
                for z in (0,1):
                    n=noise if z else 4-noise
                    for i,bit in enumerate(x):
                        n*=biases[i] if bit else 4-biases[i]
                    rows.append((x+tuple(bit^z for bit in x),n))
            joint=mi(rows,X,Y)
            individual=F(1)
            for i in X: individual*=mi(rows,[i],[i+k])
            assert joint>=individual
            strict+=joint>individual
            N=sum(n for row,n in rows)
            # H=sum_i (i+1)|1><1|_i, rho0 supported on the common
            # classical error. Local flips have additive mean energy.
            exact=F(sum(n*sum((i+1)*row[i+k] for i in X) for row,n in rows),N)
            formula=sum(F((i+1)*noise,4) + F((i+1)*biases[i]*(4-2*noise),16) for i in X)
            assert exact==formula
            tests+=1
# Reusing one input bit twice violates the lower bound even for noiseless sites.
bad=[((0,0,0,0),1),((1,1,1,1),1)]
assert mi(bad,[0,1],[2,3])<mi(bad,[0],[2])*mi(bad,[1],[3])
# A joint interaction can double-count the energy increments.
xor=lambda x,y:x^y
assert xor(1,0)+xor(0,1)-2*xor(0,0)!=xor(1,1)-xor(0,0)
print(tests,strict)
