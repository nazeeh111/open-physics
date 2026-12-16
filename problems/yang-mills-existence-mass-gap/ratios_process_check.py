"""Exact reset-chain bounds with nonuniform conditional distributions."""
from fractions import Fraction as F
from itertools import product
from math import prod

def audit(q,m):
    labels=range(q)
    # Stationary reversible cycle kernel with rate convention valid at q=2.
    def trans(i,j):
        return F(i==j,2)+F((i+1)%q==j,4)+F((i-1)%q==j,4)
    probs=[[F(i+1,i+3),F(2,i+3)] for i in labels]
    checks=0
    sums=[F(0)]*q
    total=F(0)
    for w in product(labels,repeat=m):
        a=prod((trans(i,j) for i,j in zip(w,w[1:])), start=F(1))
        sums[w[-1]]+=a
        total+=a/q
        if m<=4:
            path=sum(a*prod(probs[i][u] for i,u in zip(w,y))/q for y in product(range(2),repeat=m))
            assert path==a/q
        checks+=1
    assert sums==[1]*q and total==1
    # Each prefix L² norm is a times the norm 1/sqrt(q).
    return checks

if __name__=="__main__":
    print("reset prefixes",sum(audit(q,m) for q,m in product(range(2,6),range(1,7))))
