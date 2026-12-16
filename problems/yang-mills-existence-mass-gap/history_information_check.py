"""Finite controls for history-information, using exact rational arithmetic."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

def entropy(rows,indices):
    # Exponential of total mass times the entropy of a list.
    table=defaultdict(int)
    for data,n in rows:
        table[tuple(data[i] for i in indices)]+=n
    N=sum(table.values())
    return F(N**N,prod(n**n for n in table.values()))

def info(rows,X,Y,J=()):
    return entropy(rows,X+J)*entropy(rows,Y+J)/(entropy(rows,J)*entropy(rows,X+Y+J))

def regions():
    tested=failures=0
    for b in range(1,136):
        rows=[(x,1+((n+1)**2+3*b*n+b*b)%7) for n,x in enumerate(product((0,1),repeat=4))]
        u,v,j,k=(0,),(1,),(2,),(3,)
        a=info(rows,u,v)
        c=info(rows,j,k)*info(rows,u,v+k,j)*info(rows,v,j,k)
        assert c==info(rows,u+j,v+k) and a<=c
        tested+=1
    # If the coarse record J recovers U and K is independent, omitting
    # the last chain-rule term can declare independent regions incorrectly.
    for k in range(1,12):
        rows=[((u,v,u,q),k+1 if u==v else k) for u,v,q in product((0,1),repeat=3)]
        assert info(rows,(0,),(1,))>1
        assert info(rows,(2,),(3,))*info(rows,(0,),(1,3),(2,))==1
        failures+=1
    return tested,failures

def shell():
    cases=0
    for a,b,c in product((1,2,3,4),repeat=3):
        rows=[]
        for S,u,v,z in product((0,1),repeat=4):
            n=(a if S==u else 5-a)*(b if S==v else 5-b)*(c if S==z else 5-c)
            rows.append(((S,u,v,z,u^v),n))
        assert info(rows,(1,),(2,),(0,3))==1
        assert info(rows,(1,),(2,),(0,4))>1
        # Signed interior/exterior marks. Averaging their separate
        # conditional predictions on the shell preserves the pairing.
        direct=sum((2*x[1]-1)*(2*x[2]-1)*n for x,n in rows)
        predicted=0
        for S in (0,1):
            selected=[(x,n) for x,n in rows if x[0]==S]
            left=sum((2*x[1]-1)*n for x,n in selected)
            right=sum((2*x[2]-1)*n for x,n in selected)
            predicted+=F(left*right,sum(n for x,n in selected))
        assert direct==predicted
        cases+=1
    return cases

def spectra():
    tested=0
    for x,y,R in product((F(1,4),F(2,3),F(9,10)),(F(1,2),F(4,5)),range(1,8)):
        # Normalized independent stationary chains with ±1 marks and
        # one-step eigenvalues x and y. The time t predictor on both
        # endpoints of [−R,R] is determined by the right endpoint.
        M2=(x**(2*R)/(1+x**(2*R))+y**(2*R)/(1+y**(2*R)))
        for t in range(R+2,R+12):
            C=(x**t+y**t)/2
            N2=(x**(2*(t-R))+y**(2*(t-R)))/2
            Cpad=(x**(2*(t-R-1))+y**(2*(t-R-1)))/2
            assert C*C<=M2*N2 and N2<=Cpad
            tested+=1
    return tested

if __name__=="__main__":
    print("Area chain and deletion rejects",regions())
    print("Local shells and cross-reading rejects",shell())
    print("Fixed-boundary spectral tests",spectra())
