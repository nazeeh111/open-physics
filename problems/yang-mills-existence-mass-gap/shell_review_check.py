"""Finite checks of the spin-two and dimension estimates in shell-profiles.

Run with python3 -ISB shell_review_check.py. All checks are rational.
The orientation cubature gives every monomial through degree four on
the ordinary two-sphere. The Gram losses use noncommuting decrements.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from collections import defaultdict


def delta(i,j):
    return int(i==j)


def moment(xs,average):
    if not average:
        return int(all(x==3 for x in xs))
    if any(xs.count(i)%2 for i in (1,2,3)):
        return 0
    if not xs:
        return 1
    assert len(xs) in (2,4)
    # Total mass 2/5 on six coordinate axes and 3/5 on eight diagonals.
    return Q(2,15)*int(len(set(xs))==1)+Q(3,5)*Q(1,3)**(len(xs)//2)


def shell(r,c,average):
    assert c*c-r*r==1
    def transverse(i,j):
        # Metric (-,+,+,+). The time component of p is taken positive.
        return [((-1 if i==0 else 1)*delta(i,j),()),
                ((r if i else c)*(r if j else c),tuple(x for x in (i,j) if x))]
    def two(i,j,k,l):
        return sum(a*b*moment(x+y,average)
                   for a,x in transverse(i,j) for b,y in transverse(k,l))
    def p(i,j,k,l):
        return (two(i,k,j,l)+two(i,l,j,k))/2-two(i,j,k,l)/3
    # Three momentum densities and five orthogonal traceless coordinates.
    cols = [{(0,i):1} for i in range(4)]
    cols += [{(1,1):1,(2,2):-1},{(1,1):1,(2,2):1,(3,3):-2}]
    for i,j in ((1,2),(1,3),(2,3)):
        cols.append({(i,j):1,(j,i):1})
    gram = [[sum(a*b*p(i,j,k,l) for (i,j),a in u.items() for (k,l),b in v.items())
             for v in cols] for u in cols]
    if not average:
        # Compute the rank by pivoting. At one direction it is five.
        work = [row[:] for row in gram]
        rank=0
        for j in range(9):
            search=next((i for i in range(rank,9) if work[i][j]),None)
            if search is None:
                continue
            work[rank],work[search]=work[search],work[rank]
            for i in range(rank+1,9):
                scale=work[i][j]/work[rank][j]
                work[i]=[a-scale*b for a,b in zip(work[i],work[rank])]
            rank+=1
        assert rank==5
        lam=r**2*(p(0,1,0,1)+p(0,2,0,2))/c**2
        assert lam==r**4/c**2
        return
    lam=r**4/c**2
    block=[2*r**4/3]+[(5*r**2+2*r**4)/9]*3+[1+2*r**2/3+4*r**4/45]*5
    for i,j in product(range(9),repeat=2):
        assert gram[i][j]==delta(i,j)*block[i]*sum(a*a for a in cols[i].values())
        assert block[i]>=Q(2,3)*lam


def det(m):
    d=len(m)
    if d==0:
        return 1
    return sum((-1)**j*v*det([r[:j]+r[j+1:] for r in m[1:]])
               for j,v in enumerate(m[0]))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def losses():
    # Rank-one decrements leave a different 3-dimensional subspace intact
    # at each step. The matrix determinant lemma gives the remaining ratio.
    d=4
    G=[[Q(i==j) for j in range(d)] for i in range(d)]
    ratios=Q(1)
    for k in range(13):
        v=[(k+i+1)**2%7-3 for i in range(d)]
        u=[dot(row,v) for row in G]
        den=dot(u,v)
        assert den>0
        B=[[G[i][j]-u[i]*u[j]/(4*den) for j in range(d)] for i in range(d)]
        assert det(B)==Q(3,4)*det(G)
        ratios*=Q(3,4)
        assert det(B)==ratios
        assert all(dot(row,v)==Q(3,4)*w for row,w in zip(B,u))
        G=B
    assert all(0<G[i][i]<1 for i in range(d))


if __name__=="__main__":
    for z in (Q(1,1000),Q(1,100),Q(1,8),Q(1,3),Q(1,2),Q(4,5),Q(99,100)):
        r,c = 2*z/(1-z*z),(1+z*z)/(1-z*z)
        for average in (False,True):
            shell(r,c,average)
    losses()
    print("7 shells passed at one orientation and after averaging, 13 exact Gram losses")
