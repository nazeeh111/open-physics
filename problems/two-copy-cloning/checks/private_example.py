"""A rational one-versus-four example. The two bounds here concern just this example."""
from fractions import Fraction as F
from itertools import product
from math import lcm

def basis():
    M = [[0]*4 for _ in range(4)]
    for (i,j), v in zip(((i,j) for i in range(4) for j in range(i)),
                         (-892,-892,0,-800,473,473),strict=True):
        M[i][j], M[j][i] = v, -v
    # V = (10000 I - M)^(-1) (10000 I + M).
    L = [[F(10000*(i==j)-M[i][j]) for j in range(4)]+
         [F(10000*(i==j)+M[i][j]) for j in range(4)] for i in range(4)]
    for i in range(4):
        L[i] = [x/L[i][i] for x in L[i]]
        for j in range(4):
            if i!=j:
                L[j] = [x-L[j][i]*y for x,y in zip(L[j],L[i],strict=True)]
    V=[r[4:] for r in L]
    assert all(sum(u*v for u,v in zip(V[i],V[j])) == (i==j)
               for i,j in product(range(4),repeat=2))
    return V

def operator(V):
    # Exact entries of the average of the two Bell and two agreement projections
    # in the order referee, left, right. Use the standard basis for the second list.
    def entry(r,a,b,s,c,d):
        score = int(r==a and s==c and b==d)+int(r==b and s==d and a==c)
        score += int(a==c and b==d)
        if r==s:
            score += 4*V[r][a]*V[r][b]*V[r][c]*V[r][d]
        return F(score,16)
    states = list(product(range(4),repeat=3))
    A = [[entry(*x,*y) for y in states] for x in states]
    assert A == list(map(list,zip(*A)))
    assert sum(A[i][i] for i in range(64)) == 7
    return A

def inertia(A,x):
    """Negative pivots of xI-A. The common multiple and divisions are exact."""
    D=lcm(x.denominator,*(a.denominator for r in A for a in r))
    T=[[int((x*(i==j)-a)*D) for j,a in enumerate(r)] for i,r in enumerate(A)]
    prev=1
    neg=0
    for k in range(len(T)):
        p=T[k][k]
        assert p!=0
        neg+=p*prev<0
        for i in range(k+1,len(T)):
            for j in range(i,len(T)):
                t,r=divmod(p*T[i][j]-T[i][k]*T[k][j],prev)
                assert r==0
                T[i][j]=T[j][i]=t
        prev=p
    return neg

if __name__=='__main__':
    V=basis()
    A=operator(V)
    lo,hi=map(F,['0.57380390462','0.57380390463'])
    assert inertia(A,lo)==1 and inertia(A,hi)==0
    I=[[F(i==j) for i in range(4)] for j in range(4)]
    assert inertia(operator(I),lo)==0
    print('Exact score bracket for the chosen basis:',lo,hi)
    print('One eigenvalue above the lower threshold. Identity control below it.')
