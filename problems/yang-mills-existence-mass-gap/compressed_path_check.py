"""Exact nonstationary additive path controls for the local precision recursion."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

checks=Counter()

def reduce_psd(M):
    # exact elimination, also detecting zero diagonals with nonzero cross terms
    M=[row[:] for row in M]
    n=len(M)
    for i in range(n):
        p=M[i][i]
        if p<0:
            return False
        if p==0:
            if any(M[i][j] for j in range(i+1,n)):
                return False
            continue
        for a in range(i+1,n):
            for b in range(a,n):
                M[a][b]-=M[i][a]*M[i][b]/p
    return True

def check(K,lo,hi):
    states=list(product((0,1),repeat=K+1))
    trans=[(Q(1,j+lo), Q(j+hi-1,j+hi)) for j in range(K)]
    prob=lambda x: Q(1+x[0],3)*prod(trans[j][x[j]] if x[j+1] else 1-trans[j][x[j]] for j in range(K))
    law={x:prob(x) for x in states}
    assert sum(law.values())==1
    mean=[sum(p*x[j] for x,p in law.items()) for j in range(K+1)]
    cov=[[sum(p*(x[i]-mean[i])*(x[j]-mean[j]) for x,p in law.items()) for i in range(K+1)] for j in range(K+1)]
    pair=[{(u,v):sum(p for x,p in law.items() if x[j:j+2]==(u,v))
           for u,v in product((0,1),repeat=2)} for j in range(K)]
    def score(x):
        f=[v-z for v,z in zip(x,mean)]
        f.extend(Q((-1)**(x[j]+x[j+1]),1)/pair[j][x[j:j+2]] for j in range(K))
        return f
    V={x:score(x) for x in states}
    N=2*K+1
    I=range(N)
    B=range(K+1)
    A=range(K)
    gram=[[sum(p*V[x][i]*V[x][j] for x,p in law.items()) for j in I] for i in I]
    for i,j in product(I,repeat=2):
        if i<K+1 and j<K+1:
            assert gram[i][j]==cov[i][j]
        elif i!=j:
            assert gram[i][j]==0
    prec=[[Q(0) for _ in B] for _ in B]
    prec[0][0]=1/cov[0][0]
    for i in A:
        a=cov[i][i+1]/cov[i][i]
        b=cov[i+1][i+1]-a*a*cov[i][i]
        assert b>0
        prec[i][i]+=a*a/b
        prec[i][i+1]=prec[i+1][i]=-a/b
        prec[i+1][i+1]+=1/b
    for i,j in product(B,repeat=2):
        assert sum(prec[i][k]*cov[k][j] for k in B)==(i==j)
    # Flip one coordinate. Centered derivative parts on the two incident
    # terms are orthogonal conditionally on that coordinate.
    energy=[[Q(0) for _ in I] for _ in I]
    for k in B:
        vals={}
        for x in states:
            flip=x[:k]+(1-x[k],)+x[k+1:]
            vals[x]=[a-b for a,b in zip(V[x],V[flip])]
        ind=[k]+[K+1+i for i in A if abs(2*i+1-2*k)==1]
        for i,j in product(ind,repeat=2):
            energy[i][j]+=sum(p*vals[x][i]*vals[x][j] for x,p in law.items())
        if len(ind)>2:
            u,v=ind[1:]
            for a in (0,1):
                mass=sum(p for x,p in law.items() if x[k]==a)
                first=sum(p*vals[x][u] for x,p in law.items() if x[k]==a)
                second=sum(p*vals[x][v] for x,p in law.items() if x[k]==a)
                mixed=sum(p*vals[x][u]*vals[x][v] for x,p in law.items() if x[k]==a)
                assert mixed*mass==first*second
                checks['centered_gradients']+=1
    # Introduce dual node variables. Eliminate (v_i,g_i,h_{i-1,i})
    # in increasing order to realize the prefix recursion.
    order=[]
    for k in B:
        if k:
            order.append(K+k)
        order.extend((k,N+k))
    assert sorted(order)==list(range(N+K+1))
    for c in (Q(1,100),Q(1,2),Q(1),Q(3),Q(5),Q(10),Q(100)):
        full=[[energy[i][j]-c*gram[i][j] for j in I] for i in I]
        yy=[[Q(0) for _ in order] for _ in order]
        for i,j in product(I,repeat=2):
            yy[i][j]=energy[i][j]-(c*gram[i][j] if i>K and j>K else 0)
        for i,j in product(B,repeat=2):
            yy[N+i][N+j]=c*prec[i][j]
            yy[N+i][i]=yy[i][N+i]=-c
        expected=reduce_psd(full)
        assert expected==reduce_psd([[yy[i][j] for j in order] for i in order])
        checks['passing' if expected else 'rejected']+=1
        for i,j in product(B,repeat=2):
            if i!=j:
                yy[N+i][N+j]=0
        if expected!=reduce_psd(yy):
            checks['diagonal_shortcut_fails']+=1

for K in (2,3,4):
    for lo,hi in ((2,3),(5,4),(9,8)):
        check(K,lo,hi)
assert min(checks[key] for key in ('passing','rejected','diagonal_shortcut_fails'))>0
print(dict(checks))
