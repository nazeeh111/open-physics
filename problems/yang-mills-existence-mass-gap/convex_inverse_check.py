"""Exact checks on fractional recurrence weights and the right harmonic tail."""
from fractions import Fraction as Q


# Local copy for isolated execution. The original helpers are in cubic_action_check.py.
def tr(A):
    return list(zip(*A))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def mv(A,x):
    return [dot(a,x) for a in A]


def mm(A,B):
    return [[dot(a,b) for b in tr(B)] for a in A]


def trial(n,p):
    k=2*p/(n*(1-p*p))
    c=2*p/(32*(1+p*p))
    r=1-k*c
    norm=[r**(n-1-t) for t in range(n)]
    v=norm+[-k*a for a in norm]
    den=dot(v,v)
    pi=[[Q(i==j)-a*b/den for j,b in enumerate(v)] for i,a in enumerate(v)]
    assert not any(mv(pi,v))
    y=[[Q(0)]*(2*n)]
    for j in range(n):
        y.append([r*a+b-k*d for a,b,d in zip(y[-1],pi[j],pi[n+j])])
    assert not any(y[-1])
    z=[[c*a+b for a,b in zip(y[j],pi[n+j])] for j in range(n)]
    B=y[1:-1]+z
    wt=[1+min(t,n-t) for t in list(range(1,n))+list(range(n))]
    R=max(sum(abs(a) for a in row)/w for row,w in zip(B,wt))
    C=max(sum(abs(a) for a in row) for row in tr(B))
    G=mm(B,tr(B))
    for w,row in zip(wt,G):
        assert sum(abs(a) for a in row)/w<=R*C
        assert dot(row,row)/(w*w)<=R*C*max(abs(a) for a in row)/w
    j=[a/den for a in norm]
    yl=[Q(0)]
    for a in j: yl.append(r*yl[-1]+(1+k*k)*a)
    assert yl[0]==0 and yl[-1]==1
    for t in range(n//2+1):
        assert yl[t]<=Q(t,n)
        assert abs(c*yl[t]-k*j[t])<=Q(10*(1+t),n)
    return int(any(z[0]))

if __name__=='__main__':
    tests=[trial(n,p) for n in range(2,9) for p in (Q(0),Q(1,7),Q(1,3),Q(3,5),Q(4,5),Q(5,6))]
    print('weighted column and near-side endpoint comparisons',len(tests))
    print('nonzero first temporal recovery rows',sum(tests))
