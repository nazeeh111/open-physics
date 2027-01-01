"""Exact short Taylor tests of the central-configuration criterion.

Only the combined constants G/r(0)^3 need be rational. The series below
use the binomial recursion for (1+x)^(-3/2) and direct barycentric inertia.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial

def minus(x,y):
    return tuple(a-b for a,b in zip(x,y))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def inertia(x,m):
    return sum(w*dot(p,p) for w,p in zip(m,x))

def center(x,m):
    c=tuple(Q(sum(w*p[j] for w,p in zip(m,x)),sum(m)) for j in range(3))
    return [minus(p,c) for p in x]

def jets(m,q,v,f):
    """f[i,j] = G/r_ij(0)^3. Return derivatives of I through order six."""
    N=len(m)
    z=[q,v]
    for d in range(5):
        a=[[Q(0) for _ in range(3)] for _ in m]
        for (i,j),g in f.items():
            diff=[minus(row[i],row[j]) for row in z]
            s=[sum(dot(diff[k],diff[l-k]) for k in range(l+1)) for l in range(d+1)]
            y=[Q(1)]
            for k in range(1,d+1):
                y.append(-sum((2*k+h)*s[h]*y[k-h] for h in range(1,k+1))/(2*k*s[0]))
            for h in range(3):
                F=g*sum(diff[k][h]*y[d-k] for k in range(d+1))
                a[i][h]-=m[j]*F
                a[j][h]+=m[i]*F
        z.append([tuple(t/((d+2)*(d+1)) for t in row) for row in a])
    return [factorial(d)*sum(m[i]*dot(z[k][i],z[d-k][i])
            for k in range(d+1) for i in range(N)) for d in range(7)]

def simplex(m,points,name,T):
    q=center(points,m)
    v=[T(x,y,z) for x,y,z in q]
    lam=inertia(v,m)/inertia(q,m)
    f={e:lam/sum(m) for e in combinations(range(len(m)),2)}
    s={e:minus(q[e[0]],q[e[1]]) for e in f}
    assert len({dot(x,x) for x in s.values()})==1 and lam>0
    t={e:minus(v[e[0]],v[e[1]]) for e in f}
    a={e:m[e[0]]*m[e[1]]*g/dot(s[e],s[e]) for e,g in f.items()}
    obs=jets(m,q,v,f)
    assert obs[2]==0
    assert obs[4]==6*sum(a[e]*dot(s[e],t[e])**2 for e in f)
    if name=="stretch":
        assert obs[4]>0
    else:
        assert obs[1:6]==[0]*5
        assert obs[6]==18*sum(a[e]*(dot(t[e],t[e])-lam*dot(s[e],s[e]))**2 for e in f)
        assert (obs[6]>0)==(name=="tilt")
    print(len(m),name,"I^(4)",obs[4],"I^(6)",obs[6])

def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    tet=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
    for m in [[1,1,1,1],[1,2,4,8],[2,5,7,11]]:
        simplex(m,tet,"stretch",lambda x,y,z:(x,y,z))
        simplex(m,tet,"tilt",lambda x,y,z:(-y,x,0))
    simplex([1,3,2],tet[:3],"spin",lambda x,y,z:(-y-z,x+z,x-y))
    m=[1,1,1]
    q=center([(-1,0,0),(0,0,0),(1,0,0)],m)
    v=center([(0,1,0),(0,-2,0),(0,1,0)],m)
    f={(0,1):Q(12,5),(0,2):Q(3,10),(1,2):Q(12,5)}
    obs=jets(m,q,v,f)
    assert obs[1:4]==[0]*3 and obs[4]==2*(3-Q(36,5))*6
    print("3 transverse higher mode I^(4)",obs[4])
    print("PASS eight exact central data sets")

if __name__=="__main__":
    main()
