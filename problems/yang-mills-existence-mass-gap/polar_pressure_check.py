"""Noncommuting row and pressure controls for the finite thermal comparison."""
from fractions import Fraction as Q
from itertools import product
from math import log, exp


def mul(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]


def powers(H,n):
    L=[[[1,0],[0,1]]]
    for _ in range(n):
        L.append(mul(L[-1],H))
    return L


def trace2(a,b):
    return sum(x*y for r,c in zip(a,zip(*b)) for x,y in zip(r,c))


def rows():
    count=0
    opposite=0
    G=[[8,1],[1,3]]
    for p,s in product(range(8,58,2),(2,4,6)):
        n=2*(p//(2*s))
        if not n or n*s==p:
            continue
        T=powers(G,p)
        for x in (-3,-1,1,3):
            F=[[x*x+1,x],[x,1]]
            assert mul(G,F)!=mul(F,G)
            a=powers(F,n)
            Z=trace2(T[p],a[0])
            v=[Q(trace2(a[j],T[p-j*s]),Z) for j in range(n+1)]
            for j in range(1,n):
                assert v[j]**n<=v[n]**j
                opposite+=v[j]**n<v[n]**j
                count+=1
    assert opposite>0
    print(count,"exact noncommuting power bounds,",opposite,"strict")


def costs():
    cnt=0
    tri=0
    for P,s in product(range(8,100,4),range(2,22,2)):
        n=2*(P//(2*s))
        if n<2: continue
        rho=Q(P,n*s)
        assert 1<=rho<2
        for j in range(1,5):
            K=Q(16,n**4)*Q(n,2)**(j-1)*n*s*(2*s)**(j-1)*P**(4-j)
            assert K == (2*s)**4*rho**(4-j)
            tri+=1
        for v in (Q(1,7),Q(1,3),Q(2,5),Q(1)):
            t=2*s
            a=(Q(1,t)-Q(1,P))/(1/v-Q(1,P))
            assert 0<=a<=v/t
            H=Q(3,10)
            C=Q(27,4)
            short0=H/v+3*a*C
            cube=4*t**4*a*short0
            assert cube<=4*t**3*H+12*t**2*v**2*C
            A=v*t**3*short0/(1-v/t)
            assert A<=4*(t**3*H+v*v*t*t*C)
            cnt+=1
    print(tri,"grid shortening coefficients,",cnt,"pressure and trace costs")


def endpoint():
    tests=0
    for v in (Q(1,2048),Q(1,3072),Q(1,4096),Q(1,8192)):
        assert Q(33,4)*v-Q(1,64)<=-Q(1,128)
        assert 1/(1024*v)>=2
    for v in (1.1,4.25,60):
        for E in ((0,0.03,100),(0,3,30),(0,0,0)):
            phi=lambda t: log(sum(exp(-t*e) for e in E))
            for k in range(1,401):
                a=1/(k+1)
                assert phi(v*(1-a/2)) <=(1-a)*phi(v)+a*phi(v/2)+1e-13
                tests+=1
    print(tests,"convex endpoint bounds")


rows()
costs()
endpoint()
