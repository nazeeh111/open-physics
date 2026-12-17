"""Controls for Wilson transfer levels near the light cone.
Exact arithmetic for polynomial tests. Floating-point checks for Fourier
normalization and radial geometry. No simulation or continuum fit.
"""
from fractions import Fraction as F
from itertools import product
from math import sin, cos, pi, exp, asinh, sinh, sqrt, hypot
from cmath import exp as cexp


def add(a,b):
    r=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a): r[i]+=x
    for i,x in enumerate(b): r[i]+=x
    return r


def mul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]+=x*y
    return r


def ev(a,x):
    z=F(0)
    for c in reversed(a): z=x*z+c
    return z


def integral(a):
    return sum(x/F(j+1) for j,x in enumerate(a))


def fejer_test():
    # Construct H_N(theta-t)^5+H_N(theta+t)^5 exactly as a Chebyshev sum.
    tests=0
    detected=0
    for N in (4,6,8):
        h=[F(N-abs(j),N*N) for j in range(1-N,N)]
        power=[F(1)]
        for _ in range(5): power=mul(power,h)
        d=5*(N-1)
        assert sum(power)==1 and power==power[::-1]
        T=[[F(1)], [F(-1),F(2)]]
        for j in range(2,d+1):
            T.append(add(mul([-2,4],T[-1]),mul([-1],T[-2])))
        for u in (F(1,4),F(1,2),F(3,4)):
            poly=[2*power[d]]
            for j in range(1,d+1):
                poly=add(poly,mul([4*power[d+j]*ev(T[j],u)],T[j]))
            J=mul(poly,poly)
            length=F(1,5)
            weight=add([F(1)],mul([-1/(length**2)],mul([-u,1],[-u,1])))
            Q=mul(weight,J)
            assert len(J)-1==10*(N-1)
            assert sum(map(abs,J))<=4*7**(10*(N-1))
            assert 0<integral(Q)<=8*length
            for k in range(-40,81):
                x=F(k,40)
                val=ev(J,x)
                assert val>=0
                if abs(x-u)>=length:
                    assert ev(Q,x)<=0
                if 0<=x<=1:
                    assert val<=4
                if x>1 and ev(poly,x)<0: detected+=1
                tests+=1
    assert detected>0
    print(f"{tests} rational kernel samples, {detected} failures of unsquared sign at x>1")


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def mat(A,x):
    return [dot(r,x) for r in A]


def invert(A):
    n=len(A)
    z=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        v=z[i][i]
        assert v>0
        z[i]=[x/v for x in z[i]]
        for j in range(n):
            if j!=i:
                w=z[j][i]
                z[j]=[x-w*y for x,y in zip(z[j],z[i])]
    return [r[n:] for r in z]


def pos(A):
    B=[r[:] for r in A]
    n=len(B)
    for i in range(n):
        v=B[i][i]
        if v<=0: return False
        for j in range(i+1,n):
            a=B[j][i]/v
            for k in range(i+1,n): B[j][k]-=a*B[i][k]
    return True


def exact_quadrature():
    count=0
    for n in range(1,13):
        H=[[F(1,i+j+1) for j in range(n)] for i in range(n)]
        X=[[F(1,i+j+2) for j in range(n)] for i in range(n)]
        Hinv=invert(H)
        assert pos(X)
        for c in (F(1,4),F(4)):
            gap=[[(1-c/(n*n))*a-b for a,b in zip(row,col)] for row,col in zip(H,X)]
            assert pos(gap)==(c<1)
        v=[F(j==0) for j in range(n)]
        for k in range(2*n):
            assert dot(H[0],v)==F(1,k+1)
            count+=1
            v=mat(Hinv,mat(X,v))
        assert dot(H[0],v)!=F(1,2*n+1)
    print(f"{count} exact quadrature moments and 12 next-degree failures")

def fourier_convolution():
    # Finite torus check of the Fourier normalization and higher powers.
    n=4
    pts=list(product(range(n),repeat=3))
    volume=len(pts)
    A={}
    lag=.25
    for k in pts:
        v=[4*sin(pi*j/n)**2 for j in k]
        om=2*asinh(sqrt(sum(v))/2)
        A[k]=((v[0]+v[1])/(2*sinh(om))*exp(-lag*om)) if om else 0.
    def inverse(data,x):
        return sum(c*cexp(2j*pi*dot(k,x)/n) for k,c in data.items())/volume
    def direct(data,k):
        return sum(c*cexp(-2j*pi*dot(k,x)/n) for x,c in data.items())
    K={x:inverse(A,x) for x in pts}
    assert max(abs(v.imag) for v in K.values())<1e-13
    def conv(C,A):
        return {k:sum(C[r]*A[tuple((x-y)%n for x,y in zip(k,r))]
                          for r in pts)/volume for k in pts}
    out=A.copy()
    result={p:0. for p in pts}
    err=0.
    for i in range(1,21):
        out=conv(out,A)
        order=i+1
        if order%2: continue
        # d=2 gives 1/(2.25-k^2) for the joint moment.
        term={x:y**order for x,y in K.items()}
        for p in pts:
            err=max(err,abs(out[p]-direct(term,p)))
            result[p]+=out[p]/(2.25**(1+order//2))
        if order==2: pair=result.copy()
    exact={x:1/(2.25-y*y)-1/2.25 for x,y in K.items()}
    gap=max(abs(result[p]-pair[p]) for p in pts)
    err=max(err,max(abs(result[p]-direct(exact,p)) for p in pts))
    assert gap>1e-5 and err<1e-12
    print(f"640 Fourier coefficients checked, max error {err:.4g}, pair omission {gap:.4g}")


def dispersion():
    norm=lambda x: hypot(*x)
    def scale(x,t):
        return [z*t for z in x]
    def addv(x,y):
        return [a+b for a,b in zip(x,y)]
    def energy(L,u):
        return 2*L*asinh(norm([sin(a/(2*L)) for a in u]))
    def gradient(L,u):
        b=norm([sin(a/(2*L)) for a in u])
        return [sin(a/L)/(2*b*sqrt(1+b*b)) for a in u]
    checks=0
    min_slope=1e6
    max_slope=0.
    scales=[]
    for L in (32,64,128):
        for q in ([.6,.8,.5],[1.,-1.,.5],[.8,.5,-.2]):
            e=scale(q,1/norm(q))
            f=scale([q[1],-q[0],0.],1/hypot(*q[:2]))
            g=[e[1]*f[2]-e[2]*f[1],e[2]*f[0]-e[0]*f[2],
               e[0]*f[1]-e[1]*f[0]]
            base=energy(L,q)
            first=(norm(q)**3+sum(x**4 for x in q)/norm(q))/24
            scales.append((norm(q)-base)*L**2/first)
            for d in (.002,.05,.25,1.,2.,4.):
                b=d/L**2
                a=.1*min(1,d)
                for j in range(8):
                    direction=addv(scale(f,cos(pi*j/4)),scale(g,sin(pi*j/4)))
                    def pair(r):
                        u=addv(scale(e,a),scale(direction,r))
                        return u,addv(q,scale(u,-1))
                    def excess(r):
                        return sum(energy(L,x) for x in pair(r))-base
                    lo,hi=0.,a
                    assert excess(lo)<b and excess(hi)>b
                    for _ in range(48):
                        mid=(lo+hi)/2
                        if excess(mid)<b: lo=mid
                        else: hi=mid
                    r=(lo+hi)/2
                    u,v=pair(r)
                    slope=dot(direction,gradient(L,u))-dot(direction,gradient(L,v))
                    ratio=a*slope/r
                    assert 0.5<ratio<3
                    min_slope=min(min_slope,ratio)
                    max_slope=max(max_slope,ratio)
                    checks+=1
    assert all(.998<t<1.002 for t in scales)
    print(f"{checks} radial crossings, scaled slopes {min_slope:.5f}--{max_slope:.5f}")
    print(f"scaled cubic dispersion deficits {min(scales):.7f}--{max(scales):.7f}")


if __name__=="__main__":
    fejer_test()
    exact_quadrature()
    fourier_convolution()
    dispersion()
