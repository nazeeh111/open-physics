#!/usr/bin/env python3
"""Exact qubit-qutrit excess certificate via integrated two-measurement bounds."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from math import isqrt
from excess import LOG2, N, UNIT, H_low, g, atanh, center, line, check

S = 10**6  # data scale
B = 10**20  # outward rounding of entropy values and derivatives
TOL = LOG2[0]/200
LEFT, RIGHT = Q(9,25), Q(31,50)
DATA = Path(__file__).with_name('profiles.txt')
CUTS = tuple(Q(j,10) for j in range(10))


def lower(u):
    return (u.numerator*B)//u.denominator


def upper(u):
    return -lower(-u)


def epsilon(b):
    """Round epsilon up in units of 1/S and check the diameter condition."""
    check(0 <= b <= S, 'weight outside [0,1]')
    e = (3*S+b-isqrt(9*S*S-8*b*b)+2)//3
    check(0 <= e <= b and 3*((S-e)**2+b*b)+2*b*(S-e) <= 3*S*S,
          'invalid diameter')
    return e


def read(path=DATA):
    rows = []
    for item in path.read_text().splitlines():
        p,q,w,r,s,u,*coeff = map(int,item.split())
        check(len(coeff) == 18 and min(p,q,r,s)>=0,'row format or sign')
        a,b = tuple(coeff[:9]),tuple(coeff[9:])
        ea,eb = tuple(map(epsilon,a)),tuple(map(epsilon,b))
        rows.append(((p,q,w,a,eb),(r,s,u,b,ea)))
    check(len(rows)>0,'no profiles')
    return rows


@lru_cache(maxsize=None)
def G(t):
    """g(sqrt(t))."""
    return (Q(0),Q(0)) if not t else (LOG2 if t==1 else g(t))


@lru_cache(maxsize=None)
def A(x):
    return atanh(x)


@lru_cache(maxsize=None)
def parts(x):
    """Bounds for the nine adjacent differences of the truncated g functions."""
    check(x>=0,'negative argument')
    lo,hi,sl = [],[],[]
    y0,y1,t0,t1 = Q(0),Q(0),Q(0),Q(0)
    for r in CUTS[1:]:
        h = min(r,x)
        u,v = G(h*h)
        a,b = A(h)
        low,up = u+(x-h)*a, v+(x-h)*b
        lo.append(lower(low-y1))
        hi.append(upper(up-y0))
        sl.append(lower(a-t1))
        y0,y1,t0,t1 = low,up,a,b
    return tuple(lo),tuple(hi),tuple(sl)


def dot(v,w):
    return sum(x*y for x,y in zip(v,w))


def squares(i,j,n,planes):
    """All K planes on a dyadic square of side 1/n."""
    t = Q(i*i+j*j,n*n)
    if t>=1:
        return 0,0
    check(n <= 2**18, ('lower plane failed',i,j,n,planes[0]))
    x,z = Q(i,n), Q(j,n)
    H = H_low(t) if t else 1
    F = S*lower(G(t)[0]-G(x*x)[1]-G(z*z)[1])
    Fx = S*lower(x*H-A(x)[1])
    Fz = S*lower(z*H-A(z)[1])
    px,_,dx = parts(x)
    qz,qt = parts(z)[1],parts(Q(j+1,n))[1]
    remain=[]
    for p,q,w,a,e in planes:
        origin = n*(F+dot(a,px)+B*w)-B*(p*i+q*j)
        dxmin = min(0,Fx+dot(a,dx)-p*B)
        dzmin = min(-n*dot(e,qz),Fz-q*B-n*dot(e,qt))
        if origin+dxmin+dzmin < 0:
            remain.append((p,q,w,a,e))
    if not remain:
        return 1,n
    kids = [squares(2*i+a,2*j+b,2*n,remain) for a in (0,1) for b in (0,1)]
    return sum(k for k,_ in kids),max(h for _,h in kids)


@lru_cache(maxsize=None)
def residual(arg,a,e):
    lo,hi,_ = parts(abs(arg))
    check(all(s>=t for s,t in zip(a,e)),'loss of convexity')
    return Q(sum((s-t)*u for s,t,u in zip(a,e,hi)),S*B)


@lru_cache(maxsize=None)
def corr(m,h,row):
    x,z = m+h,m-h
    (p,q,w,a,eb),(r,s,u,b,ea) = row
    return (Q(w+u,S)-Q(p+s,S)*x-Q(q+r,S)*z+
            residual(x,a,ea)+residual(z,b,eb))/2


@lru_cache(maxsize=None)
def f(m,h):
    check(0<=h<=m and 2*(m*m+h*h)<=1, 'centered difference domain')
    return G(2*(m*m+h*h))[1]-G((m+h)**2)[0]-G((m-h)**2)[0]


def boxes(m0,m1,h0,h1,rows,depth=0):
    if h0>m1 or 2*(m0*m0+h0*h0)>1:
        return 0,0
    check(depth<=16, ('mean coverage failed',m0,m1,h0,h1))
    d = Q(1,2)-m1*m1
    # A common lower displacement. Optionally shrink further near the circle.
    l = min(h0,m0,Q(isqrt((10**14*d.numerator)//d.denominator),10**7))
    a,b = f(m0,l), f(m1,l)
    for row in rows:
        if (a+corr(m0,h0,row)<TOL and b+corr(m1,h0,row)<TOL and
            a+corr(m0,h1,row)<TOL and b+corr(m1,h1,row)<TOL):
            return 1,depth
    # In the possible-excess region H<D at all smaller displacements.
    # Bound the secant at l using the larger center and positive arguments.
    if l>0 and m1+l<1 and 2*(m0*m0+l*l)<1:
        cap = (A(m1+l)[1]-A(m1-l)[0])/(2*l)
        if H_low(2*(m0*m0+l*l)) >= cap:
            return 0,0
    m,h = (m0+m1)/2, (h0+h1)/2
    kids = [boxes(u,v,i,j,rows,depth+1)
            for u,v in ((m0,m),(m,m1)) for i,j in ((h0,h),(h,h1))]
    return sum(k for k,_ in kids),max(h for _,h in kids)


def verify():
    check(2*UNIT*9 < 8*(2*N+1)*3**(2*N+1),'logarithm tail')
    check(center(2*LEFT)[1]<TOL,'left range')
    c,p = line(Q(839,1000),Q(421,1000))
    check(max(center(s)[1]-c-p*s for s in (2*RIGHT,Q(4,3)))<TOL,'right range')
    check(H_low(Q(8,9))>Q(9,5),'last interval')
    rows = read()
    planes = [p for pair in rows for p in pair]
    n,res = squares(0,0,1,planes)
    print(f'{len(planes)} planes certified on {n} terminal squares, smallest side 1/{res}.',flush=True)
    k,h = boxes(LEFT,RIGHT,Q(0),Q(1,2),rows)
    print(f'{k} terminal mean rectangles, maximum depth {h}.')
    print('Every qubit-qutrit excess is less than 1/200 bit.')


if __name__=='__main__':
    verify()
