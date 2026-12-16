"""Fourier and terminal kinetic controls for the triple comparison."""
from cmath import exp
from itertools import product
from math import cos,sin,sqrt,pi
from random import Random


def add(x,y,z=1):
    return [a+z*b for a,b in zip(x,y)]


def diff(x,y):
    return add(x,y,-1)


def scale(x,z):
    return [z*a for a in x]


def norm2(x):
    return sum(abs(a)**2 for a in x)


def rot(a,t):
    ang = 2*pi*t/3
    b,c=(1-cos(ang))/3,sin(ang)/sqrt(3)
    x,y,z=a
    return [cos(ang)*x+b*(x+y+z)+c*(z-y),
            cos(ang)*y+b*(x+y+z)+c*(x-z),
            cos(ang)*z+b*(x+y+z)+c*(y-x)]


def test(n,x,y,chi):
    wrong=0
    u = diff(y,x)
    for sign in (-1,1):
        angle = sign*(1-chi)
        q = rot(x,angle)
        p = rot(x,angle*(1-1/n))
        target = add(rot(y,sign),diff(q,rot(x,sign)))
        exact = add(rot(u,sign),diff(q,p))
        assert norm2(diff(diff(target,p),exact))<1e-25
        assert norm2(diff(q,p)) <= 5*norm2(x)*((1-chi)/n)**2+1e-14
        wrong += norm2(diff(diff(rot(y,sign),p),exact))>1e-15
    # Independent of the terminal issue, the mean of signed first-order
    # increments of a rotation is second order at every interior step.
    avg = scale(add(rot(x,(1-chi)/n),rot(x,-(1-chi)/n)),.5)
    assert norm2(diff(avg,x)) <= 5*norm2(x)*((1-chi)/n)**4+1e-13
    return wrong


def modes():
    count=wrong=0
    for h in (5,8,13,17):
        for freq in product(range(-((h-1)//2),h//2+1),repeat=3):
            if not any(freq):
                continue
            k = [2*pi*z/h for z in freq]
            d = [1-exp(1j*t) for t in k]
            lam = norm2(d)
            a = [exp(1j*(k[i]+k[(i+1)%3]))+i for i in range(3)]
            v = sum(t.conjugate()*z for t,z in zip(d,a))/lam
            projected = diff(a,scale(d,v))
            curl = [d[i]*a[j]-d[j]*a[i] for i,j in ((0,1),(0,2),(1,2))]
            assert abs(lam*norm2(projected)-norm2(curl))<1e-11
            for s in (1,2,4,8,16):
                z=[sum(exp(1j*r*t) for r in range(s)) for t in k]
                if max(abs(t) for t in k)<=2/s or s==1:
                    assert min(abs(t) for t in z)>=.8*s
                    count+=1
                else:
                    wrong+=min(abs(t) for t in z)<.8*s
    return count,wrong


if __name__=='__main__':
    rng = Random(10013)
    vec = lambda:[rng.random()+1j*rng.random() for _ in range(3)]
    cases = miss = 0
    for n,theta,_ in product((4,8,16,32),range(5),range(24)):
        miss += test(n,vec(),vec(),theta/4)
        cases += 2
    print(cases,'endpoint identities,',miss,'omitted terminal corrections detected')
    n,m=modes()
    print(n,'admissible directional multipliers,',m,'unrestricted-frequency failures')
