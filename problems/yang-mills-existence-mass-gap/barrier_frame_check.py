"""Exact lattice frame changes, denominator clearing and index-angle controls."""
from fractions import Fraction as Q
from math import factorial,lcm


def rotation(t,b,L,e,k):
    # Coordinates are a rational pair in frame 0, a rational pair divided
    # by sqrt(2) in frame 1. The opposite frame uses the other convention.
    g = Q(1,1+e)
    a,x = g*(t+b), g*(t-b)
    n = k*L/(t+b)
    out = n*x+k*g*L
    assert n.denominator==1 and n*a==k*g*L
    assert a*out/(2-e)==k*t*L/(1+e)
    assert out==2*g*k*L*t/(t+b)
    assert (out/(x or a)).denominator==1
    assert (a+x)/(2-e)==t and (a-x)/(2-e)==b
    return a,x,out


def decks():
    tests=extra=swap=zero=0
    for e in (0,1):
        for u in range(5,42):
            for v in range(0,u+1):
                t,b=Q(u,6),Q(v,6)
                for n in (7,11,31):
                    L=n*(b or t)
                    k0=(L/(t+b)).denominator
                    k=lcm(k0,(2*L*t/((t+b)*((t-b) or (t+b)))).denominator)
                    a,x,out=rotation(t,b,L,e,k)
                    tests+=1
                    extra+=k>k0
                    if not b:
                        assert a==x and out==2*n*a and k==1
                        zero+=1
                    else:
                        assert t*L==b*n*t and (n*t/t).denominator==1
                        swap+=1
    return tests,extra,swap,zero


def levels():
    count=0
    for j in range(2,11):
        h=Q(1,factorial(j)**2+17)
        d=factorial(j)
        assert d**2*h<=1 and factorial(j+1)**2*h>1
        q=4*h*d*int(1/(4*h*d))
        assert 0 <= 1-q < 4*h*d
        for den in range(1,j+1):
            for u in range(1,5):
                t=Q(u,den)
                for e in (0,1):
                    assert (q*t/(4*h)).denominator==1
                    # Half-coordinates in the rotation back from frame 1
                    # require an additional 2 in the eventual denominator.
                    if d%(2*den)==0:
                        assert (q*t/(4*h*(1+e))).denominator==1
                        count+=1
    return count


def contacts():
    c=(17835,5548,2068,1172,604,387,210,135,67,40,14,7)
    assert 1-Q(2,10**6)*sum(c)==Q(943826,10**6)
    assert Q(51**2,51**2+49**2)==Q(2601,5002)
    assert Q(50**2,50**2+1)==Q(2500,2501)
    assert (4*Q(85355,100000)-2)**2<2
    n=0
    for u in range(1,251):
        for v in range(u+1):
            t=Q(v,u)
            s=1/(1+t*t)
            if t<Q(1,50) or (1-t)/(1+t)>Q(1,50) and t*t+2*t>1:
                t=(1-t)/(1+t)
                s=1/(1+t*t)
            assert (Q(1,2)<=s<=Q(2601,5002) or Q(85355,100000)<=s<=Q(2500,2501))
            n+=1
    return n


if __name__=="__main__":
    print("frame swaps, extra denominators, axis interchange, zero shift",*decks())
    print("grid tests",levels())
    print("angle folds",contacts())
