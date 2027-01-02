"""Rational checks of the sorted sums, reciprocal data and endpoint proof."""
from fractions import Fraction as F
from itertools import product
from random import Random


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def sorting():
    checked=0
    for d in range(2, 10):
        for q in range(1, 6):
            n=d*q
            # Every sorted {−1,0,1} input. Avoid enumerating tied row choices.
            for b in range(n+1):
                for a in range(n+1-b):
                    vals=[1]*a+[0]*(n-a-b)+[-1]*b
                    sums=[0]*d
                    for row in range(q):
                        for i,x in zip(sorted(range(d),key=sums.__getitem__),
                                       vals[row*d:(row+1)*d]):
                            sums[i]+=x
                    sums=sorted(sums)
                    total=a-b
                    energy=n*(a+b)-total*total
                    # Extremes suffice for every subset of this size.
                    for p in range(1,d//2+1):
                        for sel in (sums[:p],sums[-p:]):
                            t=d*sum(sel)-p*total
                            need((n-p)*t*t<=p*(d-p)**2*energy,(d,q,p,a,b,sel))
                            checked+=1
    print(checked,'centered extreme subset bounds on every sorted ternary input, d=2..9, q=1..5')


def reciprocal():
    checked=0
    for r in (32,64,128,1024,65536):
        L=F(1,r)
        for j in (6,10,15,30,72,144,512):
            y=L/(2**j)
            for C in (2,3,4,5,7,100,1000):
                x=C*y*y/L
                s=x*x+y*y
                re=(2+x+x/s)*L/4
                im=(y-y/s)*L/4
                norm=re*re+im*im
                if re<F(1,2):
                    continue
                a=re/norm
                c=1/norm
                need(s<=F(1,64) and c<=2*a,('eligibility',r,j,C))
                need(x+s<=L*a/4+2*L**2*c,('symmetry',r,j,C))
                if j>=144:
                    need(s>2**200*(L*a)**2, ('unsymmetrized scale',r,j,C))
                checked+=1
    print(checked, 'conjugate pair bounds. Last scales have |omega|/(L a) > 2^100.')


def local():
    rng=Random(37291)
    checked=0
    for _ in range(2500):
        s=F(rng.randint(5,200),10)
        y=F(rng.randint(-20,20),10)*(2**rng.randrange(151))
        if s==1 and y==0:
            continue
        c=1/(s*s+y*y)
        a=s*c
        E=1/(1-2*a+c)
        h=1-1/E
        need(c<=2*a<=4 and E>=1,'scores')
        t=F(rng.randrange(301),900)
        f=(s-t)/((s-t)**2+y*y)
        need(a/3<=f<=9*a,'derivative')
        t=F(rng.randint(100,300),300)
        norm=((s-t)**2+y*y)/((1-s)**2+y*y)
        need(norm==(1-t)*E+t-t*(1-t)*E*c,'interpolation')
        need(norm/E<=1-t*h,'loss')
        checked+=1
    print(checked,'complex backgrounds with test scales through 2^150')


def diameter():
    checked=0
    for x in (F(i,4) for i in range(-4,5)):
        for a,b in product(range(-4,5),repeat=2):
            s=(1-x*F(a,120))**2+(x*F(b,120))**2
            need(F(19,20)**2<=s<=F(21,20)**2,'Möbius denominator')
            checked+=1
    print(checked,'Möbius denominator checks on the expanded reciprocal chart')
    # For 0<r<=2^-16, r log(1/(256r)) is increasing.
    need(F(8,65536)<F(1,136),'endpoint existence')
    need(F(1,12)-F(1,1012)>=F(1,16),'absorption')
    need(2*14*3==84,'right deficit')


if __name__=="__main__":
    sorting()
    reciprocal()
    local()
    diameter()
