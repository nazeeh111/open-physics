"""Three-copy bound for the rank of the spin pairings of a qutrit code."""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path

from three import (basis, check, fold, form, indices, objectives, phi, tag,
                   times, unit)


def phase(word):
    x=n=0
    for y in word:
        n+=phi(x,y)
        x^=y
    check(x==0,'phase of a nonscalar')
    return n


def contribution(b):
    # The first error is X on site 0. The shared error is Z on site 2.
    # The second error takes one of three forms, passed in b.
    poly={():1}
    for i in range(7):
        a=int(i==0)
        f=3*int(i==2)
        x=a^b[i]
        local=Counter()
        for y in range(4):
            t=x^y
            n=phi(b[i],a)+phase((y,a,f,t,b[i],f))-phi(x,y)+2*int(t!=0)
            check(n%2==0,'imaginary multiplier')
            local[(tag(x,y),)]+=(-1)**((n//2)%2)
        poly=times(poly,local)
    return fold(poly)


def gamma():
    cases=[(378,(1,0)),(756,(2,0)),(5670,(0,1))]
    out=[0]*len(indices)
    for count,pattern in cases:
        row=contribution(pattern+(0,)*5)
        out=[x+F(9*count*y,128) for x,y in zip(out,row)]
    return out


def rounding():
    # w^2+u^2=1. Bound w on the right and u on the left in each cell.
    from math import isqrt
    b=F(91652,10000)
    a,t,l=F(19,5),F(5,4),F(9,4)
    check(b*b>84 and 14*F(268,1000)**2>1,'rank radicals')
    n=2000
    for j in range(n):
        w=F(j+1,n)
        u=F(isqrt(n*n-j*j)+1,n)
        lhs=2*t/(b*w*(1+w))-a*a/(36*l)*(F(268,1000)*w+u)**2
        check(lhs>=t*t/24,'variance reserve')
    # c lies in [0,1.411]. The radical is bounded at the right endpoint.
    n=10000
    for j in range(14110):
        c=F(j,n)
        power=(20*(j+1)*n)//21
        f=(1+F(isqrt(power)+1,n))/(1+c/9)
        check(f<=F(19,10) and F(3,2)*(1-c/2)*max(0,f-F(43,32))<=F(5,8)*c,
              'profile')
    check(F(19,10)*F(63,16)*F(8,36)<=F(17,10),'first moment cost')


def objective():
    q=objectives()
    out=[]
    a,t,l=F(19,5),F(5,4),F(9,4)
    b=F(91652,10000)
    for i,g in enumerate(gamma()):
        x,y,h,s=(q[name][i] for name in ('a','b','s','t'))
        one=int(i==unit)
        c=2*(x+y)
        N=36*one+12*y-18*h
        e=12*x+F(3,16)*s
        U=F(43,32)*6*(s+h)+F(39,4)*F(19,10)*h+F(5,8)*c+F(17,10)*x+F(11,5)*e
        base=(42/a+a+(3/a+a/14)**2*F(14,3)/(4*l))*one
        result=(base+l*c+4*h+(t*t*g-2*t*N+6*(2*t+t*t)*s+t*t*e)/a
                +2*t*b/36*(F(2,3)*U+F(9,64)*h)-2*t*N/b)
        out.append(result)
    return out


def verify(data):
    rounding()
    row=objective()
    for (sector,r,k),vec,t in data['terms']:
        scale=F(t)
        check(scale>0,'spin rank multiplier')
        v=form(sector,r,k,vec)
        row=[x+scale*y for x,y in zip(row,v)]
    piv=basis()
    for i in sorted(piv,reverse=True):
        t=row[i]/piv[i][i]
        row=[x-t*y for x,y in zip(row,piv[i])]
    check(all(x==0 for i,x in enumerate(row) if i!=unit),'spin rank cancellation')
    bound=row[unit]
    check(bound==F(data['bound']) and bound<F(-11,1000),'spin rank sign')
    check(len(data['terms'])==18,'spin rank count')
    pure=[]
    for r,m,b in ((15,44,F(7,10)),(16,48,F(4,5)),(17,50,F(10,11))):
        x=F(1296,m)
        pure.append((1-b)*(F(648,r)-x)-(1/b-1)*(36-x))
    check(pure==[F(2538,1925),F(9,20),F(2358,23375)],'pure spin ranks')
    check(pure[0]>F(3,2)*(1-3*F(49839,10**6)) and
          pure[1]>=F(3,2)*(1-3*F(7,30)) and
          pure[2]>=F(3,2)*(1-3*F(14,45)),'pure thresholds')
    print(len(piv),'pivots,',len(data['terms']),'positive tests')
    print('Upper bound in billionths, rounded up',-((-bound*10**9)//1))
    print('Pure lower bounds on six times the first shadow sum',*pure)
    return bound


def main():
    verify(json.loads(Path(__file__).with_name('spinrank.json').read_text()))


if __name__=='__main__':
    main()
