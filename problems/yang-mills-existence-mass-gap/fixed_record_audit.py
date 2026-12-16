"""Finite controls of the fixed-level exterior and record estimates."""
from fractions import Fraction as F
from itertools import product
from math import sqrt,exp,log


def reflection():
    runs=0
    for a in (1, F(1,2),F(1,3)):
        for alpha in (1,F(1,2)):
            for T in (10**6,10**12,10**18,10**24):
                d=int(log(T)**(1/alpha)*log(log(T)))+1
                h=int(T**.85)+1
                l=h//(16*d)
                b=-T-d-1
                assert (-T-d)-b==1 and 2*b+3*T-d-b>=1
                dstar=2*b+6*T
                assert 3*T+l*d<=dstar==4*T-2*d-2
                assert l*d+d<h and 3*T-d>=T+d
                assert F(b)/a==int(F(b)/a)
                runs+=1
    return runs


def record():
    n=1000
    count=0
    for observed in (F(1),F(5,3),F(4),F(7)):
        for q in (8,15,39):
            X=[F(1,n) if j<n/(1+observed) else F(1,n**4) for j in range(n)]
            k=max(range(1,n+1),key=lambda j:j**q*X[j-1])
            for i in range(1,k+1):
                assert X[i-1]*i**q<=X[k-1]*k**q
                count+=1
    return count


def maxima():
    points=list(product((-1,1),repeat=5))
    ev=lambda xs: sum(xs,F(0))/len(points)
    for k in (1,2,4,10,30):
        def record(u):
            vals=[F(u[0])]
            for l in range(1,len(u)):
                vals.append(vals[-1]+F((1+u[l-1])*u[l],k*(l+1)))
            return vals
        paths=list(map(record,points))
        energy=ev((v[-1]-v[0])**2 for v in paths)
        assert energy==ev(v[-1]**2 for v in paths)-1
        cost=ev((max(v)-v[0])**2+(min(v)-v[0])**2 for v in paths)
        assert cost<=4*energy
        for v in paths:
            for b in (-1,0,1):
                U=lambda s,x: max(F(0),s*(x-b))**2
                mass=sum(max(U(s,x) for x in v)-min(U(s,x) for x in v)
                         for s in (-1,1))
                p=max(v)-v[0]
                m=v[0]-min(v)
                assert mass<=2*abs(v[0]-b)*(m+p)+p*p+m*m
    for i in range(1,1001):
        L=i/100000
        a=4*sqrt(2)*sqrt(exp(2*L)-1)+4*(exp(2*L)-1)
        assert a<9*sqrt(L)
    return len(points)*5*3


if __name__=="__main__":
    print("reflection",reflection(),"record",record(),"maxima",maxima())
