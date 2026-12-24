"""Finite algebra controls for the scalar disk proof. This is not the domain check."""
from fractions import Fraction as F
from math import comb
from itertools import product

C = F(79,100)


def require(t, tag):
    if not t:
        raise ArithmeticError(tag)


def divided(n, nodes):
    """The divided difference of z^n by symmetric polynomials, also at repeated nodes."""
    if n < len(nodes)-1:
        return F(0)
    k = n-len(nodes)+1
    if len(nodes)==1:
        return nodes[0]**k
    if len(nodes)==2:
        x,y = nodes
        return sum(x**i * y**(k-i) for i in range(k+1))
    x,y,z = nodes
    return sum(x**i*y**j*z**(k-i-j) for i in range(k+1) for j in range(k-i+1))


def direct(j, s, t, ds, dt, u, v):
    # k, D and W obtained by the original binomial expansion.
    return sum(F(comb(j+1,l+1), j+1) * (1-C if l==0 else 1)
               * (l+1)**ds * (j-l)**dt * divided(l+u,s) * divided(j-1-l+v,t)
               for l in range(j)) / (2*j+1)


def check(s,w,t,r,n):
    a = b = w0 = wt = 1
    poly = 2
    d = fd = 0
    g = 1
    b1 = d1 = hd = g1 = 0
    for j in range(1,n+1):
        den = F(1,2*j+1)
        require(direct(j,[s],[t],0,0,0,0) == den*(F(poly,j+1)-C*t**(j-1)), "k")
        require(direct(j,[s],[t],1,0,0,0) == den*(b-C*t**(j-1)), "D")
        require(direct(j,[w],[t],0,1,0,0) == den*(w0-C*j*t**(j-1)), "W")
        require(direct(j,[w,s],[t],0,1,0,0) == den*d, "horizontal W")
        require(direct(j,[w,s,s],[t],0,0,1,0) == den*F(fd,j+1), "second difference of s k")
        require(direct(j,[w],[r],0,1,0,0) == den*(wt-C*j*r**(j-1)), "vertical W")
        require(direct(j,[w],[r,t],0,1,0,0) == den*(d1-C*j*b1), "vertical W difference")
        require(direct(j,[w],[r,t,t],0,0,0,1) == den*(F(hd,j+1)-C*g1), "second difference of t k")
        fd = (w+t)*fd+(j+1)*b+g
        g = w*g+(j+1)*s**j
        d = (w+t)*d+a
        b1 = r*b1+t**(j-1)
        g1 = r*g1+j*t**(j-1)
        d1 = (w+r)*d1+w0+b1
        hd = (w+r)*hd+(j+1)*w0+g1
        a = (s+t)*a+t**j
        b = (s+t)*b+s**j
        w0 = (w+t)*w0+t**j
        wt = (w+r)*wt+r**j
        poly = (s+t)*poly+s**j+t**j


def main():
    count = 0
    for s,t in product((F(0),F(1,4)), (F(0),F(7,25))):
        for w,r in product((s,F(9,16)),(t,F(0),F(1,9))):
            check(s,w,t,r,10)
            count += 1
    print(count, "tests of eight series identities including axes and repeated arguments")


if __name__=="__main__":
    main()
