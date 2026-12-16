"""Exact non-scalar frame and deck conventions, with quadratic commutator test."""
from fractions import Fraction as Q
from itertools import product

def m(a,b):
    w,x,y,z=a
    t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
def inv(a):
    w,x,y,z=a
    return w,-x,-y,-z
def d2(a,b):
    return sum((x-y)**2 for x,y in zip(a,b))
def grid():
    basis=tuple(tuple(i==j for i in range(4)) for j in range(4))
    total=wrong=twice=0
    for U,x,y,b,frame in product(basis,repeat=5):
        actual=m(m(inv(x),U),y)
        lifted=m(m(inv(x),U),m(y,inv(b)))
        assert d2(actual,b)==d2(lifted,basis[0])
        wrong+=d2(actual,b)!=d2(m(actual,b),basis[0])
        # Change the target frame and the transport simultaneously.
        assert lifted==m(m(inv(x),m(U,inv(frame))),m(frame,m(y,inv(b))))
        twice+=m(frame,m(y,inv(b)))!=m(inv(b),m(frame,y))
        total+=1
    return total,wrong,twice
def pairs():
    for k in range(1,81):
        t=Q(1,2**k)
        c=(1-t*t)/(1+t*t)
        s=2*t/(1+t*t)
        x=(c,s,0,0)
        y=(c,0,s,0)
        assert d2(m(x,y),m(y,x))==4*s**4
        assert d2(x,(1,0,0,0))>=t*t
    return 80
if __name__=='__main__':
    print('deck checks and wrong-sign and wrong-side losses',grid())
    print('constant pair quadratic commutators',pairs())
