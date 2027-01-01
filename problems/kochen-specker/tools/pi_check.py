"""Machin's identity and alternating rational enclosures for pi."""
from fractions import Fraction as F
if not __debug__:raise SystemExit('Assertions must be enabled.')
def limits(q):
    terms=[F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(15)]
    return sum(terms[:-1]),sum(terms)
def plus(x,y):return (x+y)/(1-x*y)
x=plus(F(1,5),F(1,5))
assert plus(plus(x,x),-F(1,239))==1
a,b=limits(5);c,d=limits(239)
l,h=16*a-4*d,16*b-4*c
assert F(333,106)<F(1686629712,2**29)<l<h<F(1686629714,2**29)<F(355,113)
print('Both rational enclosures of pi verified.')
