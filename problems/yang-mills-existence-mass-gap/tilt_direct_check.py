"""Independent rational checks of the one-contraction response and Jensen test."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path
helper=run_path(str(Path(__file__).with_name('tilt_column_check.py')))
I,Z,X,mult,add,scale,square,inverse,star=(
    helper[k] for k in 'I Z X mult add scale square inverse star'.split())

assert (F(3,8)*F(15,16)-F(1,8))/2==F(29,256)>F(1,10)
count=0
for k, (a,b,d) in product(range(1,13),product(range(-2,3),range(1,4),range(-2,3))):
    y=(F(a,2),F(b,2),F(b,2),F(d,2))
    if sum(x*x for x in y)>4*k*k:continue
    K=32*k*k
    B=scale(F(1,K),y)
    R=inverse(add(I,square(B)))
    D=mult(B,R)
    assert (2*F(k,K))**2==F(1,8*K)
    assert abs(D[2]-B[2])<=F(1,8*K)
    assert abs((D[2]+star(D)[2])/2)>=F(1,10*K)
    count+=1
print(count,"exact one-column response tests")

# On vacuum |0⟩ with two noncommuting scores Z and X, the second order
# expectation coefficient of exp(t(Z+X)) is that of their products,
# but third order is different. Use derivatives to avoid fractions.
def power(a,n):
    z=I
    for _ in range(n):z=mult(z,a)
    return z
assert power(add(X,Z),3)[0]==2
assert (power(X,3)[0]+power(Z,3)[0]
        +3*mult(square(X),Z)[0]+3*mult(X,square(Z))[0])==4
print("vacuum product versus exponential-of-sum failure at third order")
