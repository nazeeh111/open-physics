"""A non-essentially-self-adjoint control for the choice of graph closure."""
from fractions import Fraction as F


def vectors(n):
    x=[F(1),F(0)]
    y=[F(0),F(1)]
    for k in range(1,n):
        for a in [x,y]:
            a.append(-F(k*k,(k+1)**2)*a[k-1])
    return x,y


x,y=vectors(180)
for k in range(90):
    assert abs(x[2*k])<=F(1,k+1)
    assert abs(y[2*k+1])<=F(1,k+1)
    assert x[2*k+1]==y[2*k]==0
for n in range(180):
    assert (n+1)**2*(x[n]*y[n+1]-x[n+1]*y[n])==1
for n in range(1,180):
    for a in [x,y]:
        assert (n+1)**2*a[n+1]+n**2*a[n-1]==0
print("180 exact discrete Wronskians, two formal adjoint equations, and square-summability bounds pass.")
