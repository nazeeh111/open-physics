"""Small exact tests for conditional residual moments and record exponents."""
from fractions import Fraction as F
from itertools import product
from math import prod

tests = 0
for signs in product((-1,1),repeat=4):
    direction = [F(x,2) for x in signs]
    for weights in ([1,1,1,1],[2,1,3,1],[2,3,4,5]):
        # Each noise has conditional mean zero, but signs and weights may
        # vary without restriction with the common conditioning value.
        prob = [F(x,x+1) for x in weights]
        atoms=[]
        for omega in product([0,1],repeat=4):
            w = prod(p if x else 1-p for p,x in zip(prob, omega))
            y = [u*(x-p) for u,p,x in zip(direction,prob,omega)]
            atoms.append((w,y))
        exact = sum(w*sum(y)**4 for w,y in atoms)
        retained = sum(w*(sum(x**4 for x in y)
            + 6*sum(y[i]**2*y[j]**2 for i in range(4) for j in range(i)))
            for w,y in atoms)
        assert exact == retained
        tests+=1

# On conditioning four originally independent signs on even parity, every
# pair stays independent while the all-singleton fourth moment survives.
ys=[w for w in product([-1,1],repeat=4) if prod(w)==1]
for i in range(4):
    for j in range(i+1,4):
        assert sum(w[i]*w[j] for w in ys)==0
assert sum(prod(w) for w in ys)==len(ys)
assert sum(sum(w)**4-40 for w in ys)==24*len(ys)

for t in range(1,1000):
    e=F(t,1000)
    p=4*(-(-50//e))
    gamma=1-e/4
    beta=1-e/8
    u=8+4*e
    assert p>=200/e
    assert -8*gamma-u == -16-2*e
    assert -(u//1) <= -8
    assert (-F(1,2)+F(1,p))*u-2*gamma+6+e < -2*e/5
    assert 2-e*p/5 <= -38
    assert 96/e*(1-beta) == 12 > 16-8*gamma
    assert -4*gamma-u+16-4*gamma == -2*e
print(tests,'exact conditional fourth moments, parity countercontrol, 999 exponent tests')
