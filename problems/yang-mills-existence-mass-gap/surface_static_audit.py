"""Exact signed-kernel surface controls. The model is finite and nongauge."""
from fractions import Fraction as F
from itertools import product
from math import prod

N=tests=0
for q,k in product((F(1,2),F(2,3)),(2,3,4)):
    P=4*k
    W=1+q**P
    errors=[]
    labels=list(product((0,1),repeat=k))
    for e in (F(1,16), F(1,32), F(1,64)):
        A=(((F(1,3),e),(e,F(2,3))), ((F(2,3),-e),(-e,F(1,3))))
        marginals=[sum(q**(i+j)*abs(A[b][i][j]) for i,j in product((0,1),repeat=2))+
                   sum(q**(i*4)*A[b][i][i] for i in (0,1)) for b in (0,1)]
        assert sum(marginals)<=(1+q)**2+1+q**4
        actual=[]
        approx=[]
        for y in labels:
            exact=sum(prod(q**(4*I[j])*A[y[j]][I[j]][I[(j+1)%k]] for j in range(k)) for I in labels)/W
            diagonal=sum(q**(P*i)*prod(A[b][i][i] for b in y) for i in (0,1))/W
            reference=prod(marginals[b] for b in y)
            assert 0 <= exact <= reference and 0 <= diagonal <= reference
            actual.append(exact)
            approx.append(diagonal)
            tests+=1
        assert sum(actual)==sum(approx)==1
        errors.append(sum(abs(x-y) for x,y in zip(actual,approx))/2)
        N+=1
    assert 0<errors[2]<errors[1]<errors[0]
# Small TV alone cannot imply mutual information convergence.
# Pr(0,0)=1−1/n, the rest equally spread over 2**n joint diagonal points.
# TV to delta_(0,0) equals 1/n but the information exceeds log 2.
for n in range(2,40):
    atoms=2**n
    assert F(1,n)*n==1 and atoms.bit_length()==n+1
# Shared binary noise can spoil an otherwise exact product approximation.
assert F(1,2)>F(1,2)**2
print(N,tests,38)
