"""Rational, exact check of a skew-axis comparison example, internal labels 1,2,3."""
from fractions import Fraction as F

def mat(f):
    return [[f(i,j) for j in range(3)] for i in range(3)]

def mul(A,B):
    return mat(lambda i,j: sum(A[i][k]*B[k][j] for k in range(3)))

def add(A,B):
    return mat(lambda i,j:A[i][j]+B[i][j])

def skew(a,c):
    return [[0,-c,0],[c,0,-a],[0,a,0]]

def diag(d):
    return mat(lambda i,j: d[i] if i==j else 0)

def check(b):
    a,c=F(2),F(1)
    r= -7*b/12
    w=2*b/(3-7*b*b/3)
    D=diag((a,b,c))
    Dinv=diag((-1/a,-1/b,-1/c))
    left,right=skew(w,1),skew(1,r)
    V=add(mul(left,D),mul(D,right))
    Acc=add(mul(left,V),mul(V,right))
    B=mul(Dinv,Acc)
    assert B==mat(lambda i,j:B[j][i])
    assert B==[[1+r*r+2*b*r/a,0,-w*c/a-2*b/a-r],
              [0,2+w*w+r*r+2*(a*r+w*c)/b,0],
              [-w*a/c-2*w*b*r/c-r,0,1+w*w+2*w*b/c]]
    norm=max(sum(abs(B[i][j]-int(i==j)) for j in range(3)) for i in range(3))
    assert 0<norm<b, (norm,b)
    assert sum(v*v for row in V for v in row)==sum(B[i][i]*d*d for i,d in enumerate([a,b,c]))
    print('b =', b,'|B−Id|_∞ =',norm,'≈',float(norm))

if __name__=='__main__':
    for n in (10,100,1_000,10_000,10**10): check(F(1,n))
