"""Exact polynomial checks for the crossed-support estimate. Standard library."""
from fractions import Fraction as F
from itertools import product, permutations
from math import comb


class P(tuple):
    """Coefficients in ascending powers."""
    def __new__(cls, *a):
        a = list(map(F, a))
        while a and a[-1] == 0:
            a.pop()
        return tuple.__new__(cls, a)

    def __add__(self, y):
        y = poly(y)
        return P(*(self.at(i)+y.at(i) for i in range(max(len(self),len(y)))))

    __radd__ = __add__

    def __neg__(self):
        return P(*(-v for v in self))

    def __sub__(self, y):
        return self+(-y)

    def __rsub__(self, y):
        return -self+y

    def __mul__(self, y):
        y = poly(y)
        a = [F(0)]*(len(self)+len(y))
        for i,u in enumerate(self):
            for j,v in enumerate(y):
                a[i+j] += u*v
        return P(*a)

    __rmul__ = __mul__

    def __truediv__(self, y):
        return self*(1/F(y))

    def at(self, i):
        return self[i] if i < len(self) else F(0)

    def shift(self, a):
        return P(*(sum(self[i]*comb(i,j)*a**(i-j) for i in range(j,len(self)))
                   for j in range(len(self))))


def poly(y):
    return y if isinstance(y,P) else P(y)


def check(test, description):
    if not test:
        raise ArithmeticError(description)


def det(M):
    n = len(M)
    z = P()
    for p in permutations(range(n)):
        w = P(1)
        for i,j in enumerate(p):
            w *= M[i][j]
            if sum(k > j for k in p[:i]) % 2:
                w = -w
        z += w
    return z


lo = F(103,20)
def positive(name, p):
    a = p.shift(lo)
    check(a and a[0] > 0 and min(a) >= 0,name)
    print(name,*(str(v) for v in a))


def pd(name,M):
    for i in range(1,len(M)+1):
        positive(name+'-'+str(i), det([row[:i] for row in M[:i]]))


# All coefficients, including entries of the matrices, are multiplied by s.
s = P(0,1)
s2 = s*s
x = P(4)
j = 2*s
q = -s/20
d = (s-2)*(s+1)/2
c = 3*s/20
A = (s-2)*(s+3)
B = (s-2)*(s+5)/2
rho = (s-2)*(s-3)/3
Y = (s-2)*(5*s+9)/12
W = (s-2)*(3*s-1)/4
D = (2*s+d-q)/2
m0 = [[x,x],[x,j]]
m1 = [[j,j],[j,s2]]
C = {(0,0):m0,(0,1):[[x,j],[q,j]],
     (1,0):[[x,q],[j,j]],(1,1):[[j,j],[j,j]]}
neg = [[A,B,B],[B,Y+2*c,D-2*c],[B,D-2*c,W+2*c]]
pos = [[Y,-D],[-D,W]]


def test_psd():
    positive("d^2/(4(d+4)) > 3/20",5*d*d-3*d*s-12*s2)
    positive("rho",rho)
    pd("m0",m0)
    positive("s-2",s-2)
    # For (0,1) the form is the sum of a square with coefficient s
    # and the 2x2 form [[2-x,x-q],[x-q,2-x]] on L1,R0.
    positive("mixed-",j-2*x+q)
    positive("mixed+",j-q)
    pd("minus",neg)
    pd("plus",pos)
    positive("rho - 1/200",rho-s/200)
    for name,a in [("minus",neg),("plus",pos)]:
        pd(name+"-shift",[[v-s/200 if i == j0 else v for i,v in enumerate(row)]
                          for j0,row in enumerate(a)])


def identity():
    # Verify the coefficient of each variable separately.
    cells = list(product(range(2), repeat=4))
    def label(a,b,r,u):
        return ("k",*sorted(((a,r),(b,u))))
    cols = ["00","01","10","11","v","w","VV","TT","T2"]
    cols += sorted({label(*a) for a in cells})
    for var in cols:
        def one(t):
            return int(t == var)
        def k(a,b,r,u):
            return one(label(a,b,r,u))
        n,p,h,z,v,w,VV,TT,T2 = map(one,cols[:9])
        r = sum(k(*i) for i in cells)
        reward = 2*n+p+h+4*sum(k(0,b,i,0) for b,i in product(range(2),repeat=2))
        loss = 2*(v+T2-2*w-VV-TT+4*k(0,1,1,0))
        left = 2*s2*(n+p+h+z)-4*s*r-d*reward+c*loss
        right = 2*(x*n+j*p+j*h+s2*z)
        for a,b,i,u in cells:
            right -= 2*C[a,b][i][u]*k(a,b,i,u)
        mat = [[n,F(p-v,2),F(h-T2,2)], [F(p-v,2),v,w], [F(h-T2,2),w,T2]]
        cr = [[2*k(0,0,0,0),2*k(0,0,1,0),2*k(0,1,0,0)],
              [2*k(0,0,1,0),VV,2*k(0,1,1,0)],
              [2*k(0,1,0,0),2*k(0,1,1,0),TT]]
        for i,k0 in product(range(3),repeat=2):
            right += neg[i][k0]*(mat[i][k0]-cr[i][k0])
        for i,k0 in product(range(1,3),repeat=2):
            right += pos[i-1][k0-1]*(mat[i][k0]+cr[i][k0])
        right += rho*(3*p-v)-3*rho*(T2-h)
        check(left == right, (var,left-right))
    print('Checked',len(cols),'polynomial identities.')


def constants():
    # Verify the seven reported degrees and least coefficients.
    values = [5*d*d-3*d*s-12*s2,rho-s/200]
    for matrix in (neg,pos):
        a = [[v-s/200 if i == k else v for i,v in enumerate(row)]
             for k,row in enumerate(matrix)]
        values += [det([row[:i] for row in a[:i]]) for i in range(1,len(a)+1)]
    check([len(p)-1 for p in values] == [4,2,2,4,6,2,4], "degrees")
    least = [min(p.shift(lo)) for p in values]
    check(least == [F(152913,128000),F(1,3),1,F(1,6),F(1,12),F(5,12),F(1,4)],
          "least coefficients")

    # Bounds used only on 103/20 <= s <= 6.
    xmin,xmax = F(2,3),F(80,103)
    for a in (xmin,xmax):
        # The determinant is concave in a.
        check((a-F(1,3))*F(5,3)-a*a > 0, "cell 00")
    check((s-3)*(s-6) == s2-9*(s-2), "cell 11")
    check((s-1)*(s-6) == 3*rho-2*s, "rho upper bound")
    den = 2-2*xmax-F(1,20)
    check(den > 0 and F(3,2)+2/den <= F(64,9), "cell 01")
    a,b,c0 = xmax+F(1,20),2-xmin,2+F(1,20)
    check(4*(a*a+b*b+c0*c0) <= F(26,5)**2, "one correction")
    check(b*b+2*a*a <= F(9,5)**2,"two corrections")
    u = F(99,70)
    check(u*u >= 2, "sqrt 2")
    check(F(8,3)*32*u/3 <= 41 and F(8,3)*16*u/3 <= 21,"cell coefficients")
    check(F(8,3)*(3+u+2*u+6)+F(52,5)+F(18,5) <= 50,"mismatch coefficient")
    check(50+(2+F(1,100))*F(7,2) <= 58,"forward bound")
    check(63**2 > 62*63+58 and 41**2 <= 4*421,"reversed bound")
    check(21*63+58 == 1381 and 421+200*1381**2 <= 4*10**8,"stability")
    check(800*4*10**8 == 32*10**10, "spectral condition")
    print("Checked spectral, cell and stability coefficients.")


if __name__ == '__main__':
    test_psd()
    identity()
    constants()
