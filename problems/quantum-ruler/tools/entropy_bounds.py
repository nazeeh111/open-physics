"""Rational check of the conditional entropy inequality in docs/entropy.md."""
from fractions import Fraction as Q
from math import comb

from quantum_ruler.entropy_paths import TWO,ROOT3


def _poly(r,v):
    # (1-r) * (.549 - upper bound on average conditional entropy).
    t=1-r
    return (t*(Q(".549")-Q(".69315")+2*(r-Q(".5"))**2-Q(".0066")*t)
            +Q(".549")*r*r*(1-v)+r*t*t*v/2+(r-r**4)*t*v*v/12)


def _bernstein(samples):
    """Recover all Bernstein ordinates on the equispaced rational grid."""
    n=len(samples)-1
    rows=[]
    for i,val in enumerate(samples):
        x=Q(i,n)
        rows.append([comb(n,k)*x**k*(1-x)**(n-k) for k in range(n+1)]+[val])
    for i,row in enumerate(rows):
        p=row[i]
        if not p:
            raise ArithmeticError("singular interpolation")
        row[:]=[a/p for a in row]
        for j,other in enumerate(rows):
            if i==j:
                continue
            p=other[i]
            other[:]=[a-p*b for a,b in zip(other,row,strict=True)]
    return [row[-1] for row in rows]


def coefficients(l,h):
    across=[_bernstein([_poly(l+(h-l)*j/5,Q(k,2)) for j in range(6)])
            for k in range(3)]
    return [_bernstein(v) for v in zip(*across)]


def verify():
    if not (Q(".549")<ROOT3[0]<=ROOT3[1]<Q(".55") and TWO[1]<Q(".69315")
            and 5*ROOT3[0]/4-TWO[1]>Q("-.0066")):
        raise ArithmeticError("logarithm bounds")
    a,b,c=Q(9,25),Q(11,25),Q(4,5)
    if not 2*a*ROOT3[1]<(1-a)**2:
        raise ArithmeticError("small interval")
    for l,h,want in ((a,b,Q(3997,3125000)),(b,c,Q(577331,187500000))):
        coefs=coefficients(l,h)
        value=min(map(min,coefs))
        if not value==want>0:
            raise ArithmeticError("conditional entropy polynomial enclosure")
        print("Bernstein rectangle",l,h,"minimum of 18 coefficients",value,flush=True)
    print("PASS conditional two-spin entropy inequality",flush=True)


if __name__=="__main__":
    verify()
