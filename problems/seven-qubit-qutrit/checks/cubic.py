"""Three alternating columns and the two marked sites of a cubic."""
from fractions import Fraction
from itertools import combinations, permutations
from pure import pure_basis
from three import check, indices, monomial, unit


def parity(g):
    return (-1)**sum(i>j for i,j in combinations(g,2))


def overlap(t):
    """Highest-weight matrix element times 6 * 128**3."""
    h=(3+t,2-t,2-t,t,0)
    z=[0]*len(indices)
    for p in permutations(range(3)):
        row=monomial(p,False,h)
        z=[v+parity(p)*w for v,w in zip(z,row)]
    return z


def reduce_to_value(row,pivots):
    y=row[:]
    for i,p in sorted(pivots.items(),reverse=True):
        k=Fraction(y[i],p[i])
        y=[a-k*b for a,b in zip(y,p)]
    check(all(x==0 for i,x in enumerate(y) if i!=unit),'nonconstant overlap')
    return y[unit]


def test():
    pivots=pure_basis()
    z=[reduce_to_value(overlap(t),pivots) for t in range(3)]
    gram=[v*Fraction(27,65536) for v in z]
    check(gram==[Fraction(-6,35),Fraction(9,70),Fraction(3,7)],'cubic Gram entries')
    a,b,c=gram
    check(c+10*b+10*a==0,'sum of pairs')
    check(c-2*b+a==0,'four-term difference')
    print('Disjoint, incident and equal pair averages',*gram)
    print('The total sum and all four-term differences have squared norm zero.')


if __name__=='__main__':
    test()
