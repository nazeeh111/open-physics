"""Pauli weight calculation for Schmidt ranks across the balanced cuts."""
from fractions import Fraction as F
from math import comb
from three import check


def verify():
    for t,c in enumerate([-17,2,8,6,3,0,0,0]):
        def d(j):
            v=sum(comb(t,h)*comb(7-t,j-h)*(-1)**h*3**(j-h)
                  for h in range(j+1))
            return 3*v-128*int(t==j)
        check(128*c-48*(-1)**t==44*d(0)+16*d(1)+4*d(2),'weight-four row')
    top=F(1411,1000)
    check(7+(7*top+4)/3<F(35,3),'word rank')
    check(7+3*top+F(2,3)*F(135405,10**6)<F(34,3),'encoding rank')
    check(28*F(3,13)>F(19,3) and 28*F(2,8)==7,'pure ranks')
    print('Eight transform columns and the four Schmidt rank thresholds verified.')


if __name__=='__main__':
    verify()
