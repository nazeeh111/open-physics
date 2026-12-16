"""Unequal dyadic scales for the two connector costs, with exact powers."""
from fractions import Fraction as F

def test():
    trials=0
    for k in range(4,30):
        # R is largest dyadic <= sqrt(shorter)/16
        R=2**(k-4)
        for small in (2**(2*k),2**(2*k+2)-1):
            assert 16**2*R*R<=small<32**2*R*R
            for big in (small,2*small,32*small):
                assert small*(1+F(big,R*R))<=1025*big
                j=0
                while 2**j<=R:
                    t=2**j
                    # Squared exchange terms t^{-1}+t^2/u.
                    assert F(t,big)*(F(big,t*t)+2*t)==F(1,t)+F(2*t*t,big)
                    l=k-4-j
                    assert F(t*t,big)<=F(1,2**(2*l))
                    for j2 in range(k-3):
                        r=2**j2
                        assert F(r*t,big)<=F(1,2**(l+k-4-j2))
                        trials+=1
                    j+=1
    # With only the absolute ordering the second contribution does
    # not decay uniformly: choose a mark R=t and u=256 t^2.
    assert all(F((2**j)**2,256*2**(2*j))==F(1,256) for j in range(64))
    print('connector inequalities, nondecaying absolute groups',trials,64)
if __name__=='__main__': test()
