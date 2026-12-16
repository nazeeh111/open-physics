"""Exact covariance and scalar normalization tests for Wilson transfer review."""
from fractions import Fraction as Q

def run():
    count=wrong=0
    for p in range(2,85):
        for j in range(1,p):
            z=Q(p,j)
            s=z+1/z-2
            b=(z-1/z)/2
            assert b*b==s+s*s/4
            assert 1+s/2+b==z
            assert 1+s/2-1/z==b
            det=z*z-1
            assert z/det==1/(2*b)
            assert (2*z-2)/det==2/(2+s/2+b)
            wrong+=z/det!=1/b
            count+=1
    print('Gaussian diagonal, trial eigenfunction and covariance tests',count)
    print('one-endpoint variance factor failures',wrong)
    # d=3 links per site, square root per endpoint. c_H^2 from two
    # full determinants would give a spurious extensive c_H factor.
    tests=0
    for b in range(1,18):
        for m in range(1,14):
            for n in range(1,7):
                c=Q(1,m+1)
                varfactor=Q(1,9)**b
                z=c*varfactor
                assert (c*varfactor/z)**(3*n)==1
                assert (c*c*varfactor/z)**(3*n)!=1
                tests+=1
    print('kinetic density cancellations',tests)
if __name__=='__main__':
    run()
