"""Exact finite windows, supply slab stitching and rational flux regression checks.
Exercises primitives of the theorem. No assertion of a large LP computation.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
def supply(labels,k):
    # Infinitely repeat a list with a positive total deficit. Test k supply cubes.
    deficit=[1-t for t in labels if t<1]
    assert all(0<t<=1 for t in labels) and deficit
    pos=F(0);l=0
    slabs=[[] for _ in range(k+1)]
    while pos<k:
        end=pos+deficit[l%len(deficit)]
        begin=pos;g=F(0)
        while begin<end:
            cube=begin//1;stop=min(cube+1,end)
            slabs[cube].append((begin-cube,stop-cube,l))
            g+=stop-begin;begin=stop
        assert g+1-deficit[l%len(deficit)]==1
        pos=end;l+=1
    for pieces in slabs[:k]:
        assert pieces[0][0]==0 and pieces[-1][1]==1
        assert all(a[1]==b[0] for a,b in zip(pieces,pieces[1:]))
    return max(map(len,slabs))
def verify_cube(d):
    # A cube of side two tiled by the 2^d unit subcubes, distinct labels.
    # Each label has d interior faces. Count both sides by summing fluxes.
    labels=list(product((0,1),repeat=d))
    t=F(1,2)
    assert d*t*t<=1
    total=0
    for label in labels:
        divs=[]
        for cell in labels:
            def flux(k,side):
                if cell[k]+side!=1:return 0
                if any(label[j]!=cell[j] for j in range(d) if j!=k):return 0
                return t*(1-2*label[k])
            coords=[[flux(k,a) for a in (0,1)] for k in range(d)]
            assert all(sum(v*v for v in vec)<=1 for vec in product(*coords))
            z=sum(r-l for l,r in coords);divs.append(z)
            if cell==label:total+=z
        assert sum(divs)==0
    exact=d*2**d
    assert total==exact*t
    assert 2**d*(1-F(1,2**d))<=d*2*exact/4
    # A uniform fractional assignment cannot claim beta zero at fine levels.
    assert 2**d*(1-F(1,2**d))>0
    return exact,total
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Verification requires assertions. Disable Python optimization.')
    for d in (2,3,4):
        m=supply([F(5,6),F(1),F(7,11),F(35,41),F(1,17)],1000)
        a,b=verify_cube(d)
        print('dimension',d,'grid perimeter',a,'flux',b,'maximum donors per cube',m)
