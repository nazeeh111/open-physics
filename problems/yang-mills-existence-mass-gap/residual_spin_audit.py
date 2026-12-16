"""Independent orientation-color counting controls."""
from itertools import product, combinations
from math import prod, comb
from collections import Counter


def rectangles():
    tested=ties=0
    for d in range(2,6):
        for sizes in product((2,3,4),repeat=d):
            for q in range(1,d):
                data=[[B for B in combinations(range(d),q) if i not in B]
                      for i in range(d)]
                exponents=[sum(prod(sizes[k] for k in range(d) if k not in B)
                               for B in row) for row in data]
                for j in range(d):
                    free=[]
                    frozen=[]
                    for row in data:
                        free.append(sum(prod(sizes[k] for k in range(d)
                                       if k not in B and k!=j)
                                       for B in row if j not in B))
                        frozen.append(sum(prod(sizes[k] for k in range(d)
                                         if k not in B)
                                         for B in row if j in B))
                    assert free.count(max(free))==1
                    assert free[j]==max(free) and frozen[j]==0
                    for i in range(d):
                        assert sizes[j]*free[i]+frozen[i]==exponents[i]
                        if i!=j:
                            c=free[j]-free[i]
                            assert c>=comb(d-2,q-1)
                            assert c*sizes[i]==frozen[i]
                            if q==d-1:
                                assert c==1
                            if len(set(sizes))==1:
                                assert c==comb(d-2,q-1)*sizes[j]**(d-q-1)
                    if len(set(free))<d:
                        ties+=1
                    tested+=1
    return tested,ties


def raw_slices():
    # Enumerate independent longitudinal colors on a 2×2 spatial torus.
    count=0
    for q,j in product((1,2),range(3)):
        coords=list(product((0,1),repeat=2))
        across=sorted(set(range(3))-{j})
        directions=range(3)
        for i in directions:
            sets=[B for B in combinations(directions,q) if i not in B]
            blocks=Counter()
            for a in product((0,1),repeat=len(coords)*len(sets)):
                table={(v,B):a[k] for k,(v,B) in enumerate(product(coords,sets))}
                allowed=all(table[v,B]==table[w,B]
                    for v,w,B in product(coords,coords,sets)
                    if all(v[h]==w[h] or dirn in B
                           for h,dirn in enumerate(across)))
                if allowed:
                    key=tuple(table[v,B] for v,B in product(coords,sets)
                              if j in B)
                    blocks[key]+=1
            M=comb(2,q)*2**(2-q)
            c=0 if i==j else 2**(2-q)
            assert len(blocks)==2**(2*c)
            assert set(blocks.values())=={2**(M-c)}
            count+=1
    return count


if __name__=="__main__":
    print("Rectangle controls and repeated energies",rectangles())
    print("Color-slice enumerations",raw_slices())
