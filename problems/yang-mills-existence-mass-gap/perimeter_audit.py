#!/usr/bin/env python3
"""Independent finite checks of periodic loop and dyadic path identities."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import prod

# The noncommutative group S3. All character and transfer calculations use integers.
S = tuple(permutations(range(3)))
unit = 0
mul = [[S.index(tuple(x[i] for i in y)) for y in S] for x in S]
inv = [row.index(unit) for row in mul]
chi = [sum(i == j for i, j in enumerate(x)) for x in S]
weights = [2**c for c in chi]
G = range(6)

def word(*args):
    value = unit
    for x in args:
        value = mul[value][x]
    return value

def transform(x, g):
    return (word(g[0], x[0], inv[g[1]]), word(g[1], x[1], inv[g[0]]))

def path(x,h):
    return word(*x[:h])

def normchi(x,y):
    return chi[word(x,inv[y])]

def kinetic(x,y):
    return prod(weights[word(inv[a],b)] for a,b in zip(x,y))

def orbit_trace():
    # One transverse ring with two positive links. Period two in the
    # longitudinal direction. This isolates the transfer identity.
    arrays = tuple(product(G, repeat=2))
    n = len(arrays)
    projected = [[0]*n for _ in arrays]
    for i,x in enumerate(arrays):
        for g in arrays:
            projected[i][arrays.index(transform(x,g))] += 1
    raw = [[kinetic(x,y) for y in arrays] for x in arrays]
    acted = [[sum(projected[i][k]*raw[k][j] for k in range(n))
              for j in range(n)] for i in range(n)]
    raw2 = [[sum(raw[i][k]*raw[k][j] for k in range(n))
             for j in range(n)] for i in range(n)]
    tr = [[F(1)]*3 for _ in range(3)]
    for ell, kernel, cap in ((1,raw,acted),(2,raw2,projected)):
        z = sum(kernel[i][j]*cap[j][i] for i,j in product(range(n),repeat=2))
        for h in (1,2):
            tr[ell][h] = F(sum(
                 kernel[i][j]*cap[j][i]*normchi(path(x,h),path(y,h))
                 for i,x in enumerate(arrays) for j,y in enumerate(arrays)),3*z)
    # Independent direct plaquette enumeration after fixing three tree bonds.
    values = [[0]*3 for _ in range(3)]
    z = 0
    for a,b,c,g,h in product(G,repeat=5):
        # Time-0 vertical bonds are 1,a and time-1 bonds b,c.
        # Outgoing time bonds from slice zero are fixed to 1. The outgoing
        # seam bonds are g and h. Traverse four oriented plaquettes directly.
        faces=(b, word(c,inv[a]), word(g,inv[h],inv[b]), word(h,a,inv[g],inv[c]))
        factor=prod(weights[w] for w in faces)
        z += factor
        values[1][1] += factor*chi[b]
        values[1][2] += factor*chi[word(b,c,inv[a])]
        values[2][1] += factor*chi[word(g,inv[h])]
        values[2][2] += factor*chi[word(g,a,inv[g],inv[a])]
    for ell,h in product((1,2),repeat=2):
        assert tr[ell][h] == F(values[ell][h],3*z) == tr[h][ell]
        assert 1 >= tr[ell][h] >= tr[1][1]**(ell*h)
        assert tr[ell][1]**2 <= tr[ell][2]
    # Omitting the cap on full winding identifies the final fields instead
    # of integrating their relative gauges, and would give 1 in both cases.
    assert tr[2][1] < 1 and tr[2][2] < 1
    return z, tr[2][1], tr[2][2]


def adaptive():
    # Four axial layers. Mimic the field at two transverse sites, the
    # second one conjugated by a fixed transverse transporter. Test the
    # complete triangular change of variables and inverse for every prefix.
    generator = 1
    assert chi[generator] == 1
    def shear(values, reverse):
        out=[]
        prefix=unit
        for j,(a,b) in enumerate(values):
            t=word(inv[prefix],generator,prefix)
            side=word(inv[(j+1)%6],t,(j+1)%6)
            new=(word(inv[t] if reverse else t,a),
                 word(inv[side] if reverse else side,b))
            prefix=word(prefix,new[0] if reverse else a)
            out.append(new)
        return tuple(out)

    count = 0
    for length in (2,3,4):
        for aa in product(G,repeat=length):
            orig=tuple((x,(3*x+i)%6) for i,x in enumerate(aa))
            after=shear(orig,False)
            assert shear(after,True)==orig
            for j in range(1,length+1):
                assert word(*(x for x,_ in after[:j]))==word(*([generator]*j),*aa[:j])
            count += 1
    return count


def fan(ell,k,sizes):
    # Exact mean multiplicities; ell is the entire axial circumference.
    n=tuple(min(k,2**(s.bit_length()-1)) for s in sizes)
    dyad=[2**i for i in range(k.bit_length()-1)]
    choices=tuple(product(*(range(q,2*q) for q in dyad)))
    counts=Counter()
    total=0

    def connector(h,c):
        v=[0]*len(h)
        edges=[(0,0,*v)]
        for q,step in zip(dyad,c):
            for x in range(q,step):
                edges.append((0,x,*v))
            for j in range(len(n)):
                destination=(min(2*q,n[j])*h[j])//n[j]
                while v[j]<destination:
                    edges.append((1+j,step,*v))
                    v[j]+=1
            for x in range(step,2*q):
                edges.append((0,x,*v))
        assert tuple(v)==h
        return edges

    for h in product(*(range(t) for t in n)):
        for c,d in product(choices,repeat=2):
            left=connector(h,c)
            right=[(direction,(ell-x-int(direction==0))%ell,*v)
                   for direction,x,*v in connector(h,d)]
            center=[(0,x,*h) for x in range(k,ell-k)]
            all_edges=left+center+right
            assert len(set(all_edges))==len(all_edges)
            counts.update(all_edges)
            total+=1
    def P(q):
        return prod(min(q,a) for a in sizes)
    overlap=sum(F(x,total)**2 for x in counts.values())
    target=sum(F(q,P(q)) for q in dyad+[k])+F(ell,P(k))
    assert overlap <= (2**len(n))*8*target
    for (direction,x,*v),count in counts.items():
        if direction:
            q=2**(min(x,ell-x).bit_length()-1)
            # For a fixed transversal edge the step layer and other
            # coordinates are forced even if some periods are two.
            assert F(count,total) <= F(1,q*prod(min(q,n[j]) for j in range(len(n))
                                                  if j+1!=direction))
    return total,overlap,target


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("These checks require assertions.")
    print("Full seam direct vs transfer",orbit_trace())
    print("Triangular shifts",adaptive())
    for case in ((32,8,(3,)),(32,8,(2,8)),(32,8,(5,3)),(16,4,(2,3,4))):
        print("Fan",case,fan(*case))

