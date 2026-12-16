"""Exact degree-six moment construction and positivity test.

Each symmetric block is checked by integer Schur complements. The proof in
the manuscript explains why the blocks suffice for positive semidefiniteness.
"""
from fractions import Fraction
from math import gcd, lcm
from pair import group
from pure import pure_basis
from three import check, equations, indices, label, ops, unit, reduce


def numbers(x,y,z,d):
    piv = pure_basis()
    v = [2835*int(t==(0,0,3,0))-int(i==unit) for i,t in enumerate(indices)]
    residual = reduce(v,piv)
    piv[max(i for i,t in enumerate(residual) if t)]=residual
    free = [i for i in range(56) if i not in piv]
    check([indices[i] for i in free]==[(0,0,0,0),(0,0,0,4),(0,0,0,6),
                                      (0,0,1,4)],'free indices')
    a = [0]*56
    for j,q in zip(free,[1,Fraction(x,d),Fraction(y,d),Fraction(z,d)]):
        a[j]=q
    for j,row in sorted(piv.items()):
        a[j]=-sum(Fraction(h,row[j])*t for h,t in zip(row,a))
    den = lcm(*(q.denominator for q in a))
    num = [int(q*den) for q in a]
    check(num[unit]==den and max(map(abs,num))==den,'normalization')
    for i,(u,v,w,k) in enumerate(indices):
        if any(t in (1,2) for t in (u+v+k,u+w+k,v+w+k)):
            check(num[i]==0,'purity')
    for row in equations():
        check(sum(h*t for h,t in zip(row,num))==0,'three-copy equation')
    return num


def rank_psd(A):
    check(A==list(map(list,zip(*A))),'asymmetric matrix')
    rank=0
    while A:
        x=A[0][0]
        check(x>=0,'negative pivot')
        if not x:
            check(not any(A[0]),'zero pivot with nonzero row')
            A=[v[1:] for v in A[1:]]
        else:
            rank+=1
            A=[[x*y-v[0]*z for y,z in zip(v[1:],A[0][1:])] for v in A[1:]]
            g=gcd(*(x for row in A for x in row)) or 1
            A=[[x//g for x in v] for v in A]
    return rank


def matrices(num):
    values=dict(zip(indices,num))
    values[None]=0
    for kind in 'abc':
        for r in range(8):
            for k in range(1+r//2):
                n=r-2*k+1
                A=[[0]*n for _ in range(n)]
                for c,p in ops[kind]:
                    for (i,j),row in group(p,kind!='a',7,r,k).items():
                        A[i][j]+=c*sum(v*values[label(w)] for w,v in row.items())
                yield kind,r,k,A


def test(x,y,z,d):
    num=numbers(x,y,z,d)
    ranks={c:[] for c in 'abc'}
    for c,r,k,A in matrices(num):
        ranks[c].append(rank_psd(A))
    check(all(len(v)==20 for v in ranks.values()),'matrix coverage')
    print('Common denominator',num[unit],'rank sums',
          {c:sum(v) for c,v in ranks.items()},flush=True)
    return num


if __name__=='__main__':
    from three import objectives
    num = test(582,-25,109,10**7)
    check(num[unit]==148803480000000,'common denominator')
    check(2835*num[indices.index((0,0,3,0))]==num[unit],'weight three')
    for key in ('s','t'):
        check(sum(t*y for t,y in zip(objectives()[key],num))==0,'shadow '+key)
    print('All 60 matrices are positive semidefinite. A3 = 1/3, S0 = S1 = 0.')
