"""Recover the metric of a list of integer directions from five relations."""
from itertools import combinations
from math import gcd
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Keep assertions enabled.")


def row(u,v):
    return tuple(u[i]*v[j]+(u[j]*v[i] if i!=j else 0)
                 for i in range(3) for j in range(i,3))


def dot(u,v,G):
    return sum(x*y for x,y in zip(row(u,v),G))


def determinant(a):
    if not a:return 1
    return sum((-1)**j*x*determinant([r[:j]+r[j+1:] for r in a[1:]])
               for j,x in enumerate(a[0]) if x)


def recover(equations):
    assert len(equations)==5 and all(len(r)==6 for r in equations)
    d=[(-1)**i*determinant([t[:i]+t[i+1:] for t in equations]) for i in range(6)]
    k=gcd(*d)
    if not k:return None
    if d[0]<0:k=-k
    Q=tuple(x//k for x in d)
    assert all(sum(a*b for a,b in zip(r,Q))==0 for r in equations)
    return Q


def core(G):
    from oblique import matrix,host
    return host(matrix(G))


def recover_pivots(V,E,T,G):
    near=[set() for v in V]
    used=[[] for v in V]
    for i,j in E:
        near[i].add(j)
        near[j].add(i)
    for b in T:
        for i in b:used[i].append(b)
    assert all(used) and min(map(len,near))>=3
    found=0
    for x,bases in enumerate(used):
        for first,second in combinations(bases,2):
            # Choose a contact off the first basis, then an independent
            # perpendicularity away from the original plane.
            y,z=[a for a in first if a!=x]
            u,v=[a for a in second if a!=x]
            w=min(near[z]-set(first))
            k=min(near[w]-{z})
            assert len({x,y,z,u,v,w,k})==7
            pairs=[(x,y),(x,z),(y,z),(u,v),(w,k)]
            R=[row(V[i],V[j]) for i,j in pairs]
            assert recover(R)==G
            found+=1
    return found


def example():
    A=[tuple(w) for w in json.loads(Path('cert/upper.json').read_text())['rays']]
    # Coefficients in the frame (1,0,0), (-1,1,0), (0,0,1).
    transform=lambda v:(v[0]+v[1],v[1],v[2])
    G=(1,-1,0,2,0,1)
    X=list(map(transform,A))
    assert len(set(X))==len(X)==31 and max(abs(t) for v in X for t in v)==3
    assert all(dot(x,y,G)==sum(a*b for a,b in zip(u,v))
               for x,u in zip(X,A) for y,v in zip(X,A))
    r,s,t=(1,0,0),(0,1,0),(0,0,1)
    axes=[t,s,r,(1,1,0),(1,-1,0),(0,1,1),(0,1,-1)]
    assert all(v in A for v in axes)
    x,y,z,u,v,w,k=map(transform,axes)
    R=[row(a,b) for a,b in [(x,y),(x,z),(y,z),(u,v),(w,k)]]
    assert recover(R)==G
    assert recover(R[:4]+R[:1]) is None
    assert recover(R[:4]+[row(w,(0,0,1))])!=G
    print('Recovered',G,'from seven sheared directions. Checked all 961 scalar products.')


def main():
    example()
    counts=0
    grids=Path('cert/skew4/list.txt').read_text().splitlines()
    assert len(grids)==116
    for j,s in enumerate(grids):
        fields=s.split()
        assert int(fields[0])==j
        g=tuple(map(int,fields[1:7]))
        V,E,T=core(g)
        assert [len(z) for z in (V,E,T)]==list(map(int,fields[7:10]))
        counts+=recover_pivots(V,E,T,g)
    assert counts==9054
    # Every signed minor of the five linear constraints at height four
    # fits strictly below 2^30, by the squared Hadamard bound.
    assert 15**5*4**20<2**60
    print('Recovered 116 integer metrics from',counts,'overlapping basis pairs.')


if __name__=='__main__':
    main()
