#!/usr/bin/env python3
"""A second calculation in the original bases without fixing the measured label.

Expand the orbit tables by simultaneous permutations. Build each quadratic
form from sparse linear maps. Eliminate in reverse order with integer lower
bounds for Schur complements. No calls to the numerical search or to the
first verifier.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm
from pathlib import Path
import json

I = tuple(range(4))
pairs = tuple(product(I,repeat=2))
C = ((1,1,1,1),(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1))
unit = 100000000


def table(source, column):
    data = {}
    for name, entries in source.items():
        M = {}
        def put(key, v):
            assert type(v) is int
            assert M.setdefault(key, v) == v
        for k, values in entries.items():
            z = values[column]
            for perm in permutations(I):
                if name=="XL" and perm[0]: continue
                prefix = "" if len(k)>2 else "01"
                t = tuple(perm[int(c)] for c in prefix+k)
                put(t,z)
                if name in ("YL","YR","XL","XR"):
                    i,j,u,v=t
                    put((j,i,v,u),z)
                elif name in ("H","L"):
                    put(t[:-4]+t[-2:]+t[-4:-2],z)
        data[name]=M
    assert [len(data[n]) for n in ("L","H","C","YL","YR","XL","XR")]==[
        256,256,1024,192,48,48,48]
    return data


def integer_schur(M):
    assert M == [list(r) for r in zip(*M)]
    # Provide a margin for the integer rounding error, preserving definiteness.
    A = [[x << 20 for x in r] for r in M]
    for n in range(len(M)-1,-1,-1):
        p = A[n][n]
        if p<=0: raise ValueError(("failed pivot",len(M),n,p))
        # Floor division overestimates each exact entry by less than
        # one. The norm of this symmetric error is at most n.
        for i in range(n):
            for j in range(i+1):
                A[i][j] -= A[n][i]*A[n][j]//p
            A[i][i] -= n
    return True


def pair_blocks(data):
    vecs = list(product((0,1), I,I))
    def block(i,j):
        def value(u,v):
            l,a,b=u
            r,c,d=v
            if (l,r)==(0,0):
                return C[i][a]*C[i][b]*C[i][c]*C[i][d]*data["L"][a,b,c,d]
            if (l,r)==(1,1):
                return data["H"].get((j,a,b,c,d),0)
            if l: return value(v,u)
            return C[i][j]*C[i][a]*C[i][b]*C[i][c]*C[i][d]*data["C"][j,a,b,c,d]
        M = [[value(u,v) for v in vecs] for u in vecs]
        integer_schur(M)
        return M
    return {(i,j):block(i,j) for i,j in pairs}


def assemble(data, blocks, flag, noisy):
    s = F("5.19704" if noisy else "5.1936")
    slack = F(31,10000) if noisy else F(1,20000)
    xset = I if noisy else (flag,)
    entries = [(t,i,a,b) for t,indices in [("y",I),("x",xset)]
               for i in indices for a,b in pairs]
    d = {e:i for i,e in enumerate(entries)}
    size = len(entries)
    den = lcm(4*unit, s.denominator, slack.denominator,
              (1/(s-1)).denominator, (1/(s**2-1)).denominator)
    def integral(x):
        y=x*den
        assert y==int(y)
        return int(y)
    M = [[0]*size for _ in entries]
    ep = [[[0]*size for _ in I] for side in (0,1)]
    for k,(t,i,a,b) in enumerate(entries):
        M[k][k]=integral(s-slack+(13 if noisy and t=="x" and i!=flag else 0))
        ep[0][b][k]=C[i][a] if t=="x" else 2*int(i==a)
        ep[1][a][k]=C[i][b] if t=="x" else 2*int(i==b)
        if t=="x":
            for j in I:
                h=d["y",j,a,b]
                M[k][h]=M[h][k]=integral(-2*C[i][j])
    for u,v in zip(*ep,strict=True):
        for w,c in ((u,-1/(s-1)),(v,-1/(s-1)),([a-b for a,b in zip(u,v)],1/(s**2-1))):
            price=integral(c)
            nz=[(i,t) for i,t in enumerate(w) if t]
            for i,a in nz:
                for j,b in nz:
                    M[i][j]+=price*a*b
    # Expand the square of the array of elementary left and right products.
    for i in xset:
        for j in I:
            G=blocks[i,j]
            for a,b in pairs:
                for c,e in pairs:
                    m=4*a+b
                    n=4*c+e
                    # Gram diagonal blocks enter once per label of their own list.
                    if j==0 and a==c:
                        for f in I:
                            M[d["x",i,b,f]][d["x",i,e,f]]-=G[m][n]*(den//unit)
                    if i==xset[0] and b==e:
                        for f in I:
                            M[d["y",j,f,a]][d["y",j,f,c]]-=G[16+m][16+n]*(den//unit)
                    # <E_ab x, y E_ce> = <x_be, y_ac> with private indices left intact.
                    u=d["x",i,b,e]
                    v=d["y",j,a,c]
                    M[u][v]-=G[m][16+n]*(den//unit)
                    M[v][u]-=G[16+n][m]*(den//unit)
    # Address multipliers in the original e and f bases.
    for name in ("YR","YL","XL","XR"):
        xy=name[0].lower()
        for (i,j,a,b),v in data[name].items():
            if name=="XL":
                i,j,a,b=(q^flag for q in (i,j,a,b))
            if name=="YL":
                v*=C[flag][i]*C[flag][j]*C[flag][a]*C[flag][b]
            if xy=="x" and (i not in xset or j not in xset):continue
            for u,l in pairs:
                t=C[a][u]*C[b][l] if xy=="x" else 4*int(a==u and b==l)
                if not t:continue
                f=v*t*(den//(4*unit))
                for k in I:
                    if name.endswith("L") or name=="XR":
                        M[d[xy,i,u,k]][d[xy,j,l,k]]+=f
                    if name.endswith("R"):
                        M[d[xy,i,k,u]][d[xy,j,k,l]]+=f
    return M,den,entries


def check(source, noisy):
    data=table(source,noisy)
    blocks=pair_blocks(data)
    ref=None
    for flag in I:
        M,den,order=assemble(data,blocks,flag,noisy)
        integer_schur(M)
        if not flag:
            ref=M
            row={k:i for i,k in enumerate(order)}
            continue
        # Verify every entry after the change of basis and relabeling.
        rel=[(row[t,j^flag if t=="x" else j,a,b],
              C[flag][a]*C[flag][b]*(1 if t=="x" else C[flag][j]))
             for t,j,a,b in order]
        assert M==[[ref[i][j]*s*t for j,t in rel] for i,s in rel]
    print("Checked all four flags, size",len(ref),"denominator",den)
    return ref,den


def main():
    if not __debug__: raise SystemExit("Run without -O")
    source=json.loads(Path(__file__).with_name("private.json").read_bytes())
    for noisy in range(2):
        check(source,noisy)
    source["C"]["00000"][0]+=4*unit
    try:
        pair_blocks(table(source,0))
    except ValueError:
        print("Altered cross term rejected.")
    else:
        raise AssertionError("corrupted matrix passed")


if __name__=="__main__":
    main()
