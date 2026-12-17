#!/usr/bin/env python3
"""Finite controls for sector-entropy.tex.

Real matrices and all counts use integers and fractions. The last
cross-check of the arctangent derivative uses floating point.
"""
from fractions import Fraction as Q
from itertools import product
from math import atan, comb, fsum


def tr(a):
    return tuple(zip(*a))


def dot(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col,strict=True)) for col in tr(b))
                 for row in a)


def plus(*args):
    return tuple(tuple(sum(z) for z in zip(*rows,strict=True))
                 for rows in zip(*args,strict=True))


def scale(t,a):
    return tuple(tuple(t*y for y in row) for row in a)


def minus(a,b):
    return plus(a,scale(-1,b))


def kron(a,b):
    return tuple(tuple(x*y for x in s for y in t) for s in a for t in b)


def diag(a):
    return tuple(tuple(x*int(i==j) for j in range(len(a))) for i,x in enumerate(a))


def deriv(h,k):
    return minus(dot(h,k),dot(k,h))


def restrict(w,h):
    return dot(tr(w),dot(h,w))


def realized_columns(c,s):
    # Parameter is an angle, evaluated at cos=c, sin=s.
    # In this real basis W' = L W with L=iK skew, while
    # B=i[H,K]=[H,L] is symmetric. Rows are (outcome, energy-basis slot).
    ident=diag([1,1])
    assert c*c+s*s==1
    w=((c,0),(0,1),(0,0),(s,0))
    dw=((-s,0),(0,0),(0,0),(c,0))
    assert dot(tr(w),w)==ident
    # Vary the input basis as well so that W*W' is nonzero.
    dw=plus(dw,dot(w,((0,-1),(1,0))))
    a=dot(tr(w),dw)
    assert tr(a)==scale(-1,a) and a[1][0]
    raw=dot(dw,tr(w))
    L=minus(minus(raw,tr(raw)),dot(dot(w,a),tr(w)))
    assert tr(L)==scale(-1,L) and dw==dot(L,w)
    # The local energy and detector do not commute.
    h=((Q(9,25),Q(-12,25)),(Q(-12,25),Q(16,25)))
    assert dot(h,h)==h
    H=kron(ident,h)
    B=deriv(H,L)
    assert B==tr(B)
    assert restrict(w,B)==plus(dot(tr(dw),dot(H,w)),dot(tr(w),dot(H,dw)))
    G=minus(restrict(w,H),h)
    eps=minus(minus(dot(H,w),dot(w,h)),dot(w,G))
    assert not any(any(row) for row in dot(tr(w),eps))
    # Tensorize two cells and verify no cross term in the exact variance.
    W=kron(w,w)
    dW=plus(kron(dw,w),kron(w,dw))
    one4=diag([1]*4)
    K=plus(kron(L,one4),kron(one4,L))
    assert dot(K,W)==dW
    Hsum=plus(kron(H,one4),kron(one4,H))
    Hbase=plus(kron(h,ident),kron(ident,h))
    Gsum=plus(kron(G,ident),kron(ident,G))
    rem=minus(dot(Hsum,W),dot(W,plus(Hbase,Gsum)))
    var=dot(tr(eps),eps)
    assert dot(tr(rem),rem)==plus(kron(var,ident),kron(ident,var))
    assert not any(any(row) for row in dot(tr(W),rem))
    # Noncommuting detector. Compare the frequency-energy calculation
    # with enumeration of all records and readouts on a Bell input.
    f=((Q(1,2),Q(1,2)),(Q(1,2),Q(1,2)))
    assert dot(f,f)==f and deriv(f,h)!=scale(0,h)
    # Introduce a nonprojective effect to check the variance correction.
    f=scale(Q(3,4),f)
    hit=kron(diag([0,1]),f)
    effects={(x,y):kron(diag([1-x,x]),f if y else minus(ident,f))
             for x,y in product(range(2),repeat=2)}
    assert plus(*effects.values())==one4
    bell=dot(W,((1,),(0,),(0,),(1,)))
    def av(A):
        return dot(tr(bell),dot(A,bell))[0][0]/2
    table={}
    for a,b in product(effects,repeat=2):
        freq=Q((a==(1,1))+(b==(1,1)),2)
        table[freq]=table.get(freq,0)+av(kron(effects[a],effects[b]))
    mean=scale(Q(1,2),plus(kron(hit,one4),kron(one4,hit)))
    noise=minus(hit,dot(hit,hit))
    correction=scale(Q(1,4),plus(kron(noise,one4),kron(one4,noise)))
    assert sum(table.values())==1
    assert sum(x*y for x,y in table.items())==av(mean)
    assert sum(x*x*y for x,y in table.items())==av(plus(dot(mean,mean),correction))
    assert av(correction)>0


def type_tests(n):
    words=list(product(range(2),repeat=n))
    repeat=0
    for word in words:
        groups={}
        for x in words:
            table=tuple(sum((j,k)==i for j,k in zip(x,word))
                        for i in product(range(2),repeat=2))
            groups[table]=groups.get(table,0)+1
        for (a,b,c,d),count in groups.items():
            assert count==comb(a+c,a)*comb(b+d,b)
            # Exp of the empirical entropy with the 0^0 convention.
            bound=Q((a+c)**(a+c)*(b+d)**(b+d),a**a*b**b*c**c*d**d)
            assert count<=bound
            repeat+=1
    print(repeat,"conditional type classes checked on binary strings of length",n)


def spectral():
    # Gaussian rationals as pairs. Direct weighted commutator polynomial.
    count=0
    for x,y in product([Q(-6),Q(-2,3),Q(0),Q(5,4),Q(19)],repeat=2):
        d=x-y
        for j in range(18):
            t=Q(j,17)
            z=t*x+(1-t)*y
            left=(x*y+1,y-x)
            right=(1+z*z+d*(1-2*t)*z-d*d*t*(1-t),-d)
            assert left==right
            count+=1
    print(count,"two-sided resolvent kernel identities checked exactly")
    # Independent midpoint integrals for the actual divided difference,
    # including repeated energies.
    for a,b in product([-1.8,-.2,0.,.75,2.1],repeat=2):
        n=10000
        d=a-b
        dd=(atan(a)-atan(b))/d if a!=b else 1/(1+a*a)
        terms=[]
        for j in range(n):
            t=(j+.5)/n
            z=b+t*d
            terms.append((d*((1-2*t)*z-1j)-d*d*t*(1-t))/(1+z*z))
        approx=1+complex(fsum(t.real for t in terms),fsum(t.imag for t in terms))/n
        assert abs(approx-(a+1j)*(b-1j)*dd)<1.e-7
    # Resolvent tail summation for arbitrary shifts.
    for L in range(2,12):
        assert sum(Q(1,1+(L+j)**2) for j in range(61))<=Q(1,L-1)
    print("25 numerical arctangent quadratures and rational tail bounds passed")


def counts():
    # Cyclic translation action on fixed-weight configurations.
    for n in range(2,12):
        strings=list(product([0,1],repeat=n))
        for j in range(n+1):
            orbit={min(x[k:]+x[:k] for k in range(n)) for x in strings if sum(x)==j}
            assert n*len(orbit)>=comb(n,j)
        # Walk on the sign cube. Every odd degree-one character has cost one.
        assert sum(sum(x)%2 and sum(x)<2 for x in strings)==n
        assert sum(not sum(x)%2 and sum(x)<2 for x in strings)==1
    # The invariant subspace of two conjugate copies is counted by
    # simultaneous orbits on ordered pairs, not unordered ones.
    for k in range(2,9):
        forms=[tuple((sg*i+j)%k for i in range(k)) for sg in (-1,1) for j in range(k)]
        forms=set(forms)
        orbits={min((a[i],a[j]) for a in forms) for i,j in product(range(k),repeat=2)}
        traces=[sum(a[i]==i for i in range(k)) for a in forms]
        assert len(orbits)*len(forms)==sum(t*t for t in traces)>=k*k
    for j in range(1,14):
        assert (2**(3*j))%3 in (1,2)
    print("Cyclic counts, sign sectors and simultaneous dihedral invariants checked")


if __name__=="__main__":
    for c,s in [(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(7,25),Q(24,25))]:
        realized_columns(c,s)
    print("Three exact column, velocity, energy and measurement checks passed")
    spectral()
    type_tests(7)
    counts()
