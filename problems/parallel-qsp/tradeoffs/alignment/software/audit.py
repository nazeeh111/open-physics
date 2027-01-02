"""Exact tests for the endpoint envelope, with independent dual enumeration.

No floating point is used. Run python3 -BSO audit.py. Every check is explicit.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

counts=Counter()


def check(ok,key):
    if not ok:raise ArithmeticError((key,counts[key]))
    counts[key]+=1


def support_hull(f):
    """Vertices of max E f(X) with E X <= S and X integer in [0,k-1]."""
    out=[(0,0)]
    for j,v in enumerate(f[1:],1):
        if v<=out[-1][1]:continue
        while len(out)>1:
            a,b=out[-2:]
            if (b[1]-a[1])*(j-b[0])>(v-b[1])*(b[0]-a[0]):break
            out.pop()
        out.append((j,v))
    return out


def support(h,S,W):
    """At S/W return scaled value as numerator over a small denominator."""
    for j in range(1,len(h)):
        x,y=h[j]
        if S<W*x:
            a,b=h[j-1]
            return W*b*(x-a)+(S-W*a)*(y-b),x-a
    return W*h[-1][1],1


def all_sums(k):
    # Breakpoints of the two upper hulls are integral.
    # E_k is affine between consecutive integers and the displayed crossings.
    # Everything is constant for S>=k. Scale to integer pairs.
    knots=[(r,1) for r in range(k+1)]
    knots+=[(r*(k-r),k-r-1) for r in range(1,k//2)]
    target=[max(min(j*w,s)*(k-j) for j in range(k//2+1)) for s,w in knots]
    best=[0]*len(knots)
    # Fix last coordinate absent by complement symmetry.
    for A in range(1<<(k-1)):
        r=A.bit_count()
        f=[0]
        for i in range(k-1):
            f.append(f[-1]+k*((A>>i)&1)-r)
        top=support_hull(f)
        bottom=support_hull([-x for x in f])
        counts['signed subset pairs']+=1
        for i,(s,w) in enumerate(knots):
            a,b=support(top,s,w)
            c,d=support(bottom,s,w)
            val=a*d+b*c
            check(val<=target[i]*b*d,'exact dual knot checks')
            best[i]|=(val==target[i]*b*d)
    check(all(best),'all real sums certified through width')
    if k in [8,12,16,18]:
        print('Dual verification through width',k,flush=True)


def primal(k,W):
    # All NON-equal sums too. After subtracting the smaller minimum,
    # assume p_min=0. A q_min above one contains p, with loss zero.
    drops=list(combinations_with_replacement(range(W+1),k-1))
    rows=[(0,)+x for x in drops]
    tests=[tuple(a+d for a in x) for d in range(W+1) for x in rows]
    for p in rows:
        for q in tests:
            S=min(sum(p),sum(q))
            loss=k*(S-sum(min(x,y) for x,y in zip(p,q)))
            goal=max(min(S,j*W)*(k-j) for j in range(k//2+1))
            check(0<=loss<=goal,'normalized primal pair tests')


def integer_cases():
    # Verify scalar estimate for every i,d over the whole relevant S
    # interval by endpoints and crossing, using integer arithmetic.
    for k in range(2,81):
        for r in range(k//2):
            m=k-r-1
            check(m>=r+1 and r*(k-r)<=m*(r+1),'crossing and slope')
            for d in range(r+1,k-r):
                check(0<=d*(k-r-d)<=m*(d+r),'right endpoint slope')
                for i in range(r+1):
                    for S in [m*r,r*(k-r),m*(r+1)]:
                        lhs=d*(k*S-(S-m*i)*(d+i))
                        goal=m*max(r*(k-r),S)
                        check(lhs<=goal*(d+i),'affine scalar tests')
    for k in range(2,150):
        for j in range(1,k//2+1):
            for s in range(k):
                check(k*max(0,s-j)>=(k-j)*(s-j),'unmarked counts all residues')
        for p in range(k):
            for q in range(k):
                # Arbitrary large multiples cancel. Check worst regular count 3k.
                n=3*k+p+q
                free=n//k-((p+k-1)//k+(q+k-1)//k)
                check(free>=1,'independent sign packet sizes')
    for k in range(1,300):
        check(max(j*(k-j) for j in range(k))==k*k//4,'saturation')
        for j in range(k//2):
            # At Hk crossing the two sharp constructions have equal gain.
            H=Q(j*(k-j),k*(k-j-1))
            check(j*(k-j)==k*H*(k-j-1),'transition ties')


if __name__=='__main__':
    for k in range(1,19):all_sums(k)
    for k in range(1,10):
        for w in range(1,4):primal(k,w)
    integer_cases()
    for key,value in sorted(counts.items()):print(key,value)
