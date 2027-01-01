"""Independent check of the seven-pair lemma in MIRRORS.md.

Use explicit elements of Q(sqrt(D)), canonical projective coordinates,
both real roots, and propagation to closure on the pairs in hand.
No numerical root tests, solver or input files.
"""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

# Work with the x-axis marked,
# and the two marked diagonal poles (1,0,1), (1,1,0).
poles = ((0,1,0),(0,0,1),(0,1,1),(0,1,-1),(1,0,-1),(1,-1,0))
zero = (0,0,0)
count = Counter()


def dot(u,v):
    return u[0]*v[0]+u[1]*v[1]+u[2]*v[2]


def turn(p,x):
    a,b,c=p
    i,j,k=x
    return b*k-c*j, c*i-a*k, a*j-b*i


def combination(i,u,j,v):
    return tuple(i*a+j*b for a,b in zip(u,v))


def field_check(word, initial, D):
    """A vector is the pair (rational coordinates, radical coefficients)."""
    def canonical(x,y):
        # Divide by a nonzero coordinate by multiplying by its conjugate.
        a,b=next((u,v) for u,v in zip(x,y) if u or v)
        out=combination(a,x,-D*b,y)+combination(a,y,-b,x)
        g=gcd(*out)
        assert g
        if next(u for u in out if u)<0:
            g=-g
        return tuple(u//g for u in out[:3]), tuple(u//g for u in out[3:])

    def quarter(p,v):
        return canonical(turn(p,v[0]),turn(p,v[1]))

    def legal(x):
        u,v=x
        w=sorted(map(abs,u))
        return v!=zero or (w[2]>1 and w!=[1,1,2])

    def meet(x,y):
        a,b=x
        s,t=y
        return dot(a,s)+D*dot(b,t)==0 and dot(a,t)+dot(b,s)==0

    # Build the path. Keep the second mark in the same pair as the
    # candidate starting mark, for the subsequent propagation test.
    start=canonical(*initial)
    x=start
    variables={}
    for i,p in enumerate(word):
        if i:
            x=quarter(p,quarter(p,x))
        y=quarter(p,x)
        if not legal(x) or not legal(y) or x in variables or y in variables:
            return
        variables[x]=p,y
        variables[y]=p,x
    assert meet(start,x)
    count['chains',len(word)]+=1
    if D:
        count['quadratic']+=1

    def close(known):
        count['closures']+=1
        # Propagate all unit implications already available.
        chosen=set(known)
        stack=list(known)
        while stack:
            x=stack.pop()
            for y,(_,z) in variables.items():
                if meet(x,y):
                    assert y not in chosen, ("conflict",word,initial,D)
                    if z not in chosen:
                        chosen.add(z)
                        stack.append(z)
        if len(variables)==14:
            return
        # Any continuation has a first implication to a new pair.
        added=set()
        for x in chosen:
            q=variables[x][0]
            for p in poles:
                if p==q or dot(p,q)==0:
                    continue
                y=quarter(p,x)
                if not legal(y) or y in variables or y in added:
                    continue
                z=quarter(p,y)
                if not legal(z):
                    continue
                assert z not in variables
                added.update((y,z))
                variables[z]=p,y
                variables[y]=p,z
                close(chosen|{z})
                del variables[z], variables[y]

    close({variables[start][1]})


def investigate(word):
    count['words']+=1
    p=word[0]
    # Use a different chart. The omitted point lies on an axis or diagonal.
    u=tuple(int(i==p.index(0)) for i in range(3))
    v=turn(p,u)
    x,y=v,u
    for q in word[1:]:
        x=turn(q,turn(q,x))
        y=turn(q,turn(q,y))
    # <v + t u, x + t y> = c + b t + a t^2.
    a,b,c=dot(u,y),dot(v,y)+dot(u,x),dot(v,x)
    assert (a,b,c)!=zero
    if not a:
        if b:
            field_check(word,(combination(b,v,-c,u),zero),0)
        return
    D=b*b-4*a*c
    if D<0:
        return
    w=isqrt(D)
    if w*w==D:
        for n in {-b+w,-b-w}:
            field_check(word,(combination(2*a,v,n,u),zero),0)
    else:
        for sign in (-1,1):
            field_check(word,(combination(2*a,v,-b,u),combination(sign,u,0,v)),D)


def extend(word):
    if len(word)>1 and word[-1]!=word[0] and dot(word[-1],word[0]):
        investigate(word)
    if len(word)<7:
        for p in poles:
            if p!=word[-1] and dot(p,word[-1]):
                extend(word+(p,))


if __name__=='__main__':
    assert not any(turn(x,y)==zero for x,y in combinations(poles,2))
    for p in poles:
        extend((p,))
    print('Seven pairs, both real roots',count)
    assert count['words']==13120
    # Count both conjugates here. The polynomial checker uses one test
    # per irreducible quadratic.
    assert sum(count['chains',n] for n in range(2,8))-count['quadratic']//2==4166
