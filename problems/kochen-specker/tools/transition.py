"""Adversarial checks on the connections between the stages of the box proof."""
from itertools import combinations
from outercheck import H,rows
from shells import check
if not __debug__:raise SystemExit("Enable assertions.")

def joined():
    # Z[sqrt(2), sqrt(3)] as integer coefficients on 1,sqrt(2),sqrt(3),sqrt(6).
    def add(a,b):return tuple(x+y for x,y in zip(a,b))
    def mul(a,b):
        c=[0]*4
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i^j]+=x*y*(1,2,3,6)[i&j]
        return tuple(c)
    def dot(a,b):
        x,y,z=map(mul,a,b)
        return add(x,add(y,z))
    def R(v):return (tuple(-x for x in v[1]),v[0],v[2])
    def rational(w):return tuple((j,0,0,0) for j in w)
    zero=(0,0,0,0)
    # The new representatives are scaled by five.
    q=((0,1,2,0),(0,2,-1,0),zero)
    a=q[:2]+((0,-5,0,0),)
    u=tuple(mul((0,1,0,0),s) for s in q[:2])+((5,0,0,0),)
    V={j:rational(v) for j,v in enumerate(H) if (211735815987557>>j)&1}
    original=set(V);assert len(V)==18
    V.update(enumerate((R(q),q,a,u,R(a),R(u)),49))
    for j in range(49,55):
        contacts=[k for k,v in enumerate(H) if dot(V[j],rational(v))==zero]
        assert contacts==[[0],[0],[31],[28],[36],[39]][j-49]
    for i,j in combinations(V,2):
        d=dot(V[i],V[j])
        assert mul(d,d)!=mul(dot(V[i],V[i]),dot(V[j],V[j]))
    E={frozenset((i,j)) for i,j in combinations(V,2) if dot(V[i],V[j])==zero}
    T={frozenset(t) for t in combinations(V,3) if all(frozenset(e) in E for e in combinations(t,2))}
    assert len(E)==42 and len(T)==9 and set(V)==set.union(*(set(s) for s in T))
    assert min(sum(i in e for e in E) for i in V)==3
    base={2,6,16,33,47};assert base<=original
    def misses(m):
        assert all(len(m&e)<=1 for e in E)
        return {t for t in T if not t&m}
    assert all(not t<=original for t in misses(base))
    assert misses(base|{51,53})=={frozenset((0,49,50))}
    assert not misses(base|{49,53})
    print("Joined triangles checked with the joining basis unmarked and then covered.")
def transfer():
    mode,q,lines=next(rows('small'))
    assert mode=='a' and q==[]
    a,w=check(H,mode,(),lines,with_marks=True)
    assert len(w)==529
    altered=list(lines)
    i=next(i for i,x in enumerate(altered) if x.startswith('W '))
    altered[i]=' W\t'+altered[i].split(None,1)[1]
    assert check(H,mode,(),altered,with_marks=True)==(a,w)
    try:check(H,mode,(),altered[:i]+altered[i+1:],with_marks=True)
    except AssertionError:pass
    else:raise AssertionError('Missing witness was accepted.')
    print("All 529 witnesses transferred, even with changed whitespace. Missing witness rejected.")
if __name__=='__main__':
    joined()
    transfer()
