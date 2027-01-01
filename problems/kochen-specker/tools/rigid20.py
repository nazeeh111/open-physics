"""Check the two eliminations fixing the geometry of the 20-ray graph."""
from itertools import combinations
from example20 import example
if not __debug__:raise SystemExit("Assertions required.")
# Polynomials in a and c. No numerical evaluations.
class F:
    def __init__(self,w):
        self.v=({(0,0):w} if w else {}) if isinstance(w,int) else w.v if isinstance(w,F) else w
    def __eq__(self,w):return self.v==F(w).v
    def __add__(self,w):
        r=self.v.copy()
        for k,c in F(w).v.items():
            r[k]=r.get(k,0)+c
            if not r[k]:r.pop(k)
        return F(r)
    __radd__=__add__
    def __neg__(self):return F({k:-c for k,c in self.v.items()})
    def __sub__(self,w):return self+-F(w)
    def __rsub__(self,w):return -self+w
    def __mul__(self,w):
        p=F(0)
        for (a,b),z in self.v.items():
            p=p+F({(a+i,b+j):z*u for (i,j),u in F(w).v.items()})
        return p
    __rmul__=__mul__
    def __pow__(self,k):
        assert k>=0
        return F(1) if not k else self*self**(k-1)
def dot(X,Y):return sum(x*y for x,y in zip(X,Y))
def cross(X,Y):return tuple(X[i-2]*Y[i-1]-X[i-1]*Y[i-2] for i in range(3))
def rigid(E):
    # Fix the rays 0,1,2, and the three adjacent pairs.
    for a,b,c in ((0,1,2),(0,3,4),(1,5,6),(2,11,12)):
        assert all(e in E for e in combinations((a,b,c),2))
    assert {(3,7),(7,11),(5,9),(9,11),(7,9)}<=E
    # The first extra zero condition gives b*c=a*(1+c^2).
    a=F({(1,0):1});c=F({(0,1):1});r=a*(1+c*c)
    V={0:(1,0,0),1:(0,1,0),2:(0,0,1),3:(0,1,a),4:(0,-a,1),5:(r,0,c),6:(c,0,-r),11:(1,c,0),12:(-c,1,0)}
    def child(i,u,v):
        assert i not in V and u!=v and all(tuple(sorted((j,i))) in E for j in (u,v))
        V[i]=cross(V[u],V[v])
    child(7,3,11);child(9,5,11)
    assert dot(V[7],V[9])==0
    for step in [(8,3,7),(10,5,9),(13,4,6),(14,4,13),(15,6,13),(16,12,14),(17,3,12),(18,14,16),(19,8,10)]:
        child(*step)
    assert {(15,19),(16,17)}<=E
    assert dot(V[19],V[15])==-c*(a*a-c*c)*(1+a*a*(1+c*c))*(r*r+c*c)
    p=dot(V[16],V[17])
    assert p==-(a**4*(1+c*c)**2+a*a*c**4-c*c)
    assert all(not(i%2 or j%2) for i,j in p.v)
    z=F({(1,0):1})
    assert sum(v*z**((i+j)//2) for (i,j),v in p.v.items())==-z*(z+1)*(z*z+2*z-1)
    print('Forced parameters a^2=c^2=sqrt(2)-1, b=1+a^2 after reflections. All 20 rays determined.')
def fixed():
    E={tuple(e) for e in example()['edges']}
    R=set(range(20))
    H=[set(x) for x in combinations(R,3) if all(e in E for e in combinations(x,2))]
    assert all(19 not in q for q in H) and set.union(*H)==R-{19}
    def choose(A):
        B=next((q for q in H if not q&A),None)
        if B is None:yield A;return
        for x in B:
            if all(tuple(sorted((x,y))) not in E for y in A):yield from choose(A|{x})
    C=list(choose(set()));assert len(C)==21 and not list(choose({19}))
    assert set.union(*C)==R-{19} and not set.intersection(*C)
    print('Exactly 21 colourings. Only ray 19 is always unmarked. No ray is always marked.')
    rigid(E)
    return E
if __name__=='__main__':fixed()
