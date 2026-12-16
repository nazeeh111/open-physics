"""Exact checks for flat projected holonomies on SU(2)/{+1,-1}."""
from itertools import product
from random import Random

def mul(a,b):
    u,x,y,z=a
    v,d,e,f=b
    return (u*v-x*d-y*e-z*f,u*d+x*v+y*f-z*e,
            u*e-x*f+y*v+z*d,u*f+x*e-y*d+z*v)

def inv(a):
    return (a[0],-a[1],-a[2],-a[3])

def signed(a,s):
    return tuple(s*x for x in a)

def fold(word):
    p=one
    for g in word:
        p=mul(p,g)
    return p

one=(1,0,0,0)
mi=signed(one,-1)
i=(0,1,0,0)
j=(0,0,1,0)
k=(0,0,0,1)
qs=tuple(signed(a,s) for a,s in product((one,i,j,k),(-1,1)))
assert fold([i,j,inv(i),inv(j)])==mi
R=Random(97001)
planes=0
faces=0
rectangles=0
for H in (4,5,7,8,11,16):
    V=list(product(range(H),repeat=2))
    def vert(p,a,b):
        return ((p[0]+a)%H,(p[1]+b)%H)
    def step(p,d):
        return vert(p,1-d,d)
    def boundary(U,p,w,h):
        word=[]
        for d,n,sign in ((0,w,1),(1,h,1),(0,w,-1),(1,h,-1)):
            for _ in range(n):
                if sign==1:
                    word.append(U[p,d])
                    p=step(p,d)
                else:
                    p=vert(p,d-1,-d)
                    word.append(inv(U[p,d]))
        return fold(word)
    for b in (j,i):
        expected=mi if b==j else one
        for trial in range(7):
            gauge={p:R.choice(qs) for p in V}
            U={}
            for p,d in product(V,(0,1)):
                raw=(i,b)[d] if p[d]==H-1 else one
                lifted=fold((inv(gauge[p]),raw,gauge[step(p,d)]))
                # Arbitrary shortest lift for pi-rotations, +1 for identity.
                s=(1 if lifted[0]>=0 else -1) if lifted[0] else R.choice((-1,1))
                U[p,d]=signed(lifted,s)
            flux={p:boundary(U,p,1,1) for p in V}
            assert all(a in (mi,one) for a in flux.values())
            faces+=len(V)
            assert fold(flux.values())==expected
            planes+=1
            for _ in range(64):
                p=R.choice(V)
                w,h=R.randrange(1,H),R.randrange(1,H)
                z=fold(flux[vert(p,x,y)] for x,y in product(range(w),range(h)))
                assert z==boundary(U,p,w,h)
                rectangles+=1
print(planes,'gauge choices,',faces,'central faces and',rectangles,'rectangles passed')
