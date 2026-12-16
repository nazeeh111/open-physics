"""Product Taylor controls with tangential ambient gradients for SU(2)."""
from fractions import Fraction as F
from random import Random

idq=(F(1),F(0),F(0),F(0))
def mul(a,b):
    w,x,y,z=a
    h,i,j,k=b
    return (w*h-x*i-y*j-z*k,w*i+x*h+y*k-z*j,
            w*j+y*h+z*i-x*k,w*k+z*h+x*j-y*i)
def inv(x):
    return (x[0],-x[1],-x[2],-x[3])
def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))
def scale(s,a):
    return tuple(s*x for x in a)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def word(w):
    u=idq
    for x in w:
        u=mul(u,x)
    return u
def gradient(w):
    v=word(w)
    g=sub(idq,scale(v[0],v))
    return [mul(mul(inv(word(w[:i])),g),inv(word(w[i+1:]))) for i in range(len(w))]
def discrepancy(x,y):
    a,b=word(x),word(y)
    d=dot(sub(a,b),sub(a,b))
    m=len(x)//2
    if not m: return d
    return d+discrepancy(x[:m],y[:m])+discrepancy(x[m:],y[m:])
def inner(A,B):
    return sum(dot(a,b) for a,b in zip(A,B))
def checks():
    alphabet=[idq,scale(-1,idq)]
    for a,b,c in [(0,1,1),(3,4,5),(5,12,13)]:
        for i in range(1,4):
            alphabet.append(tuple(F(a if j==0 else b if j==i else 0,c) for j in range(4)))
    rng=Random(348102)
    tests=missing=0
    for R in list(range(1,10))+[11,16,17]:
        for _ in range(18):
            x,y=([rng.choice(alphabet) for _ in range(R)] for j in range(2))
            D=[sub(a,b) for a,b in zip(x,y)]
            E=discrepancy(x,y)
            f,h=word(x)[0],word(y)[0]
            X,Y=gradient(x),gradient(y)
            assert inner(X,X)==R*(1-f*f)
            assert inner(Y,Y)==R*(1-h*h)
            assert 2*abs(f-h-inner(X,D))<=E
            assert 2*abs(f-h-inner(Y,D))<=E
            G=[sub(a,b) for a,b in zip(X,Y)]
            assert abs(inner(G,D))<=E
            for t in (F(1,100),F(-1,7)):
                z=[sub(a,scale(t,b)) for a,b in zip(D,G)]
                assert inner(z,z)>=inner(D,D)-2*abs(t)*E
                tests+=1
                missing+=inner(z,z)<inner(D,D)
    print('tangent Gaussian shifts, losses if dropping the defect',tests,missing)

if __name__=='__main__': checks()
