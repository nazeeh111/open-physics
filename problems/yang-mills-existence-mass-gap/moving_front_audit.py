"""Tests of the temporal frame change, signs and limiting powers on one SU(2) link."""
from math import sin, cos, sqrt, log
from random import Random

rng=Random(1281)
one=(1.,0.,0.,0.)
def add(*a):
    return tuple(map(sum,zip(*a)))
def mul(a,b):
    u,x,y,z=a
    v,d,e,f=b
    return (u*v-x*d-y*e-z*f,u*d+x*v+y*f-z*e,
            u*e-x*f+y*v+z*d,u*f+x*e-y*d+z*v)
def prod(*args):
    x=one
    for q in args:
        x=mul(x,q)
    return x
def scale(c,x):
    return tuple(c*y for y in x)
def inv(a):
    return (a[0],-a[1],-a[2],-a[3])
def minus(x,y):
    return add(x,scale(-1.,y))
def norm(x):
    return sqrt(sum(t*t for t in x))
def exp(v):
    s=norm(v)
    return add((cos(s),0.,0.,0.),scale(sin(s)/s,v)) if s else one
def vec():
    return (0.,*(rng.uniform(-.75,.75) for _ in range(3)))
def randg():
    return exp(vec())
def act(h,x):
    return prod(h[0],x,inv(h[1]))
def distance(a,b):
    return norm(minus(a,b))
def adj(g,v):
    return prod(g,v,inv(g))
def compose(h,q):
    return tuple(mul(x,y) for x,y in zip(h,q))
def flip(h):
    return tuple(map(inv,h))

count=0
wrong=0
for K in (2,3,4,7):
    for orientation in (-1,1):
        for rep in range(5):
            g=(randg(),randg())
            W=[(vec(),vec()) for _ in range(K)]
            step=[(randg(),randg()) for _ in range(K)]
            U=[vec() for _ in range(K)]+[(0.,0.,0.,0.)]
            Y=[(0.,0.,0.,0.)]+[vec() for _ in range(K)]
            A=randg()
            err=[]
            neg=[]
            for scale0 in (1/128,1/256,1/512):
                h=(one,one)
                rec=h
                mods=[]
                orig=[]
                changes=[]
                for t in range(K):
                    raw=step[t]
                    b=raw if orientation==1 else flip(raw)
                    frame=g if t==0 else h
                    V=tuple(exp(scale(scale0,w)) for w in W[t])
                    c=compose(flip(frame),compose(V,compose(h,b)))
                    stored=c if orientation==1 else flip(c)
                    c1=stored if orientation==1 else flip(stored)
                    old=compose(flip(rec),compose(flip(V),compose(g if t==0 else rec,c1)))
                    assert max(map(distance,old,b))<1e-12
                    rec=compose(rec,old)
                    hn=compose(h,b)
                    transformed=compose(frame,compose(c,flip(hn)))
                    assert max(map(distance,transformed,V))<1e-12
                    h=hn
                    count+=1
                rawA=[mul(exp(scale(scale0,y)),A) for y in Y]
                modA=[mul(exp(scale(scale0,u)),x) for u,x in zip(U,rawA)]
                for t in range(K):
                    ww=tuple(exp(scale(scale0,w)) for w in W[t])
                    old=prod(rawA[t+1],inv(rawA[t]))
                    new=prod(act(ww,modA[t+1]),inv(modA[t]))
                    u=minus(U[t+1],U[t])
                    w=minus(W[t][0],adj(A,W[t][1]))
                    d=minus(new,old)
                    changes.append(distance(d,scale(scale0,add(u,w))))
                    neg.append(distance(d,scale(scale0,minus(u,w)))/scale0)
                err.append(sqrt(sum(e*e for e in changes)))
            assert err[-1]<.09*err[0]
            assert max(neg)>1e-2
            wrong+=1
print(count,"temporal frame recoveries,",wrong,"wrong-sign alternatives rejected")
