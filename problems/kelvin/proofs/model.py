"""Exact topology and displacement spaces for the quadratic fan model.

A node carries a free vector at a junction, a transverse increment at the
middle of a junction curve, or a normal increment inside a film.
"""
from curved import *
from math import gcd
from functools import cached_property
def normalize(x):
    m=max(map(abs,x))
    return tuple(F(a,m) for a in x)
def plus3(x,y):return tuple(a+b for a,b in zip(x,y))
def scaled(x,s):return tuple(y*s for y in x)
def half(x,y):return tuple((a+b)//2 for a,b in zip(x,y,strict=True))
def iv(x):
    v=[a*lcm(*(t.denominator for t in x)) for a in x]
    return tuple(int(a//gcd(*map(int,v))) for a in v)
eye=((1,0,0),(0,1,0),(0,0,1))
def independent(L):
    keep=[]
    for v in L:
        if not any(v):continue
        if not keep or len(keep)==1 and any(cross(v,keep[0])) or len(keep)==2 and det(*keep,v)!=0:keep.append(v)
    return keep
def swap(tag):return reverse(tag)
def facekey(k):
    x,N=k[:2]
    r=reverse(k)
    return (x,N) if x<r[0] else r[:2]
def signmap(g,is_reverse=False):
    return [0,2,1,5,4,3] if (sign(*g[:2])<0)^is_reverse else list(range(6))
def rotkey(k,g,m):
    return tuple((v+g[2][0]*m)%(2*m) for v in ortho(g,k))
class Model:
    def __init__(self):
        self.M=m=lcm(*(v.denominator for r in skeleton().values() for x in r for v in x),2)*2
        self.nodes={};self.tri={};self.faces=defaultdict(set);self.centers={}
        corners=defaultdict(set);verts=set()
        self.base={}
        for tag,(C,A,B) in skeleton().items():
            origin=scaled(tag[0],m//2)
            c,a,b=[plus3(tuple(int(x*m) for x in s),origin) for s in (C,A,B)]
            U=[c,a,b,half(c,a),half(a,b),half(b,c)]
            t=[tuple(v%(2*m) for v in k) for k in U]
            self.tri[tag]=t
            self.base[tag]=[tuple(F(v-u,m) for u,v in zip(origin,k)) for k in U]
            self.faces[facekey(tag)].update(t)
            self.centers[facekey(tag)]=t[0]
            corners[t[0]].add(t[1])
            verts.update(t[1:3])
        def add(k,frame,parents):
            if k in self.nodes:
                assert parents==self.nodes[k][1] and len(frame)==len(self.nodes[k][0])
                return
            self.nodes[k]=frame,parents
        for k in verts:add(k,eye,{})
        assert len(verts)==46
        for tag,t in self.tri.items():
            x,N=tag[:2];c,a,b,ca,ab,bc=t
            n=[scaled(N,F(1,2))]
            y={k:F(1,len(corners[c])) for k in corners[c]}
            add(c,n,y)
            for u,k in [(ca,a),(bc,b)]:
                z={w:h/2 for w,h in y.items()};z[k]+=F(1,2)
                add(u,n,z)
            d=iv(sub(self.base[tag][1],self.base[tag][2]))
            u=next(cross(d,e) for e in eye if any(cross(d,e)))
            add(ab,[normalize(u),normalize(cross(d,u))],{a:F(1,2),b:F(1,2)})
        self.labels=[(k,l) for k in sorted(self.nodes) for l in range(len(self.nodes[k][0]))]
        self.lookup={q:i for i,q in enumerate(self.labels)}
        self.byface={k:[i for i,(u,a) in enumerate(self.labels) if u in s] for k,s in self.faces.items()}
        self.bycell=[]
        for x in O:
            kk=[k for k in self.faces if x==k[0] or x==tuple((j+v)%4 for j,v in zip(*k))]
            self.bycell.append(sorted({i for k in kk for i in self.byface[k]}))
        assert len(self.faces)==54 and len(self.nodes)==468 and len(self.labels)==652
        assert list(map(len,self.bycell))==[192]*2+[230]*6
        self.invariants=[]
        seen=set()
        for k in sorted(self.nodes):
            if k in seen:continue
            mats=defaultdict(list)
            for g in GROUP:mats[rotkey(k,g,m)].append(g)
            seen.update(mats)
            B=self.nodes[k][0]
            allowed=independent([tuple(sum(w) for w in zip(*(ortho(g,v) for g in mats[k]))) for v in B])
            for u in allowed:
                v=normalize(u)
                self.invariants.append({w:ortho(G[0],v) for w,G in mats.items()})
        assert len(self.invariants)==13
        # Each half fan has an image of one of the eight representatives,
        # possibly with the two complementary chambers exchanged.
        self.reps=[];self.mult=[];self.images={}
        for tag in sorted(skeleton()):
            if tag in self.images:continue
            assert tag[0] in O[:2] or reverse(tag)[0] not in O[:2]
            count=len(self.images);idx=len(self.reps)
            self.reps.append(tag)
            for g in GROUP:
                u=move(g,tag)
                for rev,w in [(False,u),(True,reverse(u))]:
                    self.images[w]=(idx,g,rev)
            self.mult.append((len(self.images)-count)//2)
        assert len(self.reps)==8 and sum(self.mult)==276
        self.I=[self.inverse_shape(t,True) for t in self.reps]
    def inverse_shape(self,tag,symmetric=False):
        """Rows of the map from displacements to coordinates in C,A,B,CA,AB,BC order."""
        L=[]
        for k in self.tri[tag]:
            basis,parents=self.nodes[k]
            R=[{} for _ in range(3)]
            for h,b in [(k,1)]+list(parents.items()):
                if symmetric:items=((j,f[h]) for j,f in enumerate(self.invariants) if h in f)
                else:items=((self.lookup[h,j],v) for j,v in enumerate(self.nodes[h][0]))
                for j,v in items:
                    for r,x in zip(R,v):
                        if x:r[j]=r.get(j,0)+b*x
            L.extend(R)
        return L
    def positions(self,tag,z):
        T=self.I[self.reps.index(tag)]
        return [tuple(v+sum(b*z[h] for h,b in r.items()) for v,r in zip(X,T[3*j:3*j+3])) for j,X in enumerate(self.base[tag])]
    def check(self):
        # Verify all frames and the 13-dimensional fixed subspace exactly.
        for h,(B,P) in self.nodes.items():
            for g in GROUP:
                k=rotkey(h,g,self.M)
                D,Y=self.nodes[k]
                assert {rotkey(j,g,self.M):v for j,v in P.items()}==Y
                assert len(independent(list(D)+[ortho(g,v) for v in B]))==len(B)
                for v in self.invariants:
                    assert ortho(g,v.get(h,ZERO))==v.get(k,ZERO)
        for tag,(idx,g,rev) in self.images.items():
            T=self.reps[idx]
            for k,l in zip(self.tri[T],signmap(g,rev)):
                assert self.tri[tag][l]==rotkey(k,g,self.M)
if __name__=='__main__':
    m=Model();m.check();print(m.M,m.mult,len(m.labels))
