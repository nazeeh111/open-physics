"""A ray in one of the nine symmetry planes of the cube."""
from math import gcd,isqrt
from collections import Counter,defaultdict
import sys
O=((1,0,0),(0,1,0),(0,1,1),(1,0,1),(1,1,0),(1,-1,0))
def dot(x,y):return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]
def cross(x,y):return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
def norm(v):
 d=gcd(*v)
 if not d:return (0,)*len(v)
 if next(q for q in v if q)<0:d=-d
 return tuple(a//d for a in v)
def proj(p,v):return tuple(a*dot(p,p)-b*dot(p,v) for a,b in zip(v,p))
def basis(p):
 x=next(a for a in ((1,0,0),(0,1,0),(0,0,1)) if not dot(p,a))
 return x,cross(p,x)
G=[[j for j,q in enumerate(O)if j!=i and dot(p,q)]for i,p in enumerate(O)]
def words(h):
 stats=Counter()
 forms=defaultdict(set)
 def rec(i,r,u,v,path):
    j=path[-1]
    if i in G[j]:
        x,y=basis(O[i])
        a,b,c=norm((dot(x,u),dot(y,u)+dot(x,v),dot(y,v)))
        d=b*b-4*a*c
        name='neg'if d<0 else 'constant' if not (b or c)and a else 'identity' if not (a or b or c) else 'rational' if isqrt(d)**2==d else 'quadratic'
        stats[len(path),name]+=1
        if d>=0:forms[i,a,b,c].add(path)
    if r:
        for k in G[j]:rec(i,r-1,proj(O[k],u),proj(O[k],v),path+(k,))
 for i,p in enumerate(O):rec(i,h-1,*basis(p),(i,))
 print('words',sum(stats.values()),sorted(stats.items()),'forms',len(forms),flush=True)
 return forms
if __name__=='__main__':
 forms=words(int(sys.argv[1]))
 for (i,a,b,c),Q in forms.items():
    if not(a or b or c):print(i,len(Q),min(Q))
