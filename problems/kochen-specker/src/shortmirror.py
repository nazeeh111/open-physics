"""Are at most seven free binary pairs ever inconsistent?"""
from collections import Counter
import sys
from math import isqrt
from planes9 import O, G, basis, words, dot, cross, norm, proj
if not __debug__:raise SystemExit("Use assertions.")
from time import monotonic
Z=(0,0,0)
def generic(v):
   a,b,c=sorted(map(abs,norm(v)))
   return c>1 and (a,b,c)!=(1,1,2)
def solve(limit):
   stats=Counter()
   forms=words(limit)
   def tryone(path,poly,initial):
       a,b,c=poly
       def perp(v,w):
           x,y=v;u,z=w
           A=dot(x,u)
           if not c:return not A
           C=dot(y,z)
           return A*c==C*a and (dot(x,z)+dot(y,u))*c==C*b
       def turn(i,v):
           return tuple(cross(O[i],q)for q in v)
       def step(i,v):
           return tuple(proj(O[i],q)for q in v)
       def allowed(i,v):
           return c or (generic(v[0]) and generic(cross(O[i],v[0])))
       def locate(acc,i,w):
           for t,v in acc:
               if t==i:
                  if perp(v,w):return -1
                  if perp(turn(i,v),w):return 1
           return 0
       L=[]
       for i in path:
           x=step(i,L[-1][1]) if L else initial
           if not allowed(i,x) or locate(L,i,x):return
           L.append((i,x))
       assert perp(initial,L[-1][1])
       stats['one',len(path)]+=1
       # If the whole system contradicts the opposite initial mark, a
       # series of implications from it reaches an earlier complement.
       selected=[(path[0],turn(path[0],initial))]
       def go(rem):
           i,current=selected[-1]
           stats['paths']+=1
           if any(perp(current,w) for t,w in selected[:-1]):
               print('FOUND',path,poly,initial,L,selected,flush=True)
               raise AssertionError("Inconsistency")
           for j in G[i]:
               q=step(j,current)
               if not allowed(j,q):continue
               if locate(selected,j,q):continue
               cost=int(not locate(L,j,q))
               if cost>rem:continue
               selected.append((j,q))
               go(rem-cost)
               selected.pop()
       go(limit-len(path))
   for z,((i,a,b,c),L) in enumerate(forms.items()):
       assert a or b or c
       u,v=basis(O[i])
       d=b*b-4*a*c;w=isqrt(d)
       if not c or d==w*w:
           roots=set()
           if not c and b:roots.add((-a,b))
           if c:
               roots.add((-b+w,2*c));roots.add((-b-w,2*c))
           for numerator,den in roots:
               x=norm([den*y+numerator*q for y,q in zip(u,v)])
               for P in L:tryone(P,(0,0,0),(x,Z))
       else:
           for P in L:tryone(P,(a,b,c),(u,v))
       if z%200==0:print(z,stats,round(monotonic()-start,1),flush=True)
   assert limit==7 and len(forms)==1001 and stats['paths']==16722
   assert sum(stats['one',i] for i in range(2,8))==4166
   print('Complete',stats)
if __name__=='__main__':
   start=monotonic()
   solve(int(sys.argv[1]))
