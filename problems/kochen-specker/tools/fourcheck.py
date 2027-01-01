"""Independent proof checks in the squared cosine parameter T."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import comb
from pathlib import Path
import json
if not __debug__:raise SystemExit("Assertions required")
def cubic(t):return ((18225*t-28674)*t+10449)*t-1024
l,h=Q(31122,100000),Q(31123,100000)
assert cubic(l)>0>cubic(h) and 54675*h*h-57348*l+10449<0
for k in range(120):
    m=(l+h)/2
    if cubic(m)>0:l=m
    else:h=m
assert cubic(l)>0>cubic(h)
# Polynomials in T, least significant coefficient first.
Z=tuple([Q(0)]*3)
U=(Q(1),Q(0),Q(0))
T=(Q(0),Q(1),Q(0))
def linear(*args):
    return tuple(sum(Q(k)*v[j] for k,v in args) for j in range(3))
def times(*args):
    out=U
    for a in args:
        w,x,y=out;u,v,z=a
        b0=w*u;b1=w*v+x*u;b2=w*z+x*v+y*u;b3=x*z+y*v;b4=y*z
        for q in (b4,):
            b1+=q*1024/18225;b2-=q*10449/18225;b3+=q*28674/18225
        out=(b0+b3*1024/18225,b1-b3*10449/18225,b2+b3*28674/18225)
        assert all(isinstance(i,Q) for i in out)
    return out
def low(p):return sum(c*(l if c>=0 else h)**i for i,c in enumerate(p))
def high(p):return -low(linear((-1,p)))
X=linear((Q(10125,6784),times(T,T)),(Q(8595,6784),T),(-Q(512,6784),U))
assert Q(4633993,10**7)<low(X)<high(X)<Q(4633994,10**7)
X2=times(X,X)
assert linear((16,times(X2,X)),(-60,X2),(33,X),(-4,U))==Z
assert linear((16,U),(124,X),(-16,X2),(-225,T))==Z
Y=linear((-Q(9,5),X2),(Q(81,40),X),(-Q(1,10),U))
assert times(Y,linear((1,U),(-1,T)))==T and low(Y)>Q(9,20)
# Differentiate in Y. On x in [0,1/2] or [1/2,1] the four
# coefficients of the shifted derivative are positive in Bernstein form.
def convolution(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c
def add(*args):
    r=[Q(0)]*max(len(v) for q,v in args)
    for q,v in args:
        for i,w in enumerate(v):r[i]+=q*w
    return r
def power(p,k):
    v=[Q(1)]
    for _ in range(k):v=convolution(v,p)
    return v
a=Q(9,20)
P=[1+4*a,-3,6]
B=[0,-1,2]
L=[1,2,-3]
K=add((1,[0,0,1]),(-1,power(B,2)))
coeffs=[]
for i in range(1,5):
    v=add((comb(3,i-1)*4**(i-1),power(P,4-i)),(a*comb(3,i)*4**i,power(P,max(3-i,0))))
    if i==1:v=add((1,v),(-54*a,L),(-27,convolution(B,L)),(-27,K))
    if i==2:v=add((1,v),(-27,L))
    coeffs.append(v)
for half in [0,1]:
    for v in coeffs:
        z=add(*[(c,power([Q(half,2),Q(1,2)],i)) for i,c in enumerate(v)])
        assert len(z)<=7
        for i in range(7):
            assert sum(z[j]*Q(comb(i,j),comb(6,j)) for j in range(min(len(z),i+1)))>0
# Build coefficients of F(Y,x) directly in Q[T] and divide twice.
V=[Z]*7
for k in range(4):
    for i,w in enumerate(power([1,-3,6],3-k)):
        V[i]=linear((1,V[i]),(comb(3,k)*4**k*w,times(*([Y]*(k+1)))))
for p,b in ((L,times(Y,Y)),(K,Y),(convolution(B,L),Y),(convolution(B,K),U)):
    for i,w in enumerate(p):V[i]=linear((1,V[i]),(-27*w,b))
for _ in range(2):
    for i in range(len(V)-1,0,-1):V[i-1]=linear((1,V[i-1]),(1,times(V[i],X)))
    assert V[0]==Z;V=V[1:]
assert all(low(v)>n for v,n in zip(V,[20,-54,206,-180,313]))
print("Both divisions exact. All 56 positive Bernstein tests and five quartic bounds passed.")
def decode(row):
    a,b,c=map(Q,row)
    return linear((a,U),(b,X),(c,X2))
j=json.loads(Path("cert/four.json").read_text())
g=list(map(decode,j['metric']))
assert len(g)==3 and min(map(low,g))>0
R=[[decode(v) for v in row] for row in j['rays']]
assert len(R)==14 and all(len(p)==3 for p in R)
def pair(i,j):return linear(*[(1,times(w,a,b)) for w,a,b in zip(g,R[i],R[j])])
norm=[pair(i,i) for i in range(14)]
assert min(map(low,norm))>0
E=set()
for i,k in combinations(range(14),2):
    p=pair(i,k)
    if p==Z:E.add((i,k))
    else:assert low(p)>0 or high(p)<0
    assert low(linear((1,times(norm[i],norm[k])),(-1,times(p,p))))>0
assert times(pair(0,1),pair(0,1))==times(T,norm[0],norm[1])
H={w for w in combinations(range(14),3) if all(e in E for e in combinations(w,2))}
assert len(E)==21 and len(H)==4 and set(map(tuple,j['edges']))==E and set(map(tuple,j['bases']))==H
mark={0,1}
for b in (2,5,8,11):
    assert (b,b+1,b+2) in H
    assert all(any((x,v) in E for x in mark) for v in (b+1,b+2))
    mark.add(b)
assert (8,11) in E
seeds=set()
for w in product((0,1),repeat=14):
    if all(not(w[u] and w[v]) for u,v in E) and all(sum(w[i] for i in h0)==1 for h0 in H):
        seeds.add(w[:2])
assert seeds=={(0,0),(0,1),(1,0)}
print("Independent check of 14 rays, all 91 pairs, all 364 triples, 16384 assignments and the four steps passed.")
