"""Independent integer audit. Pipe checks/support.json to standard input."""
import sys, json
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations, product, groupby, combinations
from math import comb, gcd
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run the audit with assertions enabled")
D = json.load(sys.stdin)
assert D["rank"] == 5 and D["coeff"] == [1,1] and type(D["scale"]) is int and D["scale"] > 0
# Monomial index with four base-8 digits counting nonempty local symbols.
M = [0,1,8,64,512]
def word(s): return sum(M[int(x)] for x in s)
def moment(tags, h, t):
    return t, tuple(sorted((tag if w else 'P', w) for tag,w in zip(tags, h)))
def weights(m):
    a,b,c,t = [(m//u)%8 for u in M[1:]]
    return a+b+t,a+c+t,b+c+t
words = [sum(x) for x in combinations_with_replacement(M,7) if sum(x)//512%2==0]
keys = {moment(z, weights(m), m//512) for z in product("PXQ",repeat=3) for m in words}
assert len(keys)==995
e = moment("PPP",(0,0,0),0)
@cache
def mult(tags,m):
    if m//512%2: return ()
    h = weights(m)
    def expand(tag,w):
        return dict(P=[('P',3)],X=[('X',5)],Q=[('Q',66)],S=[('Q',66),('P',-3)],
                    I=[('P',128)]*(w==0),T=[('X',-5),('Q',-66)]+[('P',128)]*(w==0))[tag]
    return tuple((moment((u,v,w),h,m//512),a*b*c)
                 for (u,a),(v,b),(w,c) in product(*(expand(t,i) for t,i in zip(tags,h))))
def acc(dest,tags,m,q):
    for k,p in mult(tags,m): dest[k]+=p*q
def normalize(row):
    g = gcd(*row.values())
    assert g>0
    return {k:x//g for k,x in row.items() if x}
def add(dest,row,c):
    for k,v in row.items(): dest[k]+=v*c

# Signed permutation matrices from bitwise Pauli actions. For XYZ subtract
# the factor i from Y so the fourth nonidentity letter is real.
bit = list(product((0,1),repeat=3))
def pauli(s,prefactor=1):
    scale = (-1)**(s.count("Y")//2)*prefactor
    out = defaultdict(int)
    for col in bit:
        row = tuple(b ^ (a in 'XY') for a,b in zip(s,col))
        out[row,col] = scale*(-1)**sum(b for a,b in zip(s,col) if a in 'YZ')
    return out
rep = [pauli(s) for s in ("III","XXI","XIX","IXX","XYZ")]
L = [rep[0]]+[defaultdict(int) for _ in range(4)]
for i,s in enumerate(('aaI','aIa','Iaa'),1):
    for a in 'XYZ': add(L[i],pauli(s.replace('a',a)),1)
for perm in permutations('XYZ'):
    add(L[4],pauli(perm),1 if ''.join(perm) in ('XYZ','YZX','ZXY') else -1)
def entry(A,i,k,p,spin):
    sign = 1
    if spin:
        sign = (-1)**(i[0]+k[0])
        i,k = (1-k[0],*i[1:]),(1-i[0],*k[1:])
    return sign*A.get((i,tuple(k[j] for j in p)),0)
ident,swap,far,left,right = (0,1,2),(1,0,2),(2,1,0),(1,2,0),(2,0,1)
def factor(r,A):
    q,t = divmod(sum(v*entry(A,i,k,swap,False) for (i,k),v in r.items()),4)
    assert t==0
    return q
F = [[factor(R,A) for A in L] for R in rep]
print("swap",F)
def eq(tags,s):
    a,b,c=tags
    assert a in "PXST" and b in "PXST" and c in "PXQ" and len(s)==7
    m=word(s)
    h=weights(m)[0]
    assert h==0 or (a==b=='P' and h<=2) or (a=='P' and b in 'XT' and h==1)
    out=defaultdict(int)
    tab={0:3 if a==b=='P' else 1}
    for t in s:
        nxt=defaultdict(int)
        for ind,val in tab.items():
            for n,x in zip(M,F[int(t)]):
                if x: nxt[ind+n]+=x*val
        tab=nxt
    for n,q in tab.items(): acc(out,tags,n,q)
    if a==b=='P': acc(out,tags,m,-128)
    elif a==b: acc(out,'I'+b+c,m,-1)
    return normalize(out)

# Contract by sweeping sites. For each antisymmetric pair, branch on
# both input choices in the first site, then complement each in the second.
f = [{bit[1]:1,bit[2]:-1},{bit[1]:1,bit[2]:1,bit[4]:-2},{bit[0]:1}]
@cache
def test(p,spin,r,j):
    G = {(x,y):[(m,q) for m,A in zip(M,L)
                 if (q:=sum(a*b*entry(A,i,k,p,spin)
                            for i,a in f[x].items() for k,b in f[y].items()))]
         for x,y in product(range(3),repeat=2)}
    tab={(0,0,0):1}
    for site in range(7-j):
        nxt=defaultdict(int)
        pair=site<j
        active=site<r-j
        opts=list(product(range(2),repeat=2)) if active else [(2,2)]
        for x,y in opts:
            ext = G[1-x,1-y] if pair else [(0,1)]
            for u,v in G[x,y]:
                for m,n in ext:
                    dq=v*n*((-1)**(x+y) if pair else 1)
                    dx,dy=(x,y) if active and not pair else (0,0)
                    for (a,b,w),q in tab.items(): nxt[a+dx,b+dy,w+u+m]+=q*dq
        tab={k:q for k,q in nxt.items() if q}
    return [(a,b,w,q) for (a,b,w),q in tab.items() if w//512%2==0]
def pieces(name):
    tag,s=name[0],name[1:]
    if tag=='m': yield s,ident,1,0,0
    elif tag=='q': yield s if len(s)==3 else s+s[-1],ident,1,0,0
    elif tag=='c':
        for i,a in enumerate("PXQ"):
            for k,b in enumerate("PXQ"): yield b+a+s,swap,1,i,k
    else:
        d={'P':3,'X':5}[s[0]]
        if tag=='b':
            yield s[0]+s,ident,d,0,0
            yield s[0]+s,swap,-1,0,0
        else:
            assert tag=='t' and len(s)==1
            for p,t in [(ident,d*d-1),(swap,-d),(far,-d),(left,1),(right,1)]:
                yield s*3,p,t,0,0
def block(name,r,j):
    H=defaultdict(lambda:defaultdict(int))
    assert 0<=2*j<=r<=7
    n=1+r-2*j
    for tags,p,t,i,k in pieces(name):
        assert len(tags)==3 and all(x in 'PXQST' for x in tags)
        for a,b,w,q in test(p,name[0]!='m',r,j): acc(H[n*i+a,n*k+b],tags,w,q*t)
    return [(a,b,[(k,v) for k,v in row.items() if v]) for (a,b),row in H.items()]
def probe(H,z,n,reverse=False):
    out=defaultdict(int)
    for a,b,row in H:
        if reverse: a,b=a%n+b//n*n,b%n+a//n*n
        c=z[a]*z[b]
        if c:
            for k,v in row: out[k]+=v*c
    return normalize(out)

# Count commutation signs literally against a prefix of Z's.
total=defaultdict(int)
def coeff(s,h):
    return sum((-1)**sum(site<h and axis!='Z' for site,axis in zip(sites,axes))
               for sites in combinations(range(7),s) for axes in product('XYZ',repeat=s))
for h in range(8):
    for a,s,w in [('P',2,3),('Q',1,66)]:
        total[moment(a+'XP',(h,h,0),0)] -= D['scale']*w*comb(7,h)*3**h*coeff(s,h)
assert total[e]==-1953*D['scale']
odd=defaultdict(int)
wrong=defaultdict(int)
for tags,s,c in D['equations']:
    assert type(c) is int
    row=eq(tags,s)
    add(total,row,c)
    if s.count('4')%2: add(odd,row,-c)
for (name,r,j),rows in groupby(sorted(D['positive']),key=lambda x:tuple(x[:3])):
    H=block(name,r,j)
    n=1+r-2*j
    for _,_,_,z,c in rows:
        assert type(c) is int and c>0 and all(type(t) is int for t in z)
        assert len(z)==n*(3 if name[0]=='c' else 1)
        V=probe(H,z,n)
        add(total,V,c)
        if name[0]=='c':
            add(wrong,V,-c)
            add(wrong,probe(H,z,n,True),c)
assert set(total)<=keys
def bound(row):
    return row[e],sum(abs(v) for k,v in row.items() if k!=e)
c,R=bound(total)
den=128*D['scale']
print("coordinates, equations, probes",len(keys),len(D['equations']),len(D['positive']))
print("constant, radius, denominator",c,R,den)
print("guaranteed energy >=",Fraction(-c-R,den))
assert (c,R)==(D['value'],D['radius']) and -c*10**6>52*den and R*10**8<21*den
assert -20000*(c+R)>den
for label,delta in [('drop odd outputs',odd),('reverse stacked labels',wrong)]:
    add(delta,total,1)
    v,r=bound(delta)
    print(label,"new radius",r)
    assert -20000*(v+r)<=den
print("spectral denominator",10000+2*20000*(210000+210*10000))
