"""Integer tests of the marked-axis inequality for arbitrary complex encoders."""
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product, combinations_with_replacement as cr
from math import factorial
from pathlib import Path
import json

def need(condition, message):
    if not condition:raise ValueError(message)

def pattern(p,q):
    return tuple(int(h!=0)+int(h==3) for h in (p,q,p^q))

pairs={pattern(i,j):(i,j) for i,j in product(range(4),repeat=2)}
alphabet=sorted(pairs)
marks={x:i for i,x in enumerate(alphabet)}
power=[1<<(3*i) for i in range(10)]
actions=[tuple(marks[tuple(h[i] for i in g)] for h in alphabet) for g in permutations(range(3))]

def word(n):
    return tuple(i for i in range(10) for _ in range((n>>(3*i))&7))

@cache
def key(w):
    if sum(all(alphabet[i]) for i in w)%2:return None
    return min(tuple(sorted(p[i] for i in w)) for p in actions)

def put(store,k,x):
    if k is not None and x:store[k]=store.get(k,0)+x

def product_poly(left,right):
    y={}
    for a,x in left.items():
        for b,v in right.items():put(y,a+b,x*v)
    return {a:x for a,x in y.items() if x}

@cache
def transform(w):
    total={0:1}
    for i in w:
        x,y=pairs[alphabet[i]]
        q={}
        for a in range(4):
            put(q,power[marks[pattern(a,a^x^y)]],-1 if a and x and a!=x else 1)
        total=product_poly(total,q)
    return total

def eq(w):
    need(len(w)==7 and all(t in range(10) for t in w) and
         sum(bool(alphabet[t][0]) for t in w)<=2,'high weight')
    h={}
    for k,x in transform(w).items():put(h,key(word(k)),3*x)
    put(h,key(w),-128)
    return h

def ket(p,q,x):
    # The three-qubit matrix is conj(phi(p,q)) sigma_p x sigma_q x sigma_(p+q).
    phase=0 if not p or not q or p==q else (-1 if (q-p)%3==1 else 1)
    y=x
    for v,mask in zip((p,q,p^q),(4,2,1)):
        if v in (1,2):y^=mask
        if v==2:phase+=1
        if v in (2,3) and x&mask:phase+=2
    need(phase%2==0,'imaginary matrix entry')
    return y,(-1)**((phase%4)//2)

def local(g,spin):
    t=[{} for _ in range(10)]
    positions=[(0,0)]+list(product((1,2,4),repeat=2))
    for j in range(8):
        x=sum(((j>>(2-p))&1)<<(2-i) for i,p in enumerate(g))
        for a,b in product(range(4),repeat=2):
            i,v=ket(a,b,x)
            p,q=i,j
            if spin:
                p,q=(i&3)|((j^4)&4),(j&3)|((i^4)&4)
                if (i^j)&4:v=-v
            if (p,q) in positions:
                put(t[positions.index((p,q))],power[marks[pattern(a,b)]],v)
    return [{i:x for i,x in v.items() if x} for v in t]

def change(q,g,spin):
    # Replace one of the seven formal matrix entries at a time.
    M=local(g,spin)
    z={(a,0):x for a,x in q.items()}
    for i in range(7):
        v={}
        for (a,b),x in z.items():
            j=((a&-a).bit_length()-1)//3
            for p,y in M[j].items():put(v,(a-power[j],b+p),x*y)
        z={k:x for k,x in v.items() if x}
    out={}
    for (a,b),x in z.items():
        need(a==0,'polynomial degree')
        put(out,key(word(b)),x)
    return out

def sign(g):return (-1)**sum(g[i]>g[j] for i in range(len(g)) for j in range(i+1,len(g)))

def minor(u,v):
    return {sum(power[1+3*i+j] for i,j in zip(u,w)):sign(w)*sign(v) for w in permutations(v)}

@cache
def tensor(n,dual):
    if n==0:return {((),()):{0:1}}
    def pick(i):return ((i+1)%3,(i+2)%3) if dual else (i,)
    y=defaultdict(Counter)
    for (u,v),p in tensor(n-1,dual).items():
        for a,b in product(range(3),repeat=2):
            f=(tuple(sorted(u+(a,))),tuple(sorted(v+(b,))))
            y[f].update(product_poly(p,minor(pick(a),pick(b))))
    return y

@cache
def probes(l):
    need(len(l)==3 and all(type(i) is int for i in l) and
         l[0]>=l[1]>=l[2]>=0 and sum(l)<=7,'bad diagram')
    a,b,c=l[0]-l[1],l[1]-l[2],l[2]
    basis=list(product(cr(range(3),a),cr(range(3),b)))
    f={7-sum(l):6**c*2**b}
    for _ in range(c):f=product_poly(f,minor((0,1,2),(0,1,2)))
    A,B=tensor(a,False),tensor(b,True)
    return [[product_poly(f,product_poly(A[x,y],B[u,v])) for y,v in basis] for x,u in basis]

ops={'a':[(1,(0,1,2))], 'b':[(1,(1,0,2))],
     'c':[(8,(0,1,2)),(-3,(1,0,2)),(-3,(2,1,0)),(1,(1,2,0)),(1,(2,0,1))]}

def positive(tests):
    q={x:{} for x in ops};r={}
    for lab,direction,mul in tests:
        need(type(mul) is int and mul>0,'weight')
        need(all(type(a) is int for a in direction) and any(direction),'probe vector')
        t=lab[0]
        if t=='d':
            w=tuple(map(int,lab[1]))
            need(len(w)==7 and direction==[1] and
                 any(all(alphabet[i][j]==0 for i in w) for j in range(3)),'square')
            put(r,key(w),mul)
            continue
        need(t in ops,'bad form')
        A=probes(tuple(lab[1:]))
        need(len(A)==len(direction),'probe length')
        for x,row in zip(direction,A):
            if x:
                for y,P in zip(direction,row):
                    if y:
                        m=mul*x*y
                        for k,z in P.items():put(q[t],k,m*z)
    for t,blocks in ops.items():
        for h,g in blocks:
            for k,x in change(q[t],g,t!='a').items():put(r,k,x*h)
    return r

def objective(sign):
    r={}
    if sign==-2:
        # 300*(4.7a - 2 a_parallel + 1.52z - W - 2.7 r^T B r).
        for p,n in [(1,14*1410),(3,7*810)]:
            put(r,key((0,)*6+(marks[pattern(p,p)],)),n)
        i,j,k=(marks[pattern(a,b)] for a,b in [(3,3),(3,0),(0,3)])
        put(r,key((0,)*5+(i,i)),456*21)
        put(r,key((0,)*4+(i,j,k)),-300*210)
        put(r,key((0,)*5+(j,k)),-810*42)
        return r
    single,pair=(7,6) if not sign else (264,90)
    for p,n in [(1,14),(3,7)]:
        put(r,key((0,)*6+(marks[pattern(p,p)],)),n*single)
    put(r,key((0,)*5+(marks[pattern(3,3)],)*2),21*pair)
    if sign:
        t=tuple(marks[pattern(a,b)]for a,b in [(3,3),(3,0),(0,3)])
        put(r,key((0,)*4+t),60*sign*210)
    return r

unit=(0,)*7
def verify(d,sign,record=None):
    need(type(sign)is int and sign in (-2,-1,0,1) and d.get('sign',0)==sign,'certificate sign')
    z=positive(d['tests'])
    for label,c in d['equations']:
        need(type(c) is int,'equation multiplier')
        for k,x in eq(tuple(map(int,label))).items():put(z,k,c*x)
    scale=d['scale']
    need(type(scale) is int and scale>0,'scale')
    for k,x in objective(sign).items():put(z,k,x*scale)
    if record is not None:record(z)
    constant=z.pop(unit,0)
    radius=sum(abs(x) for x in z.values())
    need((constant,radius)==(d['constant'],d['radius']),'checksum')
    # With objectives 6*(7a/6+z) or 60*(4.4a+1.5z+sign*W).
    if sign==0:need(3*(constant+radius)<10*scale,'axis bound')
    elif sign==-2:need(100*(constant+radius)<42837*scale,'mixed bound')
    else:need(5*(constant+radius)<(384 if sign==1 else 426)*scale,'cubic bound')
    return constant,radius

if __name__=='__main__':
    for name,s in [('axes',0),('minus',-1),('plus',1),('mixed',-2)]:
        d=json.loads(Path(__file__).with_name(name+'.json').read_bytes())
        print(name,verify(d,s),flush=True)
