"""Exact checks for spin-reversed transition amplitudes on incident pairs."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
import json
from math import comb,prod
from pathlib import Path
from pair import group,translate
from three import check,ops


@cache
def words(n):
    return tuple(combinations_with_replacement(range(5),n))


@cache
def key(groups):
    # The same permutation of the three equal-pair types acts on every group.
    t=tuple(w.count(4) for w in groups)
    if sum(t)%2:
        return None
    return t+tuple(sorted(tuple(w.count(i) for w in groups) for i in (1,2,3)))


def weight(k,j):
    return sum(k[:-3])+sum(sum(w) for i,w in enumerate(k[-3:]) if i!=j)


def coefficient(n,j,u):
    return sum((-1)**l*comb(u,l)*comb(n-u,j-l)*3**(j-l) for l in range(j+1))


@cache
def splitrow(ns,tag,out):
    check(tag in ('A','D','S') and len(out)==len(ns) and
          all(0<=i<=n for i,n in zip(out,ns)),'split label')
    # For S and D the coefficients are multiplied by 128.
    h={}
    for w in product(*(range(n+1) for n in ns)):
        a=prod(comb(n,k)*3**k for n,k in zip(ns,w))
        b=3*prod(coefficient(n,j,u) for n,j,u in zip(ns,out,w))
        v={'A':int(w==out),'D':b-128*int(w==out),'S':(-1)**sum(w)*b}[tag]
        if v:
            h[key(tuple((1,)*u+(0,)*(n-u) for u,n in zip(w,ns)))]=a*v
    return h


def add_equation(row,ns,name,c,pure):
    mode=name[0]
    digits=tuple(map(int,name[1:]))
    check(len(digits)==7 and all(i in range(5) for i in digits),'equation word')
    w=sum(x in (1,2,4) for x in digits)
    check((mode=='e' and w<=2) or (mode=='s' and pure and w==0),'equation support')
    seq=[]
    for n in ns:
        seq.append(digits[:n])
        digits=digits[n:]
    if mode=='e':
        row[key(tuple(seq))]-=128*c
    for pieces in product(*(translate(w).items() for w in seq)):
        part,z=zip(*pieces)
        v=3*c*prod(z)
        if mode=='s':
            # Spin reversal of slot 1, with type 2 omitted from its support.
            v*=(-1)**sum(i in (1,3,4) for t in part for i in t)
        row[key(part)]+=v


@cache
def entries(g,flip,n,r,k):
    # Index the local matrix entries by the two basis coordinates.
    l=r-2*k+1
    s=group(g,flip,n,r,k)
    return tuple((i*l+j,tuple(m.items())) for (i,j),m in s.items() if m)


def contract(ns,rk,g,flip,tensor,weight0,row,label=key):
    # Successively contract one group at a time, last group fastest.
    def step(j,prefix,M):
        n=ns[j]
        r,k=rk[j]
        l=r-2*k+1
        q=len(M)//l**2
        matrices={}
        for a,terms in entries(g,flip,n,r,k):
            t=M[a*q:(a+1)*q]
            if not any(t):
                continue
            for w,b in terms:
                v=matrices.get(w)
                if v is None:
                    matrices[w]=[b*x for x in t]
                else:
                    for h,x in enumerate(t):
                        v[h]+=b*x
        if j+1==len(ns):
            check(q==1,'incomplete contraction')
            for w,v in matrices.items():
                if v[0]:
                    row[label(prefix+(w,))]+=v[0]*weight0
        else:
            for w,v in matrices.items():
                step(j+1,prefix+(w,),v)
    step(0,(),tensor)


def add_test(row,ns,lab,z,c):
    tag=lab[0]
    check(c>0,'nonpositive test weight')
    if tag in ('A','D','S'):
        check(z==[1],'square scale')
        for k,v in splitrow(ns,tag,tuple(lab[1:])).items():
            row[k]+=c*v
        return
    check(tag in ops and len(lab)==2*len(ns)+1,'positive test')
    rk=list(zip(lab[1::2],lab[2::2]))
    check(all(0<=2*k<=r<=n for n,(r,k) in zip(ns,rk)),'group size')
    dims=[r-2*k+1 for r,k in rk]
    check(prod(dims)==len(z) and all(type(v) is int for v in z),'vector')
    def index(v):
        t=0
        for i,n in zip(v,dims):
            t=n*t+i
        return t
    tensor=[]
    for pos in product(*(range(n*n) for n in dims)):
        u,v=zip(*(divmod(a,n) for a,n in zip(pos,dims)))
        tensor.append(z[index(u)]*z[index(v)])
    for b,g in ops[tag]:
        contract(ns,rk,g,tag!='a',tensor,b*c,row)


def incidence():
    # Twice S_11 with the first qubit distinguished.
    for a,b in product(range(2),range(7)):
        d=128*int(a+b==0)
        def D(i,j):
            return 3*coefficient(1,i,a)*coefficient(6,j,b)-128*int((a,b)==(i,j))
        def S(i,j):
            return (-1)**(a+b)*3*coefficient(1,i,a)*coefficient(6,j,b)
        r=3*d-6*D(0,0)-2*D(0,1)-2*D(0,2)+2*S(0,1)
        r+=128*{(0,1):1,(0,2):1,(1,0):9,(1,1):3,(1,2):3}.get((a,b),0)
        check(r==2*S(1,1),'incidence identity')


def verify(ns,pure,data,num,den):
    check(tuple(data['split'])==ns and data['pure']==pure,'hypotheses')
    D=int(data['den'])
    check(D>0 and D%128==0,'normalization')
    row=Counter()
    for key0,v in splitrow(ns,'S',(1,1)+(0,)*(len(ns)-2)).items():
        row[key0]-=v*(D//128)
    for l,z,c in data['tests']:
        add_test(row,ns,l,z,int(c))
    for name,c in data['eq']:
        add_equation(row,ns,name,int(c),pure)
    valid={key(t) for t in product(*(words(n) for n in ns))}-{None}
    row.pop(None,None)
    check(set(row)<=valid,'unexpected coordinate')
    if pure:
        valid={k for k in valid if all(weight(k,j) not in (1,2) for j in range(3))}
    k=key(tuple((0,)*n for n in ns))
    constant=row[k]
    rest=sum(abs(row[q]) for q in valid-{k})
    lower=-constant-rest
    print(ns,'pure' if pure else 'general',len(valid),'variables',len(data['tests']),
          'tests',len(data['eq']),'equations. Lower',lower,'/',D,flush=True)
    check(lower*den>num*D,'lower bound')


def main():
    incidence()
    print('All 14 columns of the incidence identity verified.',flush=True)
    for file,ns,pure,a,b in TESTS:
        data=json.loads(Path(__file__).with_name(file+'.json').read_text())
        verify(ns,pure,data,a,b)


TESTS=[("spinall",(1,6),False,150064,100000),
       ("spinfour",(1,4,2),False,15571,100000),
       ("spinthree",(1,3,3),True,22313,1000000)]

if __name__=='__main__':
    main()
