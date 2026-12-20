"""Test four-copy inequalities with parity on six specified sites.

Coordinates on the unmarked qubit use the fourteen invariant matrices
from degree8.py. The parity sites use the bit convention in axisfour.py.
"""
from collections import Counter
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement as cr, product
import json
from math import factorial, prod
from operator import xor
from pathlib import Path
import axisfour as ax
import degree8 as four
from axisfour import G, check

BASIS = four.local_basis()
IDENTITY = (0,1,2,3)
SWAP = (0,1,3,2)


@cache
def action(g,transpose):
    inv=tuple(g.index(i) for i in range(4))
    out=[]
    for t in four.LETTERS:
        v,r=four.relabel(t,inv)
        out.append((four.LETTERS.index(v),r*(-1)**(transpose*len(t))))
    return tuple(out)


def variables():
    acts=[(ax.mapping(g,g,t),action(g,t)) for g in G for t in (0,1)]
    index={}
    reps=[]
    weight=[1,3,6,6]
    words=[]
    for v in cr(ax.LETTERS,5):
        j=reduce(xor,v)
        if j<v[-1] or j not in ax.UNITS:
            continue
        w=bytes(v+(j,))
        words.append(w)
        if (w,0) in index:
            continue
        maps=[(bytes(sorted(w.translate(m))),f) for m,f in acts]
        for h,s in enumerate(four.LETTERS):
            if (w,h) in index:
                continue
            orbit=set((x,f[h][0],f[h][1]) for x,f in maps)
            check((w,h)==min((x,t) for x,t,q in orbit),'orbit order')
            live=(w,h,-1) not in orbit
            if live:
                mul=64*factorial(6)//prod(factorial(r) for r in Counter(w).values())
                count=mul*len(orbit)
                n=16*weight[max(0,len(s)-1)]*count
                tr=16*count if h==0 and all(a%17==0 for a in w) else 0
                reps.append((w,h,n,tr))
            a=len(reps) if live else 0
            for x,t,q in orbit:
                index[x,t]=a*q
    check(len(index)==len(words)*14,'missing orbit entry')
    return index,reps,words


@cache
def right(g):
    # Eight times the coefficient matrix of right multiplication by a wire permutation.
    A=four.coeff(BASIS,four.perm(g))
    rows=[]
    for row in A:
        check(all((8*x).denominator==1 for x in row),'permutation denominator')
        rows.append(tuple((i,int(8*v)) for i,v in enumerate(row) if v))
    return rows


def low():
    keep,change=[],[]
    for a,b in product(range(4),range(8)):
        d=a.bit_count()-b.bit_count()
        if not d:
            keep.append(16*a+b)
        elif abs(d)==1:
            change.append((16*a+b,128 if d<0 else 8))
    for size in (0,2):
        n=6-size
        masks=[0]
        if not size:
            masks += [1<<i for i in range(6)]
            masks += [(1<<i)|(1<<j) for i,j in combinations(range(6),2)]
        for u,v in product(cr(keep,n),cr(change,size)):
            if reduce(xor,u+tuple(x for x,h in v)):
                continue
            tail=tuple(x+h for x,h in v)
            odd=sum(h==128 for x,h in v)%2
            entries=[]
            for a in range(1<<n):
                if a.bit_count()%2!=odd:
                    continue
                w=tuple(x+136*((a>>j)&1) for j,x in enumerate(u))+tail
                entries.append((a,bytes(sorted(map(ax.axis,w)))))
            for mask in masks:
                h=Counter()
                for a,w in entries:
                    h[w] += (-1)**((a&mask).bit_count())
                row=ax.primitive(h)
                if row:
                    yield size+mask.bit_count(),row


def equations(index,reps):
    rules={g:ax.mapping(IDENTITY,g) for g in G}
    def push(c,w,b,t):
        v=index[w,b]
        if v>0:
            c[v-1]+=t
        if v<0:
            c[-v-1]-=t
    # Identical partial trace functionals may have several support descriptions.
    # Keep an actual occurrence of least support.
    dic={}
    for k,row in low():
        dic[row]=min(dic.get(row,k),k)
    seen=set()
    for row in sorted(dic):
        v=[(w,bytes(sorted(w.translate(rules[SWAP]))),t) for w,t in row]
        for a,s in enumerate(four.LETTERS):
            if dic[row]+int(3 in s)>2:
                continue
            c=Counter()
            for w,u,t in v:
                push(c,w,a,-8*t)
                for b,g in right(SWAP)[a]:
                    push(c,u,b,3*t*g)
            p=ax.primitive(c)
            if p and p not in seen:
                seen.add(p)
                yield p
    check(len(seen)==17599,'detection row count')
    for w,a,_,_ in reps:
        c=Counter()
        for g in G:
            v=bytes(sorted(w.translate(rules[g])))
            for b,u in right(g)[a]:
                push(c,v,b,u*ax.sign(g))
        p=ax.primitive(c)
        if p and p not in seen:
            seen.add(p)
            yield p


@cache
def spectator(k,g):
    return four.change(BASIS,k,g)


def add_block(k,shape,t,directions,out):
    n=sum(sum(u) for u in shape)
    check(len(shape)==3 and list(map(len,shape))==[4,3,3] and 0<=n<=6 and
          all(all(type(x) is int and x>=0 for x in q) and
              all(h>=j for h,j in zip(q,q[1:])) for q in shape),'diagram')
    check(type(t) is int and t in (0,1,2),'spectator index')
    d=(1,3,2)[t]
    first=(0,1,10)[t]
    # Flipping all six marked bits in a slot preserves their total parity.
    basis=list(ax.selected(shape,0))
    check(basis and directions and all(len(z)==len(basis)*d and
          all(type(x) is int for x in z) for z in directions),'integer vector')
    cols=list(zip(*directions))
    offset=(6-n)*ax.letter(k,0,0)
    for i,s in enumerate(basis):
        for j in range(i+1):
            l=[ax.entry(k,h,a,b) for h,a,b in zip((0,1,-1),s,basis[j])]
            l.sort(key=len)
            P=ax.times(ax.times(l[0],l[1]),l[2])
            for x,y in product(range(d),repeat=2):
                v=sum(a*b for a,b in zip(cols[i*d+x],cols[j*d+y]))*(1 if i==j else 2)
                if not v:
                    continue
                dest=out[first+x*d+y]
                for key,r in P.items():
                    a=key+offset
                    dest[a]=dest.get(a,0)+r*v


def positives(index,reps,words,info):
    forms=info['forms']
    check(len(forms)==6,'form count')
    ranks=[ax.logical(k,g) for k,g in forms]
    print('Logical ranks',ranks,flush=True)
    result=[0]*len(reps)
    check(all(type(i) is int and i in range(len(forms)) for i,t,r,v in info['tests']),'test')
    for i,(k,g) in enumerate(forms):
        entries=[{} for _ in range(14)]
        blocks=vectors=0
        for n,t,r,v in info['tests']:
            if n==i:
                add_block(k,tuple(map(tuple,t)),r,v,entries)
                blocks+=1
                vectors+=len(v)
        ax.entry.cache_clear()
        maps=[(ax.mapping(IDENTITY,h),a,spectator(k,tuple(h))) for h,a in g]
        for w in words:
            key=sum(ax.UNITS[v] for v in w)
            active=[(j,f[key]) for j,f in enumerate(entries) if f.get(key)]
            if not active:
                continue
            for m,r,S in maps:
                v=bytes(sorted(w.translate(m)))
                for b in range(14):
                    t=index[v,b]
                    if t:
                        a=sum(u*S[j][b] for j,u in active)
                        result[abs(t)-1]+=a*r*(1 if t>0 else -1)
        print('Form',i,blocks,'blocks',vectors,'vectors',flush=True)
    return result


def verify(data,record=None):
    index,reps,words=variables()
    check((len(reps),len(words))==(21873,62650),'coordinates')
    tests=data['tests']
    check(len(data['coeff'])==32879 and all(type(z) is int for z in data['coeff']),
          'equation weights')
    L=data['negative']
    check(type(L) is int and L>0,'target sign')
    check(len(tests)==1506 and sum(len(d) for _,_,_,d in tests)==17876,
          'positive test counts')
    y=positives(index,reps,words,data)
    count=0
    for row,t in zip(equations(index,reps),data['coeff'],strict=True):
        for j,b in row:
            y[j]+=t*b
        count+=1
    print(len(reps),'variables,',count,'equations,',len(tests),'blocks,',
          sum(len(z) for i,h,a,z in tests),'vectors',flush=True)
    D=16*6*64*factorial(6)*48
    R=0
    for a,(_,_,n,t) in zip(y,reps,strict=True):
        check(n>0 and D%n==0,'denominator')
        if record is not None:
            record(a+L*t,n)
        R+=(a+L*t)**2*(D//n)
    print('Target',L,'weighted squared remainder',R,'denominator',D,flush=True)
    check(R<3456*L*L*D,'six-site parity sign')
    return R


def main():
    verify(json.loads(Path(__file__).with_name('sixmark.json').read_text()))


if __name__=='__main__':
    main()
