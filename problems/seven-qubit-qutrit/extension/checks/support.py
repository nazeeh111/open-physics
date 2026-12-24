"""Three-copy test using the projection on the single-error span."""
from functools import cache
from itertools import product
import json
from math import gcd, comb
from pathlib import Path
import sys

if __name__=="__main__":
    sys.path.insert(0,str(Path(__file__).resolve().parent))

from cover import polynomial, index, swap_image, one
from linear import require, put, combine


def primitive(row):
    g = gcd(*row.values())
    return {k:t//g for k,t in row.items()}


def coordinates(tag,r):
    # Indices 0,1,2 refer to the trace-one states on C, X and the single-error span.
    return {
        'I':(128*int(r==0),0,0),
        'P':(3,0,0),
        'Q':(0,0,66),
        'X':(0,5,0),
        'S':(-3,0,66),
        'T':(128*int(r==0),-5,-66)
    }[tag]


@cache
def substitute(lab,w):
    weight = [7-w.count(0)-w.count(m) for m in (3,2,1)]
    c = [coordinates(a,k) for a,k in zip(lab,weight)]
    rows = {}
    for t in product(*([j for j,x in enumerate(z) if x] for z in c)):
        k = index(t,w)
        if k is not None:
            put(rows,{k:c[0][t[0]]*c[1][t[1]]*c[2][t[2]]})
    return rows


def expand(op,x):
    out = {}
    for w,q in x.items():
        put(out,substitute(op,w),q)
    return out


@cache
def relation(op,s):
    a,b,c = op
    require(a in 'PXST' and b in 'PXST' and c in 'PXQ', 'projection label')
    w = tuple(map(int,s))
    require(len(w)==7 and all(i in range(5) for i in w), 'orbit')
    test = 7-w.count(0)-w.count(3)
    top = 2 if a==b=='P' else 1 if {a,b} in ({'P','T'},{'P','X'}) else 0
    require(test <= top, 'unsupported transition')
    lhs = expand(op,swap_image(w))
    if a==b=='P':
        lhs = combine((3,lhs),(-128,substitute(op,w)))
    elif a==b:
        put(lhs,substitute('I'+b+c,w),-1)
    return primitive(lhs)


@cache
def coefficients(op,move,pt,r,h):
    return {ij:expand(op,m) for ij,m in polynomial(move,pt,r,h).items()}


@cache
def positive(name,r,h,y):
    require(0<=2*h<=r<=7, 'orbit size')
    form,word = name[0],name[1:]
    n = r-2*h+1
    require(len(y)==n*(3 if form=='c' else 1), 'vector length')
    require(all(type(t) is int for t in y) and any(y), 'test entries')
    out = {}
    def add(op,move='id',pt=True,scalar=1,i=0,j=0):
        require(len(op)==3 and all(x in 'PXQST' for x in op), 'invalid operator')
        rows = coefficients(op,move,pt,r,h)
        for (a,b),v in rows.items():
            put(out,v,scalar*y[n*i+a]*y[n*j+b])
    if form=='c':
        for i,p in enumerate('PXQ'):
            for j,q in enumerate('PXQ'):
                add(q+p+word,'swap',i=i,j=j)
    elif form in ('m','e'):
        add(word,pt=False)
    elif form=='q':
        add(word if len(word)==3 else word+word[-1])
    else:
        require(form in ('t','b') and word[0] in 'PX', 'permutation type')
        p = word[0]
        d = 3 if p=='P' else 5
        if form=='b':
            add(p+word,scalar=d)
            add(p+word,'swap',scalar=-1)
        else:
            require(word==p, 'expected single projector')
            for move,q in zip(('id','swap','far','cycle','inverse'),(d*d-1,-d,-d,1,1)):
                add(p*3,move,scalar=q)
    return primitive(out)


def energy():
    # 128 times the sum of the two transition means. The orthogonal
    # projector on the single-error span has trace 66.
    row = {}
    for j in range(8):
        s = 21-4*j
        # In the square of I + the single-error sum, each double appears twice.
        k = ((s+1)**2-22-4*s)//2
        count = comb(7,j)*3**j
        w = (0,)*(7-j)+(1,)*j
        put(row,{index((0,1,0),w):3*k*count})
        put(row,{index((2,1,0),w):66*s*count})
    return row


def check(payload):
    require(payload['rank']==5,'wrong rank')
    scale = payload['scale']
    require(type(scale) is int and scale>0 and payload['coeff']==[1,1], 'energy scale')
    total = combine((-scale,energy()))
    for op,s,c in payload['equations']:
        require(type(c) is int,'relation weight')
        put(total,relation(op,s),c)
    for name,r,h,y,c in payload['positive']:
        require(type(c) is int and c>0,'test weight')
        put(total,positive(name,r,h,tuple(y)),c)
    value = total.pop(next(iter(one)),0)
    radius = sum(abs(v) for v in total.values())
    require(128*scale+20000*(value+radius)<0,'no strict separation')
    require(-value*1000000 > 52*128*scale,'constant estimate')
    require(radius*100000000 < 21*128*scale,'radius estimate')
    require(value==payload['value'] and radius==payload['radius'],'margin mismatch')
    return value,radius


if __name__=='__main__':
    data = json.loads(Path(__file__).with_name('support.json').read_bytes())
    value,radius = check(data)
    print('Five-plane transition energy exceeds 1/20000.')
