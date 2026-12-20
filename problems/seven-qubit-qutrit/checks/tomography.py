"""Lower bounds for exact Pauli weights with one site marked.

The linear algebra and the two three-copy witnesses use only integers
and rational numbers. Run this in the directory containing planes.py.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json
import planes
from three import check


# Rows for the ordinary (first five) and spin (last four) transforms.
INPUTS = [(0,0),(0,1),(1,0),(0,2),(1,1),(0,0),(0,1),(1,0),(1,1)]
OUTPUTS = [(0,j) for j in range(3,7)] + [(1,j) for j in range(2,7)]
ROWS = [
    [ 4, 2,  4, 0,  2, -4,-2, -4,-2],
    [12, 2, 12, 0,  2, 12, 2, 12, 2],
    [12,-2, 12, 0, -2,-12, 2,-12, 2],
    [ 4,-2,  4, 0, -2,  4,-2,  4,-2],
    [ 6, 2,  0, 2,  0,  0,-2,  0, 2],
    [12, 6, -4, 0, -2, 12, 6, -4,-2],
    [24, 2,-12,-4, -2,-36,-2, 12,-2],
    [36,-6,-12, 0,  2, 36,-6,-12, 2],
    [18,-4, -4, 2,  2,-12, 4,  4, 0],
]
LOWER = [52,194,44,102,44,602,1702,1694,1650]


def kraw(n,a,w):
    return sum(comb(w,i)*comb(n-w,a-i)*(-1)**i*3**(a-i)
               for i in range(a+1))


def transforms():
    for j,(x,y) in enumerate(OUTPUTS):
        v = [kraw(1,a,x)*kraw(6,b,y)*(-1)**((i>=5)*(x+y))
             for i,(a,b) in enumerate(INPUTS)]
        for k,r in enumerate(ROWS):
            check(sum(a*b for a,b in zip(v,r)) == 128*(j==k),
                  'split inverse')


def endpoints():
    for i,c in enumerate((5,5,1,1,3,4,4,4)):
        f,h,b,g,_,p,t,v = [F(i==k,c) for k in range(8)]
        for x,y,z,l in product(
                (-3*p/2,p/2),(-3*t/2,2*t),(-3*v/2,2*v),
                (-3-f-b+2*t+F(22,100),
                 2-f+2*h-g-2*t-3*p-3*v-F(51,100))):
            yield 1,f,h,b,g,x,y,z,l


def bounds():
    for w,r,q in zip(OUTPUTS,ROWS,LOWER):
        a = min(sum(x*y for x,y in zip(v,r)) for v in endpoints())
        check(a == F(q,100), 'logical weight lower bound')
        print('Marked site',w,'lower bound',a)


def witness(which,data):
    check(data['pure'] is False and tuple(data['split'])==(1,6),
          'frame hypotheses')
    D = int(data['den'])
    check(D==10**42 and D%128==0,'scale')
    row = Counter()
    def mass(i,j,r):
        planes.scalar(row,('A','11',i,j),D*r)
    def spin(c,i,j,r):
        planes.scalar(row,('S',c,i,j),D//128*r)
    def total(i,j,r):
        for c,q in [('00',4),('01',4),('11',1)]:
            spin(c,i,j,q*r)
    # Three times the negative of the claimed lower bound expression.
    total(0,1,2)
    if which=='incident':
        mass(0,0,-9)
        mass(0,1,-3)
        mass(0,2,-3)
        spin('00',1,1,-6)
        spin('01',1,1,6)
        threshold = 223229
    else:
        check(which=='outside','name')
        mass(0,0,-6)
        mass(0,1,3)
        mass(1,0,-6)
        mass(1,1,3)
        spin('00',1,1,6)
        spin('01',1,1,-6)
        total(0,0,3)
        total(1,0,3)
        threshold = 517575
    for lab,z,k in data['tests']:
        planes.positive(row,lab,z,int(k))
    for name,k in data['eq']:
        planes.equation(row,name,int(k),False)
    keys={planes.label(c,(a,b)) for c,a,b in product(
        planes.COLORS,planes.words(1),planes.words(6))}
    check(set(row)<=keys,'coordinates')
    one=planes.label(planes.ZERO,planes.UNIT)
    rest=sum(abs(row[k]) for k in keys-{one,None})
    lower=-row[one]-rest
    print(which,len(keys-{None}),'variables,',len(data['tests']),'tests,',
          len(data['eq']),'equations, lower numerator',lower,'denominator',3*D,
          flush=True)
    check(len(keys-{None})==968 and len(data['tests'])==147
          and len(data['eq'])==820, 'certificate size')
    check(10**6*lower > threshold*3*D,'frame margin')


def main():
    transforms()
    for k in ('incident','outside'):
        path=Path(__file__).with_name('read'+k+'.json')
        witness(k,json.loads(path.read_text()))
    bounds()


if __name__=='__main__':
    main()
