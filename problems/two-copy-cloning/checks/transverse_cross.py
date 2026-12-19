"""Check the transverse inequalities using block arrays and evaluation.
All comparisons use integers. No import from the first verifier.
"""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path

N = 10**5
I = range(4)
CASES = {"mid": (F(27,100), F(2*10000-2700-729,40000),800,8),
         "edge": (F(39,100), F(2*10000-3900-1521,40000),60,16),
         "cut": (F(2)/F('5.192'), F(8)/F('5.192')/F('4.192'),20,32)}


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def block(parts):
    return [[x for a in row for x in a[i]] for row in parts for i in range(len(row[0]))]


def transpose(a):
    return list(map(list,zip(*a,strict=True)))


def scale(n, a):
    return [[n*x for x in row] for row in a]


def decode(values):
    check(len(values)==41 and all(type(x) is int for x in values), 'parameter list')
    z = iter(values)
    r = next(z)

    def sym():
        x,y,t = next(z),next(z),next(z)
        return [[x,y],[y,t]]

    p,q,t,u = (sym() for _ in I)
    w = [[next(z) for i in I] for j in I]
    a,b,c,e = (sym() for _ in I)
    zero = [[0,0],[0,0]]
    m = [[[[0]*4 for h in I] for g in I] for j in I]
    m[0][0] = block([[p,zero],[zero,q]])
    m[1][1] = block([[q,zero],[zero,p]])
    m[2][2] = block([[t,u],[u,t]])
    m[3][3] = block([[t,scale(-1,u)],[scale(-1,u),t]])

    def change(a):
        return [[x if (i<2)==(j<2) else -x for j,x in enumerate(row)]
                for i,row in enumerate(a)]

    m[0][2],m[0][3] = w,change(w)
    h = [2,3,0,1]
    m[1][2] = [[w[i][j] for j in h] for i in h]
    m[1][3] = scale(-1,change(m[1][2]))
    for i,j in product([0,1],[2,3]):
        m[j][i] = transpose(m[i][j])
    h = [[[[0]*4 for u in I] for v in I] for d in I]
    h[0][1] = block([[zero,a],[b,zero]])
    h[2][3] = block([[c,e],[scale(-1,e),scale(-1,c)]])
    h[1][0],h[3][2] = transpose(h[0][1]),transpose(h[2][3])
    return r,block(m),block(h)


def positive(a):
    """Reverse elimination with downward rounding in Loewner order."""
    check(a==transpose(a) and all(type(x) is int for r in a for x in r), 'square')
    w = scale(1<<70,a)
    for k in reversed(range(len(a))):
        b = w[k]
        check(b[k]>0, 'failed pivot at '+str(k))
        for i in range(k):
            for j in range(i+1):
                w[i][j] -= b[i]*b[j]//b[k] + (i==j)*k


def global_check(m,h,t,lam,s):
    # Address on each of the first two indices, label on the last.
    # Accumulate the readout squares on the two arms directly.
    v = (((0,1),(1,1)), ((2,1),(3,1)), ((0,1),(2,1)), ((0,1),(2,-1)))
    signs = [[0,0,1,1],[0,0,1,-1],[1,1,0,0],[1,-1,0,0]]
    w = [[0]*64 for _ in range(64)]
    d = 4*t.denominator*lam.denominator
    for i in range(64):
        w[i][i] = d*(N-s)
        for j in I:
            w[i][i//4*4+j] -= int(t*d)*N*signs[i%4][j]
    for arm,g in product([0,1],I):
        def pos(i,a):
            return (a*16+g*4+i) if arm else (g*16+a*4+i)

        for i,a,j,b in product(I,repeat=4):
            u,z = 4*i+a,4*j+b
            w[pos(i,a)][pos(j,b)] += (h[u][z]-m[u][z])*(d//2)
        k = [(pos(i,a),r) for i in I for a,r in v[i]]
        for (x,u),(y,z) in product(k,repeat=2):
            w[x][y] -= int(lam*(d//4))*N*u*z
    positive(w)


def local_check(m,r,s,n):
    # Evaluate the homogeneous expression at five points. The rows of
    # inv are 24 times the inverse of the Vandermonde on 0,1,2,3,4.
    inv = ((24,0,0,0,0),(-50,96,-72,32,-6),(35,-104,114,-56,11),
           (-10,36,-48,28,-6),(1,-4,6,-4,1))
    check([[sum(x*j**i for j,x in enumerate(row)) for i in range(5)] for row in inv]
          == [[24*(i==j) for j in range(5)] for i in range(5)],'interpolation')
    for k in range(n):
        z = []
        for y in range(5):
            q = n*(1+y)
            p = (1+y)*k+y
            v = p*p+q*q
            c,h = q*q-p*p,2*p*q
            u = [(v,0),(0,v),(c,h),(h,-c)]
            b = [[a*d+f*e for d,e in u] for a,f in u]
            check(b[0][1]==b[2][3]==0 and all(b[i][i]==v*v for i in I),'vectors')
            w = [[x*b[i//4][j//4] for j,x in enumerate(row)] for i,row in enumerate(m)]
            for i in range(16):
                w[i][i] -= s*v*v
                w[i][i^4] += r*c*h
            z.append(w)
        for row in inv:
            a = [[sum(g*T[i][j] for g,T in zip(row,z)) for j in range(16)] for i in range(16)]
            positive(a)


def main():
    inp = json.loads(Path(__file__).with_name('transverse.json').read_bytes())
    check(set(inp)==set(CASES),'case names')
    for name,(t,lam,s,n) in CASES.items():
        r,m,h = decode(inp[name])
        global_check(m,h,t,lam,s)
        local_check(m,r,s,n)
        print(name, 1+n*5, 'positive matrices by reverse elimination')


if __name__=='__main__':
    main()
