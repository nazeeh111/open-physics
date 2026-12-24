"""Direct integer Pauli controls. Qubit zero is the least significant bit."""
from itertools import combinations, product
from math import comb
from linear import require
from gap import table


def patterns():
    for w in (1,2):
        for sites in combinations(range(7),w):
            for letters in product('XYZ',repeat=w):
                ops = ['I']*7
                for i,v in zip(sites,letters):
                    ops[i] = v
                yield ''.join(ops)


def cut(rows,s):
    # Work with scaled integer vectors. An overall phase i^j does not
    # affect a scalar test and is retained separately.
    n = len(rows[0])
    a = sum((op in 'XY')<<j for j,op in enumerate(s))
    b = sum((op in 'YZ')<<j for j,op in enumerate(s))
    out = [[0]*n for _ in range(n)]
    for x,v in enumerate(rows):
        u = rows[x^a]
        sign = (-1)**(x&b).bit_count()
        for i,q in enumerate(u):
            for j,r in enumerate(v):
                out[i][j] += sign*q*r
    return s.count('Y')%4,out


def control(rows,norm,miss=None):
    n = len(rows[0])
    identity = [[norm*int(i==j) for j in range(n)] for i in range(n)]
    require(len(rows)==128 and cut(rows,'I'*7)==(0,identity),"Gram mismatch")
    failures = {}
    signals = {}
    count = [0,0]
    for word in patterns():
        h,M = cut(rows,word)
        count[6-word.count('I')] += 1
        if any(z!=M[0][0]*int(i==j) for i,row in enumerate(M) for j,z in enumerate(row)):
            failures[word] = h,M
        elif M[0][0]:
            signals[word] = h,M[0][0]
    require(count==[21,189],"wrong number of tests")
    if miss is None:
        require(not failures and not signals,"two-column control")
    elif miss=='IIIIIIX':
        witness = [[norm*int(i==j)*(1 if i in (0,3) else -1) for j in range(n)] for i in range(n)]
        require(failures=={miss:(0,witness)} and signals=={'ZIIIIXI':(0,norm)},"missing single")
    else:
        witness = [[norm*int(i+j==3) for j in range(n)] for i in range(n)]
        require(failures=={miss:(0,witness)} and not signals,"missing pair")
    print('128 by',n,'control,',210-len(failures),'of 210, exceptions',sorted(failures),flush=True)


def run():
    # Two logical words of the seven-qubit Steane code.
    simplex = {sum(((a&i).bit_count()%2)<<(i-1) for i in range(1,8)) for a in range(8)}
    control([[int(x in simplex),int((x^127) in simplex)] for x in range(128)],8)
    # Graph-basis examples from Necessary conditions for encoding a qutrit
    # in seven qubits, at revision b0650a4.
    for miss,edges,b,c in (
        ('IIIIIIX','12 03 23 04 14 05',71,88),
        ('IXXIIII','05 25 23 34 14 16 06',55,79)):
        masks = [(1<<int(u))+(1<<int(v)) for u,v in edges.split()]
        words = []
        for x in range(128):
            phase = sum((x&m)==m for m in masks)
            words.append([(-1)**(phase+(x&t).bit_count()) for t in (0,b,c,b^c)])
        control(words,128,miss)
        control([r[:3] for r in words],128,miss)
    # Independently compare the six-site enumeration with the polynomial coefficients.
    for j,w in product(range(7),repeat=2):
        expected = sum((-1)**l * 3**(w-l) * comb(j,l) * comb(6-j,w-l)
                       for l in range(w+1))
        require(table[j][w]==expected,"rest sign mismatch")
    for j in range(8):
        s = 21-4*j
        t = (9*(7-j)*(6-j)-6*j*(7-j)+j*(j-1))//2
        value = 10+4*s+2*t-4*((-1)**j)*(1+s)
        require(value==128*(3,3,1,1,0,0,0,0)[j],"balance weight")
    require(10000**2-6510**2 < 7591**2 and 10000-7591==3*803,"probability threshold")
    require(3*14**2-10*50==88 and 3*14**2-4*50==388 and 14**2-2*50==96,
            "weighted masses")


if __name__ == '__main__':
    run()
