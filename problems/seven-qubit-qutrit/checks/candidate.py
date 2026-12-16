"""Check an arbitrary 128 by 3 Gaussian-integer numerator matrix.

Normalize each column by its positive Euclidean length. Input is a JSON
array of 128 rows of three [real, imaginary] integer pairs. Bit zero of
the row number is the leftmost printed qubit. All arithmetic is integral.
"""
from argparse import ArgumentParser
from itertools import product
import json
from pathlib import Path


def inner(a,b):
    return (sum(x*u+y*v for (x,y),(u,v) in zip(a,b)),
            sum(x*v-y*u for (x,y),(u,v) in zip(a,b)))


def neg(z):
    return -z[0],-z[1]


def times_i(z):
    return -z[1],z[0]


def apply(col,word):
    # Tensor multiplication by acting on pairs of adjacent blocks.
    out=list(col)
    for i,p in enumerate(word):
        if p=='I':
            continue
        h=1<<i
        for j in range(0,len(col),2*h):
            for k in range(j,j+h):
                a,b=out[k],out[k+h]
                if p=='X':
                    out[k],out[k+h]=b,a
                elif p=='Y':
                    out[k],out[k+h]=neg(times_i(b)),times_i(a)
                elif p=='Z':
                    out[k+h]=neg(b)
                else:
                    raise ValueError(p)
    return out


def inspect(rows,k=3):
    if len(rows)!=128 or any(len(r)!=k for r in rows):
        raise ValueError(f'expected 128 by {k}')
    if any(len(z)!=2 or any(type(a) is not int for a in z) for r in rows for z in r):
        raise ValueError('expected Gaussian integers')
    C=list(zip(*rows))
    norm=[inner(a,a)[0] for a in C]
    if min(norm)<=0 or any(inner(C[i],C[j])!=(0,0) for i in range(k) for j in range(i)):
        raise ValueError('zero column or nonorthogonal columns')
    failed={}
    count=0
    for lab in product('IXYZ',repeat=7):
        if lab.count('I') not in (5,6):
            continue
        count+=1
        R=[apply(c,lab) for c in C]
        M=[[inner(a,b) for b in R] for a in C]
        if any(M[i][j]!=(0,0) for i in range(k) for j in range(k) if i!=j) or any(
            M[i][i][1]!=0 or M[i][i][0]*norm[0]!=M[0][0][0]*norm[i] for i in range(k)):
            failed[''.join(lab)]=M
    if count!=210:
        raise ValueError('incomplete enumeration')
    return norm,failed


def control():
    # The dual of the binary Hamming code and its all-ones translate.
    words={0}
    for row in (15,51,85):
        words|={x^row for x in words}
    # A relative i and unequal column lengths test complex arithmetic.
    rows=[[[(3 if j==0 else 0)*int((x^(127*j)) in words),
            (2 if j==1 else 0)*int((x^(127*j)) in words)] for j in range(2)]
          for x in range(128)]
    if inspect(rows,2)!=([72,32],{}):
        raise ValueError('Steane control')
    for name,test in [('one','IIIIIIX'),('two','IXXIIII')]:
        raw=Path(__file__).with_name(name+'.txt').read_text().splitlines()
        rows=[[[a,0] for a in map(int,r.split())] for r in raw]
        norms,bad=inspect(rows)
        if norms!=[128]*3 or set(bad)!={test}:
            raise ValueError('wrong negative control')
    print('Steane control passed all 210. Both one-test failures reproduced.')


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('matrix',type=Path,nargs='?')
    src=ap.parse_args().matrix
    if src is None:
        control()
    else:
        norms,failures=inspect(json.loads(src.read_text()))
        print('Column norm squares',norms,'passed',210-len(failures),'of 210')
        if failures:
            print(json.dumps(failures,sort_keys=True))
            raise SystemExit(1)
