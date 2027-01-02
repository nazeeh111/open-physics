"""Exact finite checks for a passing and a failing tensor preparation."""
from itertools import product
from fractions import Fraction as F


def times(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def rank(block):
    rows=[list(r[0]+r[1]) for r in block]
    k=0
    for j in range(4):
        a=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if a is None:
            continue
        rows[k],rows[a]=rows[a],rows[k]
        for i in range(k+1,len(rows)):
            q=rows[i][j]/rows[k][j]
            rows[i]=[x-q*y for x,y in zip(rows[i],rows[k])]
        k+=1
    return k


def multiply(word,matrices):
    x=((F(1),F(0)),(F(0),F(1)))
    for i in word:x=times(x,matrices[i])
    return x

u=[1,-1,0]
v=[1,1,-2]
signs=(-1,1)
M=[tuple(tuple((1+F(a*v[x],4))*(1+F(b*u[x],4))/6 for b in signs) for a in signs) for x in range(3)]
for a,b in product(range(2),repeat=2):
    assert sum(2*m[a][b] for m in M)==1
for k in range(1,7):
    total=F()
    rows=[]
    for word in product(range(3),repeat=k):
        r=multiply(word,M)
        rows.append(r)
        p=r[0][0]+r[1][1]
        target=F(1)
        for i in range(k):
            target *= (1+F(u[word[i-1]]*v[word[i]],16))/3
        assert p==target
        total+=p
    assert total==1
    print("3-output model",k,"rank",rank(rows))
    if k>=2:assert rank(rows)==4

X={s:tuple(tuple(F(int(a*b==s),2) for b in signs) for a in signs) for s in signs}
for k in range(2,9):
    rows=[]
    total=F()
    weights={}
    for word in product(signs,repeat=k):
        r=multiply(word,X)
        rows.append(r)
        p=r[0][0]+r[1][1]
        assert p==F(2 if word.count(-1)%2==0 else 0,2**k)
        weights[word[:-1]]=weights.get(word[:-1],F())+p
        total+=p
    assert total==1 and len(set(weights.values()))==1 and rank(rows)==2
    print("XOR",k,"rank",rank(rows))
