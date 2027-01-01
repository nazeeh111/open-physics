"""A position-dependent CSS family with both types of four-defect moves.

The formula tests use only binary arithmetic. Each x chain is an arbitrary
bounded-range tree. The full physical checks are also constructed as bit sets
on small lattices. No inference from small sizes is used in the theorem.
"""
from pathlib import Path
import json, random
from itertools import product
ROOT=Path(__file__).resolve().parents[1]

def bits(v):
    while v:
        w=v&-v
        yield w.bit_length()-1
        v^=w

def apply(cols,w):
    r=0
    for i in bits(w):r^=cols[i]
    return r

def compose(a,b):return [apply(a,c) for c in b]

def echelon(cols):
    piv={}
    for i,c in enumerate(cols):
        tag=1<<i
        while c:
            k=c.bit_length()-1
            if k not in piv:
                piv[k]=(c,tag)
                break
            u,t=piv[k];c^=u;tag^=t
    return piv

def solve(piv,c):
    tag=0
    while c:
        u,t=piv[c.bit_length()-1];c^=u;tag^=t
    return tag

def trans(cols,rows):
    out=[0]*rows
    for j,c in enumerate(cols):
        for i in bits(c):out[i]|=1<<j
    return out

def laplacian(L,edges):
    cols=[0]*L
    for i,j in edges:
        assert i!=j and abs(i-j)<=2
        u=(1<<i)^(1<<j)
        cols[i]^=u;cols[j]^=u
    assert trans(cols,L)==cols
    return cols

def shift(A):
    L=len(A);mask=(1<<L)-1
    return [((a<<1)&mask)^(a>>(L-1)) for a in A[-1:]+A[:-1]]

def plaquettes(A):
    L=len(A);p=echelon(A)
    assert len(p)==L-1
    assert apply(A,(1<<L)-1)==0
    rows=[]
    for i in range(L):
        target=(1<<i)^(1<<((i+1)%L))
        t=solve(p,target);q=t^((1<<L)-1)
        t=min((t,q),key=int.bit_count)
        out=0;stage=[]
        for k in bits(t):
            out^=A[k]
            stage.append((k,2*out.bit_count()))
        assert out==target
        peak=max(v for k,v in stage)
        assert peak<=36
        rows.append(dict(length=t.bit_count(),peak=peak,word=t,trace=stage))
    # Native moves are local even chains and can be expanded in nearest pairs.
    for i,c in enumerate(A):
        e=0;value=0;length=0
        for j in range(max(i-4,0),min(i+5,L)):
            e^=c>>j&1
            if e:
                length+=1;value^=(1<<j)^(1<<(j+1))
        assert e==0 and value==c and 1<=length<=8
    return rows

def physical(L,A,B,steps):
    n=L**3
    def addr(i,j,k):
        return (i%L)*L*L+(j%L)*L+k%L
    def col(C,i,j,k,dy,dz):
        return sum((1<<addr(h,j,k)) | (1<<addr(h,j+dy,k+dz)) for h in bits(C[i]))
    P=[col(A,i,j,k,1,0) for i,j,k in product(range(L),repeat=3)]
    Q=[col(B,i,j,k,0,1) for i,j,k in product(range(L),repeat=3)]
    # Syndrome columns under X and under Z, respectively.
    dz=P+Q
    dx=trans(Q,n)+trans(P,n)
    assert all(apply(dz,s)==0 for s in trans(dx,n))
    ranks=[len(echelon(d)) for d in [dx,dz]]
    assert ranks==[(L-1)*(L*L-1)]*2
    counter=0
    for axis,d in [('X',dz),('Z',dx)]:
        for a,words in enumerate(steps):
            p=a if axis=='X' else 1-a
            sign=1 if axis=='X' else -1
            for i,j,k in product(range(L),repeat=3):
                out=0
                for site,size in words[i]['trace']:
                    out^=d[p*n+addr(site,j,k)]
                    assert out.bit_count()==size
                expected=sum(1<<addr(i+x,j+(1-a)*y*sign,k+a*y*sign) for x,y in product([0,1],repeat=2))
                assert out==expected
                counter+=1
    # Crossed translation gives an explicit anticommutation witness.
    def move(q):
        return (q//n)*n+(q% n+L**2)%n
    def moved(w):return sum(1<<move(i) for i in bits(w))
    for x,check in enumerate(trans(dx,n)):
        z=apply(dz,moved(check))
        if z:
            j=next(bits(z));break
    else:raise AssertionError('no incompatible translate')
    return dict(ranks=ranks,k=2*n-sum(ranks),patterns_checked=counter,
                anticommuting_pair=dict(shifted_X=x,Z=j),min_flip=min(c.bit_count() for c in dx+dz))

def evaluate(L,edges,detail=False):
    A=laplacian(L,edges);B=compose(A,A)
    assert B==trans(B,L) and compose(A,B)==compose(B,A)
    assert shift(A)!=A and compose(A,shift(B))!=compose(B,shift(A))
    moves=[plaquettes(X) for X in (A,B)]
    worst=[max(m,key=lambda x:x['length']) for m in moves]
    out=dict(L=L,edges=edges,longest=[s['length'] for s in worst],
             peak=[max(s['peak'] for s in m) for m in moves],k=2*(L**2+L-1))
    assert out['longest'][0]==L//2
    if detail:out['full']=physical(L,A,B,moves)
    if L==31:out['words']=[dict(trace=s['trace'],support=list(bits(s['word']))) for s in worst]
    return out

def main():
    grid=[]
    for L in (5,7,9,11,15,17,23,31,47,63,95,127):
        for seed in (None,923,9211):
            if seed is None:edges=[(i,i+1) for i in range(L-1)]
            else:
                r=random.Random(seed+L)
                edges=[(i,i+2) for i in range(0,L-2,2)]+[(i,i+r.choice([-1,1])) for i in range(1,L,2)]
            row=evaluate(L,edges,L<=11)
            row['seed']=seed
            grid.append(row)
    out={'trials':len(grid),'largest_peak':max(max(r['peak']) for r in grid),
         'physical_translations':sum(r.get('full',{}).get('patterns_checked',0) for r in grid),'data':grid}
    print(out['trials'],out['physical_translations'],out['largest_peak'])
    print([(r['L'],r['seed'],r['peak'],r['longest']) for r in grid if r['L'] in (7,31,127)])
    (ROOT/'runs'/'relocation.json').write_text(json.dumps(out,indent=1)+'\n')
if __name__=='__main__':main()
