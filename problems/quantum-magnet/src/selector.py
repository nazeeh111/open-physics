"""Microscopic tests for two uniform, purely classical hierarchy selectors.

Triple flags are computed from the two/three binary species in the material.
The reference assertions use independent arithmetic and solve the linear
equations from anchoring, without choosing the signs of the other sheets.
"""
from itertools import permutations,product
from pathlib import Path
import json,math
import numpy as np
ROOT=Path(__file__).resolve().parents[1]
AXES=((1,0,0),(0,1,0),(0,0,1))
ORDER=list(permutations(range(3)))
def add(a,b,c=1):return tuple(i+c*j for i,j in zip(a,b,strict=True))
def inputs(a,b):return a,b,add(a,b),add(b,a,2),add(a,b,2)
def forms():
    words=set()
    for i,j,k in ORDER:
        a,b,c=AXES[i],AXES[j],AXES[k]
        for u,v in [(a,b),(add(a,b),c),(add(a,b,2),c)]:
            words.update(inputs(u,v))
        for h in (4,8,12):words.add(add(a,b,h))
    assert len(words)==43 and all(1 in v for v in words)
    return sorted(words)
def heights(t,m):
    a=t% (1<<m)
    return np.where(a==0,m,np.frexp(a&-a)[1]-1)
def compare(a,b,s,d,e):
    assert not ((a==b)&(d!=a)&(e!=b)).any()
    return np.where(a!=b,np.where(s==a,-1,1),np.where(d!=a,-1,np.where(e!=b,1,0)))
def marker(n):return np.r_[0,((np.arange(1,n)%3)==0).astype(int)]
def line_costs(v):
    k=v+np.roll(v,-1,axis=-1)+np.roll(v,-2,axis=-1)
    return np.where(k==1,0,np.where(k==0,1,2))
def brute(n):
    words=(np.arange(1<<n)[:,None]>>np.arange(n))&1
    q=line_costs(words).sum(axis=1)
    ans=words[q==q.min()]
    assert q.min()==1 and len(ans)==n
    assert {v.tobytes() for v in ans}=={np.roll(marker(n),i).tobytes() for i in range(n)}
    return dict(L=n,assignments=len(words),winners=len(ans),next=int(q[q>1].min()))
def anchored(n):
    # Build the signed equality graph for the five binary sheets.
    # Use node 5n for a known zero. e=(u,v,p) means f(u) xor f(v)=p.
    zero=5*n;edges=[(zero,0,0),(zero,n,0)]
    for t in range(n):
        edges.extend([(t,2*n+t,0),(n+t,2*n+t,0),(n+t,3*n+t,0),(t,4*n+t,0)])
        if t:
            edges.extend([(t,3*n+2*t%n,1),(n+t,4*n+2*t%n,1)])
    neighbors=[[] for _ in range(zero+1)]
    for u,v,p in edges:neighbors[u].append((v,p));neighbors[v].append((u,p))
    queue=[zero];answer=[-1]*(zero+1);answer[zero]=0
    for u in queue:
        for v,p in neighbors[u]:
            if answer[v]<0:answer[v]=answer[u]^p;queue.append(v)
            assert answer[v]==answer[u]^p
    assert len(queue)==5*n+1
    truth=heights(np.arange(n),n.bit_length()-1)%2
    assert np.array_equal(answer[:-1],np.tile(truth,5))
    assert not np.any(truth*np.roll(truth,1))
    assert int(truth.sum())==(n-1)//3
    return dict(L=n,anchors=len(edges),rank=len(queue)-1,ones=int(truth.sum()))

def exact7(n):
    # Full energy on every oriented bond and clause, including overlaps.
    t=np.arange(n);L=n;m=n.bit_length()-1
    x,y,z=np.indices((n,)*3);flags=marker(n)
    def energy(bits):
        p,q,a,b,s,d,e=bits
        directions=[(0,1),(1,0),(0,1),(1,0),(1,-1),(1,-2),(-2,1)]
        charge=0
        for h,((dx,dy),v) in enumerate(zip(directions,bits,strict=True)):
            walls=(v!=np.roll(v,(dx,dy),(0,1))).sum()+(v!=np.roll(v,1,2)).sum()
            charge+=int(walls)*(2 if not h else 3)
        pc=line_costs(p.transpose(2,1,0)).transpose(2,1,0)
        qc=line_costs(q.transpose(0,2,1)).transpose(0,2,1)
        charge+=int(pc.sum()+qc.sum())
        mx=pc==1;my=qc==1
        charge+=sum(int(v.sum()) for v in (
            mx&(a!=0),mx&(s!=b),mx&(d!=b),my&(b!=0),my&(s!=a),my&(e!=a),
            mx&~my&(e==b),my&~mx&(d==a),(b*np.roll(b,1,1))!=0))
        return charge
    best=np.stack([flags[x],flags[y]]+[heights(v,m)%2 for v in (x,y,x+y,2*x+y,x+2*y)])
    low=energy(best)
    assert low==2*n*n
    other=best.copy();other[2:6]=0;other[6]=1
    gap=energy(other)-low
    assert gap==2*n*n-n
    costs=[];twelve=[];eleven=[]
    # By z translation symmetry, one z slice covers all single-spin flips.
    for i in range(7):
        row=[]
        for j,k in product(t,repeat=2):
            best[i,j,k,0]^=1
            row.append(energy(best)-low)
            best[i,j,k,0]^=1
        eleven.append(n*sum(c==11 for c in row))
        costs.append(min(row));twelve.append(n*sum(c==12 for c in row))
        if 2<=i<=6:
            for j,k in product(range(1,n),repeat=2):
                assert (row[j*n+k]==12)==(i!=3 or k%2==0)
    assert min(costs)>0
    if n>=16:
        assert sum(eleven)==3*n*(n-1),eleven
        assert sum(twelve)==n*(n-1)*(4*(n-1)+n//2-1)+3*n,twelve
    positions=np.argwhere((other[0]==1)&(y!=0))
    assert len(positions)==n*(n-1)**2//3
    rng=np.random.default_rng(7001+n)
    for step in range(40):
        test=other.copy()
        chosen=positions[rng.random(len(positions))<step/40]
        for i,j,k in chosen:test[0,i,j,k]^=1
        assert energy(test)-low-gap<=11*len(chosen)
    return dict(L=n,ground=low,gap=gap,single_minimum_by_bit=costs,all_cost11=eleven,all_cost12=twelve,competitor_sites=len(positions))

def equations(grid,m,r):
    # Coordinates are relative to the three origins. Side 2^m,
    # color word period 2^r, while the flags retain the true period.
    n=1<<m
    values={u:heights(sum(a*x for a,x in zip(u,grid,strict=True)),r)%2 for u in forms()}
    marks=[v%n==0 for v in grid]
    bad_anchor=bad_last=0
    def cmp(a,b):
        args=inputs(a,b)
        result=compare(*(values[v] for v in args))
        u=sum(c*x for x,c in zip(grid,a,strict=True));v=sum(c*x for x,c in zip(grid,b,strict=True))
        assert np.array_equal(result,np.sign(heights(u,r)-heights(v,r)))
        return result
    for i,j,k in ORDER:
        a,b,c=AXES[i],AXES[j],AXES[k]
        va,vb,vc=values[a],values[b],values[c]
        assert not np.any(marks[i]&(va!=0))
        assert not np.any(marks[j]&(values[add(a,b)]!=va))
        bad_anchor+=np.count_nonzero(marks[j]&~marks[i]&(values[add(b,a,2)]==va))
        ab=cmp(a,b);ac=cmp(a,c);bc=cmp(b,c)
        assert not np.any((ab>0)&(grid[i]%2==1))
        assert not np.any((ab>=0)&(bc>=0)&(ac<0))
        assert not np.any((ab==0)&(va!=vb))
        sc=cmp(add(a,b),c)
        for op in [np.greater,np.greater_equal]:
            cnt=op(ac,0).astype(int)+op(bc,0)+op(sc,0)
            assert not np.any(cnt==2)
        dc=cmp(add(a,b,2),c)
        assert not np.any((bc>=0)&(dc!=ac))
        assert not np.any((ac>0)&((dc>0)!=(bc>=0)))
        assert not np.any((ac>0)&(dc==0)&(vc==vb))
        same=np.logical_and.reduce([va==values[add(a,b,q)] for q in (4,8,12)])
        diff=va!=values[add(a,b,2)]
        assert not np.any((ab<=0)&(~same|diff))
        bad_last+=np.count_nonzero(~marks[i]&same&diff&(va==vb))
    for u,A in values.items():
        i=u.index(1)
        other=[marks[j] for j,c in enumerate(u) if c and i!=j]
        if other:assert not np.any(np.logical_and.reduce(other)&(A!=values[AXES[i]]))
    return int(bad_anchor),int(bad_last)

def check(m,r):
    n=1<<m;R=1<<r
    t=np.arange(n)
    f=heights(t,r)%2
    d=np.roll(f,-2)*(1-f*np.roll(f,-4))
    assert np.array_equal(d,(t%4==0))
    assert np.all(sum(np.roll(d,i) for i in range(4))==1)
    grid=np.indices((n,)*3).reshape(3,-1)
    x,y=equations(grid,m,r)
    assert x==6*n*(n//R-1) and y==12*n*n//R*(n//R-1),(x,y)
    saving=n*n*((n//R-1)//3)
    if r==m-2:assert x+y==162*n and saving==n*n
    return dict(L=n,R=R,sites=n**3,anchor=x,halving=y,excess=x+y,Ax_saving=saving)
def crossing(b):
    z=math.log1p(math.exp(-11*b))
    n=4
    while n*(n-1)**2/3*z<=b*(2*n*n-n)+2*math.log(n):
        n*=4
    return dict(beta=b,L=n,log_gain_per_area=((n-1)**2/(3*n)*z-b*(2-1/n)-2*math.log(n)/n**2))
def isolated(n):
    # Candidate centers have the regular value one of the marker, or a
    # zero away from the seam. Sum the new p flags on the three triples.
    x,y=np.ogrid[:n,1:n]
    f=heights(np.arange(n),n.bit_length()-1)%2
    B=f[y]
    extras=np.zeros((n,n-1),np.int16)
    for t in (x,x-1,x-2):
        extras+=f[t%n]
        extras+=f[(t+y)%n]!=B
        extras+=f[(2*t+y)%n]!=B
        extras+=f[(t+2*y)%n]==B
    good=marker(n)==1
    assert extras[good].min()>=2
    # At all sites off both flag planes, isolated flips of the five words
    # have no clause cost except for the optional adjacent-ones penalty.
    cost12=n*(n-1)*(4*(n-1)+(n//2-1))
    return dict(L=n,ordinary_trials=int(extras[good].size),min_extra=int(extras[good].min()),
                leading_centers=cost12,coefficient=cost12/n**3)

def contour_regression():
    # Recompute the full excess of a punctured patch and of its filling.
    # Only p at x=3 changes. All three affected triples lose their sole one.
    L=256
    def bit(z):return (((z%L)&-(z%L)).bit_length()-1)%2 if z%L else 0
    def excess(erased):
        walls=sum(((y+dy)%L,(z+dz)%L) not in erased for y,z in erased
                  for dy,dz in [(1,0),(-1,0),(0,1),(0,-1)])
        axial=eqs=0
        for y,z in erased:
            for x in [1,2,3]:
                k=sum(marker(L)[x:x+3])
                assert k==1
                axial+=1
                # All these origins are off the other seam.
                assert y!=0
                eqs+=bit(x)+(bit(x+y)!=bit(y))+(bit(2*x+y)!=bit(y))+(bit(x+2*y)==bit(y))
        return [int(2*walls),int(axial),int(eqs)]
    full=set(product([4,5,6],[1,2,3]))
    before=excess(full-{(5,2)});after=excess(full)
    assert before==[32,24,48] and after==[24,27,54],(before,after)
    return dict(L=L,wall_axial_clause=[before,after],total=[sum(before),sum(after)])

def main():
    rng=np.random.default_rng(6043);high=0
    for m in (8,16,24,32,48):
        n=1<<m
        # Include deliberately correlated inputs near every dyadic level.
        grid=rng.integers(0,n,(3,3000),dtype=np.int64)
        for i in range(3):
            grid[i]=(grid[i] << rng.integers(0,m+1,3000,dtype=np.int64))%(1<<m)
        assert equations(grid,m,m)==(0,0)
        high+=grid.shape[1]
    out=dict(markers=[brute(n) for n in (4,16)],anchors=[anchored(4**i) for i in range(1,7)],
             energy=[exact7(n) for n in (4,16)],forms=forms(),
             threshold=[isolated(4**j) for j in range(1,6)],
             finite=[check(m,r) for m in (2,4,6) for r in range(2,m+1,2)],
             high_cases=high,contour=contour_regression(),competition=[crossing(b) for b in (.5,1,1.5,2,3,4)])
    print(out['energy'],out['finite'],out['competition'])
    (ROOT/'runs'/'selector.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
