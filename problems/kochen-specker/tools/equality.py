"""Verify uniqueness at 31 in the coordinate family of FIVE.md and ROBUST.md."""
from check_five import graph,cnf,verify
from itertools import combinations,permutations,product
from pathlib import Path
import json,lzma,sys
def labels(row):
    w=[x for x in row if x]
    assert w and all(abs(v) in (1,2) for v in w)
    a=abs(w[0])-1
    return tuple((0 if not v else (1 if v*w[0]>0 else -1)*(1+(abs(v)-1-a)%5)) for v in row)
def exceptional(V,rows,E):
    edges={(i,j) for i,j in combinations(range(31),2) if sum(x*y for x,y in zip(rows[i],rows[j]))==0}
    assert len(edges)==71
    cuts=set()
    for p in permutations(range(3)):
        for a,b in product([1,-1],repeat=2):
            indices=[V.index(labels((w[p[0]],a*w[p[1]],b*w[p[2]])))+1 for w in rows]
            assert len(set(indices))==31
            assert {(i,j) for i,j in combinations(range(31),2) if tuple(sorted((indices[i],indices[j]))) in E}==edges
            cuts.add(tuple(sorted(indices)))
    assert len(cuts)==6
    return [[-j for j in c] for c in sorted(cuts)],edges
def main():
    root=Path('cert/equality')
    L=(root/'covers.txt').read_text().splitlines()
    rows=json.loads(Path('cert/upper.json').read_text())['rays']
    V,E,T=graph()
    cuts,edges=exceptional(V,rows,E)
    col=json.loads((root/'drop-edge.json').read_text())
    assert [(a-1,b-1) for a,b,m in col]==sorted(edges)
    for a,b,m in col:
        G=edges-{(a-1,b-1)}
        assert type(m)==int and 0<=m<1<<31
        red={i for i in range(31) if m&(1<<i)}
        assert all(i not in red or j not in red for i,j in G)
        assert all(any(u in red for u in z) for z in combinations(range(31),3) if set(combinations(z,2))<=G)
    print('Every target induces the 71-edge witness. Every edge is necessary.',flush=True)
    k,F=cnf(len(V),E,T,L,31)
    F=cuts+F
    if '--compare' in sys.argv:
        lines=Path('scratch/optimal.cnf').read_text().splitlines()
        assert lines[0]==f'p cnf {k} {len(F)}'
        assert [list(map(int,row.split())) for row in lines[1:]]==[c+[0] for c in F]
    print('covers',len(L),'variables',k,'clauses',len(F),flush=True)
    with lzma.open(root/'proof.rup.xz','rb') as f:steps=verify(k,F,f)
    print('Verified',steps,'RUP steps. Exactly six subsets through order 31, all related by signed coordinate permutations.')
if __name__=='__main__':main()
