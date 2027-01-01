"""A full read of the tied-pair thresholds through twenty rays."""
import sys,re,subprocess,json,lzma
from check import geometry
from pathlib import Path
from fractions import Fraction
from itertools import combinations
from tie import analyze
from replay import inventory,euler,digest,InventoryHash
if not __debug__:raise SystemExit('Assertions required')
def coordinates(n):
    return [tuple(map(int,row.split())) for row in Path(f'ref/sources/tie-{n}.txt').read_text().splitlines() if row and not row.startswith('#')]
def check19(rows):
    V=coordinates(19)
    def dot(x,y):return sum(u*v for u,v in zip(x,y))
    E={tuple(sorted((i,j))) for i,j in combinations(range(19),2) if dot(V[i],V[j])==0}
    maps=json.loads(Path('cert/tie/labels19.json').read_text())
    assert len(maps)==len(rows)==8
    for line,p in zip(rows,maps):
        a,x,y,u,n,t,r,*g=line.split()
        assert a=='D' and u=='C' and (int(n),int(t))==(19,9)
        assert sorted(p)==list(range(19)) and len(g)==19
        assert {tuple(sorted(p[j] for j in range(19) if int(s,16)>>j&1)) for s in (x,y)}=={(1,16),(7,10)}
        G={tuple(sorted((p[i],p[j]))) for i,d in enumerate(g) for j in range(19) if int(d,16)>>j&1}
        assert G==E
    def has(i,j):return tuple(sorted((i,j))) in E
    # Check the edges used in the short rigidity proof.
    for triple in [(7,16,18),(1,10,18),(6,8,16),(7,15,17)]:
        assert all(has(i,j) for i,j in combinations(triple,2))
    for i,Q in [(0,(8,10,17)),(2,(6,10,15)),(9,(1,8,15)),(11,(1,6,17)),
                (12,(0,8)),(14,(2,6)),(4,(12,18)),(13,(4,18)),(3,(11,17)),(5,(9,15))]:
        assert all(has(i,j) for j in Q)
    print('All eight survivors match the rigid tie on 19 rays with its two specified pairs.')
def check20(rows):
    assert len(rows)==188
    with lzma.open('cert/tie/p20.xz','rt') as stream:
        for j,row in enumerate(rows,1):
            w,x,y,op,n,t,c,*adj=row.split()
            assert (w,op,n)==('D','C','20') and len(adj)==20
            G=[{r for r in range(20) if int(a,16)>>r&1} for a in adj]
            assert all(i not in q and all(i in G[k] for k in q) for i,q in enumerate(G))
            i,pf=json.loads(stream.readline())
            assert i==j
            geometry(G,'P',pf)
        assert not stream.read()
    print('Verified all 188 twenty-ray rows by individual product identities.')
def through16():
    p=Path('cert/tie/all.gz');h=digest(p)
    r=subprocess.run(['scratch/tiecheck',p],text=True,capture_output=True,check=True)
    assert r.stderr.splitlines()[0]=='Basis inventory '+InventoryHash
    assert r.stdout.strip()=='Passed 286 lists 4394 choices 1089704 instructions 125873 signs 952168 markings 11663 degree'
    assert digest(p)==h
    print(r.stdout.strip(),h,flush=True)
def check(n,cap):
    tag=f'{n}-{cap}'
    p=Path(f'cert/tie/r{tag}.gz');out=p.with_suffix('.txt')
    inputs=[p,out]
    if n==20:inputs.append(Path('cert/tie/p20.xz'))
    if n==19:inputs.append(Path('cert/tie/labels19.json'))
    before=[digest(f) for f in inputs]
    h=before[0];raw=out.read_bytes()
    r=subprocess.run(['scratch/readrange',str(n),str(cap),p],capture_output=True,check=True)
    assert r.stdout==raw and h==digest(p)
    hdr,summary=r.stderr.decode().splitlines()
    assert hdr=='Basis inventory '+InventoryHash
    a=re.fullmatch(r'Passed (\d+) cap (\d+) roots (\d+) choices (\d+) words (\d+) signs (\d+) forced (\d+) markings (\d+) degree (\d+) ordering (\d+) remaining (\d+)',summary)
    assert a and (int(a[1]),int(a[2]))==(n,cap)
    F=euler(inventory(),26)
    assert int(a[3])==sum(F[n,k] for k in range(2,n))
    assert int(a[4])>0 and int(a[11])==len(raw.splitlines())
    print(summary,h,flush=True)
    if n==19 and cap==5:check19(raw.decode().splitlines())
    elif n==20 and cap==5:check20(raw.decode().splitlines())
    else:assert not raw
    assert before==[digest(f) for f in inputs]
    for f,v in zip(inputs,before):print('SHA256',str(f),v,flush=True)
if __name__=='__main__':
    for n,t,k in [(17,1,5),(19,1,2),(23,16,25),(24,2,3)]:analyze(n,Fraction(t,k))
    if '--geometry' in sys.argv:
        check19(Path('cert/tie/r19-5.txt').read_text().splitlines())
        check20(Path('cert/tie/r20-5.txt').read_text().splitlines())
    else:
        through16()
        for k in (17,18):check(k,3)
        check(19,5)
        check(20,5)
        print("All thresholds and the equality case verified.")
