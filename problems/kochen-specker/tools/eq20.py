"""Compare the 20-ray equality trace with its geometry proofs and rigid witness."""
import json,sys,lzma,subprocess,re
from collections import Counter
from itertools import combinations
from pathlib import Path
import never,rigid20
from replay import digest,InventoryHash,inventory,euler
from sign_check import sign_check
from chart_check import verify_chart
from check import geometry
if not __debug__:raise SystemExit('Assertions required.')
def instructions(t):
    if t==[]:yield '0\n';return
    x,y,m,left,right=t
    assert all(type(q)==int for q in [x,y,m])
    yield f'1 {x} {y} {m}\n'
    yield from instructions(left)
    yield from instructions(right)
def verify():
    never.witness()
    E=rigid20.fixed()
    base=Path('cert/seed20')
    proof=base/'all.gz';raw=base/'all.txt'
    roots=base/'roots.txt';algebra=base/'leaves.jsonl.xz'
    a=euler(inventory(),26)
    assert sum(a[19,t] for t in range(6,19))==1905
    inputs=(proof,roots,raw,algebra)
    before=[digest(p) for p in inputs]
    assert sys.argv[1:] in ([],['--geometry'])
    if '--geometry' in sys.argv:
        stdout=raw.read_bytes()
    else:
        r=subprocess.run(['scratch/eqread','0','1',roots,proof],check=True,capture_output=True)
        log=r.stderr.decode().splitlines();stdout=r.stdout
    rows=stdout.decode().splitlines()
    assert stdout==raw.read_bytes()
    if '--geometry' in sys.argv:print('Checking only the geometry of the saved rows',flush=True)
    else:
        assert log[0]=='Basis inventory '+InventoryHash
        assert re.fullmatch(r'END 1905 roots \d+ words \d+ sign \d+ angle \d+ deletion \d+ exposed',log[-1])
        assert int(log[-1].split()[-2])==len(rows)
        print('Fresh trace',log[-1],flush=True)
    data=[];stats=Counter();matches=[]
    with lzma.open(algebra,'rt') as f:
        for i,row in enumerate(rows,1):
            kind,n,t,r,*z=row.split()
            assert kind=='C' and int(n)==20 and 6<=int(t)<19 and 1<=int(r)<=1905
            mask=[int(x,16) for x in z]
            assert len(mask)==20 and all(0<m<1<<20 for m in mask)
            G=[{b for b in range(20) if w>>b&1} for w in mask]
            for j,p in enumerate(G):
                assert j not in p and all(j in G[w] for w in p)
            assert all(len(p&q)<=1 for p,q in combinations(G,2))
            assert sum(len(p&G[j]) for p in G for j in p)==6*int(t)
            k,tag,u=json.loads(f.readline())
            assert i==k
            stats[tag]+=1
            if tag=='I':
                data.append('20 '+' '.join(str(m) for m in mask)+'\n')
                data.extend(instructions(u))
            elif tag=='iso':
                assert sorted(u)==list(range(20)) and u[0]==19
                mapped={tuple(sorted([u[j],u[w]])) for j,p in enumerate(G) for w in p}
                assert mapped==E
                matches.append((i,int(r),u))
            elif tag=='S':sign_check(G,u)
            elif tag=='X':verify_chart(G,u)
            else:geometry(G,tag,u)
        assert f.read()==''
    if data:
        r=subprocess.run(['scratch/cosines'],text=True,input=''.join(data),capture_output=True,check=True)
        assert re.fullmatch(str(stats['I'])+r' cases checked with \d+ interval leaves\n',r.stdout)
        assert not r.stderr
        print(r.stdout,end='')
    assert matches and before==[digest(p) for p in inputs]
    print('Checked',sum(stats.values()),'exposed rows',dict(stats))
    for i,j,q in matches:print('Surviving row',i,'root',j,'maps to witness by',q)
    print('SHA256 (trace, roots, output, certificates)',*before)
if __name__=='__main__':verify()
