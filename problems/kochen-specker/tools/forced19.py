"""Check the two small order-19 graph files independently of their geometry certificates."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip,hashlib,json
from check import decode
if not __debug__:raise SystemExit('Enable assertions.')
def data():
    raw=Path('scratch/price19-upstream.gz').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='b3cd9e01e1040bcd691729a2152f737d304bbd00ab12b9d635b1e19d658625a5'
    lines=gzip.decompress(raw).splitlines()
    assert len(lines)==3436
    for r in lines:yield 'g6',decode(json.loads(r)['g6'].encode('ascii'))
    raw=Path('scratch/four-forced.txt').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='b3bb90e7e4d6cfad6e170c1cb8b874b4e9d89a0683cef0dad912f52d78648f84'
    assert len(raw.splitlines())==4
    for r in raw.decode('ascii').splitlines():
        n,m,*edges=r.split()
        g=[set() for _ in range(int(n))]
        assert int(m)==len(edges)
        for x in edges:
            i,j=map(int,x.split('-'))
            assert 0<=i<j<len(g) and i not in g[j]
            g[i].add(j);g[j].add(i)
        yield 'four',g
def blocked(g):
    n=len(g)
    ts=[{i,j,k} for i,j,k in combinations(range(n),3) if i in g[j] and j in g[k] and i in g[k]]
    def hits(marked,todo):
        if not todo:return True
        forbidden=set().union(*(g[i] for i in marked))
        first=min((t-forbidden for t in todo),key=len)
        return any(hits(marked|{i},[t for t in todo if i not in t]) for i in first)
    return [i for i in range(n) if not hits({i},[t for t in ts if i not in t])]
def main():
    from corner import check
    from chart_check import verify_chart
    import subprocess
    stats=Counter()
    inputs=[]
    proofs=iter((Path('cert')/'threecharts.jsonl').read_text().splitlines())
    for j,(kind,g) in enumerate(data(),1):
        assert 3<=len(g)<=19
        z=blocked(g)
        stats[kind,'with' if z else 'without']+=1
        if kind=='g6':
            m=[sum(1<<p for p in a) for a in g]+[0]*(20-len(g))
            inputs.append('20 '+' '.join(map(str,m))+'\n0\n')
        elif j==3437:check(g)
        else:
            k,tag,proof=json.loads(next(proofs))
            assert (k,tag)==(j,'X')
            verify_chart(g,proof)
            print('Graph',j,'order',len(g),'chart verified')
    assert not list(proofs) and j==3440 and len(inputs)==3436
    r=subprocess.run(['scratch/cosines'],input=''.join(inputs),text=True,capture_output=True,check=True)
    assert not r.stderr and r.stdout=='3436 cases checked with 3436 interval leaves\n'
    print(r.stdout,end='')
    print('Rows with or without forbidden marks',dict(stats))
    assert stats=={('g6','with'):3388,('g6','without'):48,('four','without'):4}
    print('All',j,'stored graphs excluded independently of their original certificates.')
if __name__=='__main__':main()
