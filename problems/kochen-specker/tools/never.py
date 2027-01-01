"""Exact 20-ray positive control, and checker for the deferred off-seed leaves."""
from pathlib import Path
from itertools import combinations
import sys,json,lzma,subprocess,re
from collections import Counter
from check import geometry
from sign_check import sign_check
from chart_check import verify_chart
from replay import digest,euler,inventory,InventoryHash
from example20 import example
if not __debug__:raise SystemExit("Assertions required")

# Pairs (a,b) in Z[s], s=sqrt(2), are a + b s. Then use two
# such pairs for the independent coefficients of 1 and t, t^2=s-1.
def add(x,y):
    return x[0]+y[0],x[1]+y[1]
def product(x,y):
    a,b=x
    c,d=y
    return a*c+2*b*d,a*d+b*c
def parse(w):
    a,b,c,d=w
    assert all(type(i)==int for i in w)
    return (a-c,c),(b-d,d)
def plus(x,y):return add(x[0],y[0]),add(x[1],y[1])
def multiply(x,y):
    a,b=x
    c,d=y
    return add(product(a,c),product((-1,1),product(b,d))),add(product(a,d),product(b,c))
def dot(X,Y):
    a,b,c=(multiply(x,y) for x,y in zip(X,Y))
    return plus(plus(a,b),c)
def witness():
    D=example()
    V=[[parse(v) for v in row] for row in D['rays']]
    assert len(V)==20 and all(len(row)==3 for row in V)
    zero=((0,0),(0,0))
    norm=[dot(x,x) for x in V]
    assert zero not in norm
    E=set()
    for i,j in combinations(range(20),2):
        v=dot(V[i],V[j])
        assert multiply(v,v)!=multiply(norm[i],norm[j])
        if v==zero:E.add((i,j))
    assert len(E)==38 and E==set(map(tuple,D['edges']))
    R=set(range(20))
    H={h for h in combinations(range(20),3) if all(e in E for e in combinations(h,2))}
    assert len(H)==11 and all(19 not in h for h in H)
    adj=[{u for e in E if v in e for u in e if u!=v} for v in range(20)]
    # An independent set starting with "on" and meeting every
    # required triangle contained in the retained vertex set.
    def assignments(on,off):
        h=next((t for t in sorted(H) if on.isdisjoint(t) and off.isdisjoint(t)),None)
        if h is None:
            yield sorted(on)
            return
        for v in h:
            if not (on&adj[v]):yield from assignments(on|{v},off)
    assert not list(assignments({19},set()))
    W=next(assignments(set(),{19}))
    deletion=[next(assignments({19},{i})) for i in range(19)]
    print('20 distinct rays, 38 perpendicular pairs, 11 bases, mark 19 impossible. One solution',W)
    print('Deleting any other ray permits marking 19.')
    for i,a in enumerate(deletion):
        assert i not in a and 19 in a
        assert all(p not in E for p in combinations(a,2))
        assert all(i in h or len(set(a)&set(h))==1 for h in H)
    print('Witness masks',*(sum(1<<v for v in W0) for W0 in [W]+deletion))

def leaf(line):
    t,n,b,i,*a=line.split()
    n,b,i=map(int,(n,b,i))
    assert t=='C' and 1<=i<=1211 and 13<=n<=19 and len(a)==n
    A=[{v for v in range(n) if int(x,16)>>v&1} for x in a]
    for j,w in enumerate(a):
        assert j not in A[j] and int(w,16)<1<<n and all(j in A[v] for v in A[j])
    assert all(len(u&v)<=1 for u,v in combinations(A,2))
    triangles={q for q in combinations(range(n),3) if all(v in A[u] for u,v in combinations(q,2))}
    assert b==len(triangles) and all(0 not in h for h in triangles)
    # Diagnostic confirmation that the exact listed graph disallows seed zero.
    def extend(marked):
        q=next((p for p in triangles if marked.isdisjoint(p)),None)
        return q is None or any(extend(marked|{j}) for j in q if A[j].isdisjoint(marked))
    assert not extend({0})
    return A
def verify():
    base=Path('cert/seed')
    raw=base/'all.txt'
    proof=base/'all.gz'
    ans=base/'leaves.jsonl.xz'
    roots=base/'roots.txt'
    cnt=euler(inventory(),26)
    counts=Counter((int(a),int(t)) for a,t,*B in (line.split() for line in roots.read_text().splitlines()))
    assert sum(counts.values())==1211
    for i in range(3,19):
        for t in range(6,i):assert counts[i,t]==cnt[i,t]
    h0=[digest(p) for p in (raw,proof,roots,ans)]
    command=['scratch/zeroread','0','1',roots,proof]
    r=subprocess.run(command,check=True,capture_output=True)
    assert r.stdout==raw.read_bytes()
    log=r.stderr.decode().splitlines()
    assert log[0]=='Basis inventory '+InventoryHash
    assert re.fullmatch(r'END 1211 roots \d+ words \d+ sign \d+ angle \d+ deletion \d+ exposed',log[-1])
    print(log[-1],flush=True)
    rows=r.stdout.decode().splitlines()
    assert int(log[-1].split()[-2])==len(rows)
    tally=Counter();charts=[]
    with lzma.open(ans,'rt') as f:
        for j,ln in enumerate(rows,1):
            A=leaf(ln)
            k,tag,data=json.loads(f.readline())
            assert k==j
            if tag=='S':sign_check(A,data)
            elif tag=='X':
                verify_chart(A,data)
                charts.append(j)
            else:geometry(A,tag,data)
            tally[tag]+=1
        assert f.read()==''
    assert h0==[digest(p) for p in (raw,proof,roots,ans)]
    assert charts==[26]
    print('Checked all exposed rows:',dict(tally),'chart rows',charts)
    print('SHA256 (rows, trace, roots, certificates)',*h0)
if __name__=='__main__':
    witness()
    if '--witness' not in sys.argv:verify()
