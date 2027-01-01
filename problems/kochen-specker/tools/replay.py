"""Replay completion coverage, with exact root counts and checks of each output.

By default every invocation reruns the selected proof readers. The --receipts
mode only audits files already produced by a replay on this machine.
"""
from pathlib import Path
import argparse, hashlib, json, lzma, os, re, subprocess
from collections import Counter, namedtuple
from counts import euler
from check import geometry
from chart_check import verify_chart
from sign_check import sign_check

if not __debug__:raise SystemExit("Assertions required")
Inventory=Path('cert/basis26.sha256')
InventoryHash='43259e2ecf34ae0783e7322006299065f1f4c8c6b3c25c00bd8b509b3484993b'
Program=Path('scratch/boundread')
Directory=Path('scratch/basis26')
Log=Path('results/checked')
Job=namedtuple('Job','n tag lo hi part parts order')

def digest(f):
    h=hashlib.sha256()
    with f.open('rb') as stream:
        for block in iter(lambda:stream.read(1048576),b''):h.update(block)
    return h.hexdigest()

def inventory():
    assert digest(Inventory)==InventoryHash
    counts=Counter()
    for ln in Inventory.read_text().splitlines():
        n,b,num,h=ln.split()
        n,b,num=map(int,(n,b,num))
        assert 3<=n<=26 and 0<b<n and num>0 and not counts[n,b] and len(h)==64
        counts[n,b]=num
    return counts

def mass(counts,receipts):
    if receipts:
        header,status=(Log/'mass.log').read_text().split('\n',1)
    else:
        run=subprocess.run(['scratch/boundmass','26',Directory,Inventory],
                           capture_output=True,text=True,check=True)
        status=run.stdout
        header=run.stderr
        (Log/'mass.log').write_text(header+status)
    assert header.splitlines()==['Basis inventory '+InventoryHash]
    *entries,end=status.splitlines()
    assert re.fullmatch(r'passed 1116 mass equalities, (\d+) connected structures, \d+ collision comparisons, [0-9.]+s',end)[1]==str(sum(counts.values()))
    assert [tuple(map(int,s.split()[:3])) for s in entries]==[(n,b,c) for (n,b),c in sorted(counts.items())]
    print(end,flush=True)

def plan(top):
    for n in range(17,min(top,24)+1):
        yield Job(n,'all',11,n,0,1,True)
    if top>=25:
        yield Job(25,'t11',11,11,0,1,True)
        for j in range(16):
            yield Job(25,f't12-{j:02}',12,12,j,16,True)
        yield Job(25,'t13',13,13,0,1,False)
        yield Job(25,'t14',14,14,0,1,False)
        yield Job(25,'dense',15,20,0,1,False)

def check_plan(entries,counts,top):
    for n in range(3,top+1):
        for t in range(11,n):
            L=[j for j in entries if j.n==n and j.lo<=t<=j.hi]
            if not L:
                assert not counts[n,t]
                continue
            assert all((j.parts,j.lo,j.hi,j.order)==(len(L),L[0].lo,L[0].hi,L[0].order) for j in L)
            assert sorted(j.part for j in L)==list(range(len(L)))
    assert len(set((j.n,j.tag) for j in entries))==len(entries)

def paths(j):
    base=Path(f'cert/cover{j.n}')/j.tag
    return [base.with_suffix(ext) for ext in ['.gz','.txt','.jsonl.xz']]

def obligations(j,raw,proof,counts):
    # Work directly from the printed masks. No conversion to graph6.
    rows=raw.decode('ascii').splitlines()
    edges=Counter()
    if not rows:
        assert not proof.exists()
        return edges
    offset=0
    with lzma.open(proof,'rt') as cert:
        for i,line in enumerate(rows,1):
            kind,n,t,which,*words=line.split()
            n,t,k=map(int,(n,t,which))
            assert kind=='C' and n==j.n and j.lo<=t<=j.hi and len(words)==n
            assert k>=offset and (k-1)%j.parts==j.part
            before=sum(counts[n,h] for h in range(j.lo,t))
            assert before<k<=before+counts[n,t]
            offset=k
            G=[]
            for u,w in enumerate(words):
                m=int(w,16);assert 0<=m<1<<n and not (m>>u)&1
                G.append({v for v in range(n) if (m>>v)&1})
            assert all(u in G[v] for u in range(n) for v in G[u])
            assert sum(len(G[u]&G[v]) for u in range(n) for v in G[u])==6*t
            idx,tag,p=json.loads(cert.readline())
            assert idx==i
            if tag=='S':sign_check(G,p)
            elif tag=='X':verify_chart(G,p)
            else:geometry(G,tag,p)
            edges[tag]+=1
        assert cert.read()==''
    return edges

def inspect(j,counts,log,raw):
    lines=log.splitlines()
    assert lines.pop(0)=='Basis inventory '+InventoryHash
    end=re.fullmatch(r'END (\d+) roots, (\d+) steps, (\d+) obligations',lines.pop())
    assert end
    roots,nodes,left=map(int,end.groups())
    assert left==len(raw.splitlines()) and roots<=nodes
    total=0
    for t in range(j.lo,j.hi+1):
        while lines and lines[0].startswith('at '):lines.pop(0)
        line=lines.pop(0)
        found=re.fullmatch(r'T(\d+) universe (\d+) checked (\d+) steps (\d+) parity (\d+) frame (\d+) outputs (\d+) missing 0 seconds [0-9.]+',line)
        assert found,line
        layer,size,done,steps,p,f,emit=map(int,found.groups())
        assert layer==t and size==counts[j.n,t]
        total+=size
        assert done==len(range(j.part,total,j.parts))
        assert steps>=done and steps>=p+f+emit
    assert not lines and (done,steps,emit)==(roots,nodes,left)
    return roots,nodes,left

def verify(j,counts,receipts):
    proof,out,geometry_file=paths(j)
    name=f'{j.n}-{j.tag}'
    log=Log/(name+'.log')
    receipt=Log/(name+'.json')
    keys=[proof,out,Inventory,Program,Path('tools/cover.cpp'),Path('tools/bind.hpp')]
    signed={str(f):digest(f) for f in keys}
    raw=out.read_bytes()
    if not receipts:
        env=dict(os.environ)
        if j.order:env['ORDER']='1'
        else:env.pop('ORDER',None)
        cmd=[Program,str(j.n),Directory,str(j.lo),str(j.hi),str(j.part),str(j.parts),proof,Inventory]
        print('Replaying',name,flush=True)
        temp=log.with_suffix('.running')
        with temp.open('w') as err:
            run=subprocess.run(cmd,capture_output=False,stdout=subprocess.PIPE,stderr=err,env=env,check=True)
        assert run.stdout==raw
        assert signed=={str(f):digest(f) for f in keys}
        temp.replace(log)
    roots,nodes,left=inspect(j,counts,log.read_text(),raw)
    q=obligations(j,raw,geometry_file,counts)
    assert sum(q.values())==left
    signed[str(log)]=digest(log)
    if left:signed[str(geometry_file)]=digest(geometry_file)
    data=dict(job=list(j),roots=roots,nodes=nodes,discharged=dict(q),sha256=signed)
    if receipts:
        assert json.loads(receipt.read_text())==data
    else:
        receipt.write_text(json.dumps(data,indent=2)+'\n')
    print(name,roots,'roots',nodes,'steps',left,'obligations checked',dict(q),flush=True)
    return Counter(roots=roots,nodes=nodes,obligations=left)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--through',type=int,default=25,choices=range(17,26))
    p.add_argument('--receipts',action='store_true',help='audit previous local reruns, without repeating them')
    p.add_argument('--pieces',nargs='+',help='only the named parts e.g. 17-all 25-t11 (does not repeat mass test)')
    p.add_argument('--list',action='store_true')
    a=p.parse_args()
    linked=inventory()
    counts=euler(linked,26)
    entries=list(plan(a.through))
    check_plan(entries,counts,a.through)
    names={f'{j.n}-{j.tag}':j for j in entries}
    if a.list:
        print(' '.join(names));return
    Log.mkdir(exist_ok=True)
    if a.pieces:entries=[names[k] for k in a.pieces]
    else:mass(linked,a.receipts)
    total=Counter();part=Counter()
    for j in entries:
        ct=verify(j,counts,a.receipts)
        total+=ct
        part[j.n]+=ct['roots']
    if not a.pieces:
        for n in range(3,a.through+1):
            assert part[n]==sum(counts[n,t] for t in range(11,n))
    print('Existing receipts' if a.receipts else 'Fresh execution',
          'selected pieces' if a.pieces else 'all T>=11 through '+str(a.through),dict(total))

if __name__=='__main__':main()
