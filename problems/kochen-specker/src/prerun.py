"""Resumable census after the 60-pattern test. Divide the work into worker pools."""
from pathlib import Path
import sys,subprocess,os,re,hashlib
from concurrent.futures import ThreadPoolExecutor
from time import monotonic
if not __debug__:raise SystemExit("Assertions disabled.")
n,cut,parts,threads,sliceid,nslices=map(int,sys.argv[1:7])
assert 0<=sliceid<nslices and threads>=0
exe=Path(sys.argv[7])
folder=Path(f'results/filter{n}_{cut}_{parts}')
folder.mkdir(exist_ok=True)
token=folder/'program.sha256'
digest=hashlib.sha256(exe.read_bytes()).hexdigest()+'\n'
if not token.exists():
    with token.open('x') as f:f.write(digest)
assert token.read_text()==digest
def check(stdout,stderr,part):
    lines=stderr.splitlines()
    last=re.fullmatch(r'[0-9.]+s calls=(\d+) tested=\d+ IR=\d+ roots=(\d+)',lines[-1])
    filters=re.fullmatch(r'checked (\d+) core (\d+) nontrivial (\d+) pruned (\d+)',lines[-2])
    assert last and filters
    calls,roots=map(int,last.groups())
    total,core,work,pruned=map(int,filters.groups())
    assert total>=core>=work>=pruned and roots>=parts
    assert total-pruned-calls==roots-len(range(part,roots,parts))
    count=above=0
    for line in stdout.splitlines():
        tag,m,b,c=line.split()
        assert tag=='C' and 3<=int(m)<=n and 1<=int(b)<=n and int(c)>0
        if part:assert int(b)>=cut
        if int(b)==cut:above+=int(c)
        count+=int(c)
    assert above==len(range(part,roots,parts)) and (calls>count if part else calls==count)
    return roots,calls-count,count
def paths(i):return folder/f'{i}.txt',folder/f'{i}.log'
def job(i):
    dest,log=paths(i)
    if dest.exists():return check(dest.read_text(),log.read_text(),i)
    pending=log.with_suffix('.running')
    with pending.open('w') as sink:
        result=subprocess.run([exe,str(n),str(cut),str(i),str(parts)],text=True,stdout=subprocess.PIPE,stderr=sink,check=True)
    a=check(result.stdout,pending.read_text(),i)
    assert not dest.exists() and token.read_text()==digest
    temp=dest.with_suffix('.ready')
    temp.write_text(result.stdout)
    pending.replace(log)
    temp.replace(dest)
    print(i,a[2],round(monotonic()-start,2),log.read_text().splitlines()[-1],flush=True)
    return a
start=monotonic()
active=list(range(sliceid,parts,nslices))
done=[i for i in active if paths(i)[0].exists()]
records=list(map(job,done))
print('Pool',sliceid,'of',nslices,', checked',len(done),'of',len(active),'existing records.',flush=True)
if threads:
    with ThreadPoolExecutor(threads) as runners:
        records.extend(runners.map(job,[i for i in active if i not in done]))
    assert len({r for r,_,_ in records})==1 and len({d for _,d,_ in records if d})<=1
    print('END',len(records),'partitions with',sum(a for _,_,a in records),'counts.',flush=True)
