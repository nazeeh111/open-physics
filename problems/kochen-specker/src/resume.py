"""Recover interrupted enumerations. Never count from live or incomplete logs."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from time import monotonic
import hashlib,subprocess,sys,re
n,cut,parts,workers=map(int,sys.argv[1:5]);exe=sys.argv[5]
limit=30
base=Path(f'results/run{n}_{cut}_{parts}_{limit}')
assert __debug__ and 3<=n<=30 and 0<cut<=n and parts>1 and workers>=0
token=base/'program.sha256'
digest=hashlib.sha256(Path(exe).read_bytes()).hexdigest()
if not base.exists():
    base.mkdir()
    with token.open('x') as f:f.write(digest+'\n')
assert token.read_text().strip()==digest
def check(data,log):
    rows=[line.split() for line in data.splitlines()]
    assert rows and all(tag=='C' and 3<=int(a)<=n and 1<=int(b)<=limit and int(c)>0 for tag,a,b,c in rows)
    m=re.fullmatch(r'[0-9.]+s calls=(\d+) tested=\d+ IR=\d+ roots=(\d+)',log.splitlines()[-1])
    assert m and int(m[2])>=parts
    count=sum(int(row[3]) for row in rows)
    return int(m[2]),int(m[1])-count,count
def info(i):return base/f'{i}.txt',base/f'{i}.log'
def scan():
    completed=[];pending=[];interrupted=[]
    for i in range(parts):
        dst,log=info(i)
        if dst.exists():
            root,diff,count=check(dst.read_text(),log.read_text())
            assert (diff==0 if i==0 else diff>0)
            completed.append((root,diff))
        else:(interrupted if log.exists() else pending).append(i)
    assert len(set(a for a,b in completed))<=1 and len(set(b for a,b in completed if b))<=1
    print('Verified',len(completed),'unstarted',len(pending),'incomplete',interrupted,flush=True)
    return pending,interrupted
def job(i):
    dst,log=info(i)
    if dst.exists():return
    lognew=log.with_suffix('.running')
    with lognew.open('w') as f:
        cp=subprocess.run([exe,str(n),str(cut),str(i),str(parts),str(limit)],text=True,stdout=subprocess.PIPE,stderr=f,check=True)
    root,diff,amount=check(cp.stdout,lognew.read_text())
    if dst.exists():assert cp.stdout==dst.read_text();lognew.unlink()
    else:
        temp=dst.with_suffix('.ready')
        temp.write_text(cp.stdout)
        lognew.replace(log)
        temp.replace(dst)
    print(i,amount,round(monotonic()-start,2),log.read_text().splitlines()[-1],flush=True)
start=monotonic()
missing,redo=scan()
if workers:
    # Favour work well away from the three previous block boundaries.
    with ThreadPoolExecutor(workers) as pool:
        list(pool.map(job,sorted(missing,key=lambda i:(-min(abs(i-j) for j in redo),i)) if redo else missing))
        list(pool.map(job,redo))
    assert scan()==([],[])
    subprocess.run([sys.executable,'-B','src/tally.py']+[str(info(i)[0]) for i in range(parts)],check=True)
