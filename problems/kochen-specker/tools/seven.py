"""Read the proofs for seven bases away from a fixed mark. No SAT code."""
from pathlib import Path
import re,json,subprocess,sys
from replay import digest
from collections import Counter
if not __debug__:raise SystemExit('Assertions required')
def paths(j):
    b=Path(f'cert/seed7/t{j:02d}')
    return b.with_suffix('.gz'),b.with_suffix('.txt')
def check(j):
    trace,raw=paths(j)
    n=21 if j<=14 else 22
    check1=Path('scratch/sevenread')
    check2=Path('scratch/interval'+str(n))
    snap=Path(f'results/checked/seven{j:02d}.json')
    files=[trace,raw,check1,check2,*(Path('tools')/p for p in ['cover.cpp','bind.hpp','zero.cpp','seedmain.hpp','seveninterval.cpp','cosines.cpp','seven.py'])]
    def digests():return {str(f):digest(f) for f in files}
    before=digests()
    print('Replaying',j,flush=True)
    q=subprocess.run([check1,str(j)],capture_output=True,check=True)
    assert q.stdout==raw.read_bytes()
    r=subprocess.run([check2],input=q.stdout,capture_output=True,check=True)
    rec=dict(log=q.stderr.decode().strip(),second=r.stderr.decode().strip(),remaining=r.stdout.decode().splitlines(),hashes=before)
    assert before==digests()
    m=re.fullmatch(r'Passed (\d+) rays (\d+) blocked (\d+) words (\d+) signs (\d+) angle (\d+) deletion (\d+) graphs (\d+) seconds [0-9.]+',rec['log'])
    assert m,rec['log']
    num,N,blocked,words,sign,angle,cut,graphs=map(int,m.groups())
    assert num==j and N==n and blocked.bit_count()>=2
    assert words>=sign+angle+cut+graphs and cut==0
    assert graphs==len(raw.read_bytes().splitlines())
    z=re.fullmatch(r'Read (\d+) graphs, (\d+) need further proofs',rec['second'])
    rem=rec['remaining']
    assert z and int(z[1])==graphs and int(z[2])==len(rem)
    print(j,words,'words,',graphs,'graphs,',len(rem),'need further proof',flush=True)
    snap.parent.mkdir(parents=True,exist_ok=True)
    snap.write_text(json.dumps(rec,indent=1)+'\n')
    return rem,Counter(roots=1,words=words,sign=sign,angle=angle,exposed=graphs,remaining=len(rem))
def run(resume=False):
    total=Counter()
    missing=[]
    for i in range(1,21):
        if resume and not paths(i)[0].is_file():
            missing.append(i);continue
        total+=check(i)[1]
    print('Partial' if missing else 'Complete range',dict(total),'missing',missing,flush=True)
    if missing or total['remaining']:return 2
    assert total['roots']==20
    print('All seven-basis profiles excluded.')
if __name__=='__main__':raise SystemExit(run('--resume' in sys.argv))
