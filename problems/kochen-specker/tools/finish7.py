"""Verify all seven-basis cases, including each split and algebraic proof."""
import sys,re,subprocess,json
from pathlib import Path
from collections import Counter
import seven
from eq20 import instructions
from check import geometry
from chart_check import verify_chart
from sign_check import sign_check
if not __debug__:raise SystemExit('Assertions required')
def finish(j):
    rows,stats=seven.check(j)
    pending=list(map(int,rows))
    assert len(pending)==stats['remaining'] and pending==sorted(set(pending))
    dest=Path(f'cert/seed7/t{j:02d}.jsonl')
    if not pending:
        assert not dest.exists()
        return stats
    n=21 if j<=14 else 22
    _,p=seven.paths(j)
    table=p.read_text().splitlines()
    data=[];assert len(table)==stats['exposed']
    with dest.open() as f:
        for idx in pending:
            assert 1<=idx<=len(table)
            name,N,T,J,*a=table[idx-1].split()
            assert name=='C' and (int(N),int(T),int(J))==(n,7,j) and len(a)==n
            mask=[int(v,16) for v in a]
            G=[{i for i in range(n) if v>>i&1} for v in mask]
            k,tag,u=json.loads(f.readline())
            assert k==idx and tag in ('P','X','I','S')
            stats[tag]+=1
            if tag=='I':
                data.append(str(n)+' '+' '.join(str(m) for m in mask)+'\n')
                data.extend(instructions(u))
            elif tag=='X':verify_chart(G,u)
            elif tag=='S':sign_check(G,u)
            else:geometry(G,tag,u)
        assert f.read()==''
    if data:
        r=subprocess.run(['scratch/cosines'+str(n)],text=True,input=''.join(data),capture_output=True,check=True)
        m=re.fullmatch(str(stats['I'])+r' cases checked with (\d+) interval leaves\n',r.stdout)
        assert m and not r.stderr
        stats['leaves']=int(m[1])
    print('Verified additional proofs for profile',j,dict(stats),flush=True)
    return stats
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    assert all(1<=i<=20 for i in args)
    total=Counter()
    for j in args or range(1,21):total+=finish(j)
    assert sum(total[t] for t in ['I','P','X','S'])==total['remaining']
    print('Checked profiles',dict(total),flush=True)
    if not args:
        assert total['roots']==20
        print('All seven-basis profiles closed.')
