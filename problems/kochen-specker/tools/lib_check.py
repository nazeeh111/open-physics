from pathlib import Path
import sys,json
from collections import Counter
from check import decode,geometry
from chart_check import verify_chart
from sign_check import sign_check
from itertools import combinations
def verify(line,mode,proof,known=None):
    name,i,g=line.split('\t')
    G=decode(g.encode())
    if mode=='square':assert any(len(a&b)>1 for a,b in combinations(G,2))
    elif mode=='real':
        from legacy import validate
        assert int(i)==proof and name=='min.g6' and proof in (622,713)
        rays=json.loads(Path(f'cert/library/real{proof}.json').read_text())
        code,count,tri=validate(rays,{622:{2,4,9},713:{0,1,2,3}}[proof])
        assert code==g
    elif mode=='map':
        j,images=proof
        H=known[j]
        assert len(images)==len(set(images))==len(H)
        assert all(0<=v<len(G) for v in images)
        assert all(images[y] in G[images[x]] for x,S in enumerate(H) for y in S)
    elif mode=='S':sign_check(G,proof)
    elif mode=='X':verify_chart(G,proof)
    elif mode=='Y':
        sub,plan=proof
        assert len(set(sub))==len(sub) and all(0<=i<len(G) for i in sub)
        verify_chart([{j for j,b in enumerate(sub) if b in G[a]} for a in sub],plan)
    else:geometry(G,mode,proof)
def main():
    if not __debug__:raise SystemExit('Run without -O')
    lines=Path('ref/library/recovered.tsv').read_text().splitlines()
    seen=Counter();known={}
    for i,row in enumerate(Path(sys.argv[1]).read_text().splitlines(),1):
        j,kind,p=json.loads(row)
        assert i==j
        try:verify(lines[i-1],kind,p,known)
        except Exception:
            print('Error:',i,kind,flush=True);raise
        if kind!='real':known[i]=decode(lines[i-1].split('\t')[2].encode())
        seen[kind]+=1
        if i%500==0:print(i,seen,flush=True)
    assert sum(seen.values())==int(sys.argv[2])
    print('checked',sum(seen.values()),seen)
if __name__=='__main__':main()
