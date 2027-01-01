"""Proof checker for all connected basis arrangements with minimum incidence two."""
from check import *
from sign_check import sign_check
from chart_check import verify_chart
import lzma
def allrows(key):
    data=Path(f'cert/core/{key}.g6').read_bytes().splitlines()
    tally=Counter()
    with lzma.open(f'cert/core/{key}.jsonl.xz','rt') as stream:
        for j,row in enumerate(data,1):
            k,mode,p=json.loads(stream.readline())
            assert k==j
            G=decode(row)
            for v,S in enumerate(G):
                assert len(S)>=4 and all(len(G[j]&S)==1 for j in S)
            if mode=='S':sign_check(G,p)
            elif mode=='X':verify_chart(G,p)
            else:geometry(G,mode,p)
            tally[len(G),mode]+=1
            if j%5000==0:print('checked',j,flush=True)
        assert not stream.read()
    print(key,len(data),sorted(tally.items()),flush=True)
if __name__=='__main__':
    for key in sys.argv[1:]:allrows(key)
