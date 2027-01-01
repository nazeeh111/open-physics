"""Convert C++ product proofs and handle the exceptional cases with distinct methods."""
from polar import *
from signs import prove
import lzma
def complete(index,a):
    sign,budget=prove(a,300)
    if type(sign)==list:return 'S',sign
    for m in ('A','A+'):
        pf=find(a,m)
        if pf:return m,pf
    return 'open',None
def bundle(files,f,out):
    gg=[g for file in files for g in Path(file).read_text().splitlines()]
    stats=Counter()
    with lzma.open(out,'wt',preset=2) as dest:
        for k,line in enumerate(open(f),1):
            j,p=json.loads(line)
            assert j==k
            tag='P'
            if p is None:
                tag,p=complete(j,g6(gg[j-1]))
                print(j,tag,flush=True)
            stats[tag]+=1
            print(json.dumps([j,tag,p],separators=(',',':')),file=dest)
        assert k==len(gg)
    print(stats,flush=True)
if __name__=='__main__':
    base=Path('ref/ks/robot-research/data')
    if len(sys.argv)==1:
        files=[base/'order26/candidates-sparse-part.g6']+[base/'symmetric'/f for f in ['u.28.2.g6','big30.g6','open_all.g6']]
        bundle(files,'scratch/sym.jsonl','cert/sym.jsonl.xz')
    else:bundle(sys.argv[3:],sys.argv[1],sys.argv[2])
