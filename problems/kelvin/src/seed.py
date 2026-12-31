"""Finder only. Write rounded anchors for exact coefficient recovery."""
from flat import *
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'proofs'))
from certificate import REP,sites,quotient,combinations_with_diag
def save(P,path):
    out=[]
    for i in REP:
        c=cell(i)
        assert sites(i)==[(int(j),tuple(map(int,r*2))) for j,r in zip(c.indices,c.offsets)]
        for a,b in combinations_with_diag(quotient(i)):
            out.append(int(round(P[i][a,b]*1e12)))
    Path(path).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':
    if len(sys.argv)>1:
        z=np.load(sys.argv[1]);P=[z['arr_'+str(i)] for i in range(8)]
    else:
        from gram import search
        P,e=search(2,.4,.005,1001)
        assert e<1e-8
    save(P,'proofs/seed.json')
