"""Compare every decoded graph to its original record and check the published inputs."""
import hashlib
from pathlib import Path
from check import decode
def catalogue():
    rows=Path('ref/library/recovered.tsv').read_text().splitlines()
    assert len(rows)==4260
    count=0
    for entry in Path('ref/library/index.txt').read_text().splitlines():
        fname,digest,n,_=entry.split(' ',3)
        file=Path(fname)
        data=file.read_bytes()
        assert hashlib.sha256(data).hexdigest()==digest
        lines=data.splitlines()
        assert len(lines)==int(n)
        for idx,line in enumerate(lines,1):
            label,num,code=rows[count].split('\t')
            count+=1
            assert label==file.name and int(num)==idx
            H=decode(code.encode())
            if label in ('min.g6','unemb-z3.txt'):
                assert line==code.encode()
            else:
                v,e,*edges=line.split()
                assert int(v)==len(H) and int(e)==len(edges)
                required={frozenset(map(int,x.split(b'-'))) for x in edges}
                assert len(required)==len(edges)
                assert required=={frozenset((i,j)) for i,S in enumerate(H) for j in S}
    assert len(rows)==count
    print('Compared',count,'graphs to their seven source files')
if __name__=='__main__':catalogue()
