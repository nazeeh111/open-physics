"""Prepare rank-64 forms for each small-square witness."""
from pathlib import Path
import json, gzip, argparse
from hashlib import sha256
from packgram import prepare, lean, require

INFLATION = 1 << 24


def arrange(block, info):
    d, *tri = block
    require(type(d) is int and d > 0, 'small denominator')
    n = 75
    require(len(tri)==n and all(len(row)==n-i for i,row in enumerate(tri)), 'small shape')
    def H(i,j):
        return tri[min(i,j)][abs(i-j)]
    keep=info['keep']
    omit=info['omit']
    require(len(keep)==64 and sorted(keep+omit)==list(range(n)), 'partition')
    basis=[{j:1} for j in keep]
    for j, rel in zip(omit, info['relations'], strict=True):
        rel={int(k):x for k,x in rel.items()}
        require(rel[j]==1 and set(rel).issubset(keep+[j]), 'unit kernel pivot')
        for i, k in enumerate(keep):
            if k in rel:basis[i][j]=-rel[k]
    B=[[H(i,j) for j in keep] for i in keep]
    check=[[0]*n for _ in range(n)]
    for u, row in enumerate(basis):
        for v, col in enumerate(basis):
            t=B[u][v]
            for i, a in row.items():
                for j, b in col.items():
                    check[i][j]+=a*t*b
    require(all(check[i][j]==H(i,j) for i in range(n) for j in range(n)), 'factorization')
    inner=[[t*INFLATION for t in row[i:]] for i,row in enumerate(B)]
    return d*INFLATION,basis,inner


def main():
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('out',type=Path)
    a=p.parse_args()
    raw=json.loads(gzip.decompress(a.source.read_bytes()))
    info=json.loads(Path(__file__).with_name('small-null.json').read_bytes())
    a.out.mkdir(parents=True,exist_ok=True)
    summaries={}
    for key, forms in raw.items():
        require(len(forms)==4 and key.isdigit() and len(key)==2, 'vertex')
        for i,block in enumerate(forms):
            den,basis,inner=arrange(block,info[str(i)])
            rows, cols, pivot, radius=prepare([basis,inner])
            tag=f'GramSmall{key}Block{i}'
            text='import CQC.GramPacked\n\nset_option maxRecDepth 12000\nset_option maxHeartbeats 10000000\n'
            text+=lean(rows,cols,tag)
            (a.out/(tag+'.lean')).write_text(text)
            summaries[tag]={'den':den,'basis':basis}
            print(sha256(text.encode()).hexdigest(),tag,len(rows),radius,flush=True)
    require(len(summaries)==40,'vertex count')
    (a.out.parent/'small-maps.json').write_text(json.dumps(summaries,sort_keys=True))


if __name__=='__main__':
    main()
