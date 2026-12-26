"""Prepare exact rectangular-congruence checks. All arithmetic in the
generated Lean modules is rechecked by the kernel, including every output digit.
"""
from pathlib import Path
import gzip
import json
from hashlib import sha256
from packgram import BIAS, WIDTH, SCALE, digits, encode, require
import argparse


def matrix(tri):
    n = len(tri)
    require(all(len(r) == n-i for i,r in enumerate(tri)), 'matrix dimensions')
    return [[tri[min(i,j)][abs(i-j)] for j in range(n)] for i in range(n)]


def transform(H, S, n):
    require(len(H) == len(S), 'transform dimensions')
    tmp = [[0 for _ in range(n)] for _ in range(n)]
    for u, row in enumerate(S):
        for v, col in enumerate(S):
            t=H[u][v]
            for i,a in row:
                for j,b in col:
                    tmp[i][j] += a * b * t
    return tmp


def transformed(tag, S, K, scale):
    m = len(S)
    n = len(K)
    require(0 < m <= n and all(len(row) == n for row in K), tag)
    columns = [[] for _ in range(n)]
    for r,row in enumerate(S):
        for j,a in row:
            require(0<=j<n and type(a)==int, 'bad entry')
            columns[j].append((r,a))
    require(max(sum(abs(t) for i,t in row) for row in columns)<=64, 'large column')
    data='[\n  '+',\n  '.join('['+', '.join(f'({i}, {x})' for i,x in col)+']'
                                 for col in columns)+']'
    values = [encode((x*scale + BIAS for x in row), WIDTH) for row in K]
    return f"""
namespace CQC.Cover.Packed.{tag}

def basis : Columns {m} := {data}

def fullRows : List ℕ := {digits(values)}

theorem agreement : raised basis (entry {m} rows) = entry {n} fullRows := by
  decide +kernel

theorem full_positive (z : Fin {n} → ℂ) :
    0 ≤ value (decoded {n} (entry {n} fullRows)) z :=
  certified_image (L := basis) (by decide +kernel) (by decide +kernel) passed agreement z

end CQC.Cover.Packed.{tag}

#print axioms CQC.Cover.Packed.{tag}.agreement
#print axioms CQC.Cover.Packed.{tag}.full_positive
"""


def output(out, tag, content):
    name='Lift'+tag[4:]
    pre=f'import CQC.GramLift\nimport CQC.{tag}\n\n'
    pre+='set_option maxRecDepth 16000\nset_option maxHeartbeats 22000000\n'
    text=pre+content
    (out/(name+'.lean')).write_text(text)
    print(sha256(text.encode()).hexdigest(),name,tag,flush=True)


def generate(root, maps, out):
    for key in ('H00','H01'):
        data=json.loads(gzip.decompress((root/'endpoints'/(key+'.gz')).read_bytes()))
        require(type(data['den']) is int and data['den'] > 0,'cap denominator')
        for i,(S,tri) in enumerate(data['forms']):
            H=matrix(tri)
            K=transform(H,S,105 if i<4 else 90)
            tag=f'Gram{key}Block{i}'
            output(out,tag,transformed(tag,S,K,SCALE))
    data=json.loads(gzip.decompress((root/'small.gz').read_bytes()))
    ms=json.loads(maps.read_bytes())
    for key,blocks in data.items():
        for i,block in enumerate(blocks):
            tag=f'GramSmall{key}Block{i}'
            d,*tri=block
            require(type(d) is int and d > 0,'small denominator')
            K=matrix(tri)
            S=[[(int(k),v) for k,v in row.items()] for row in ms[tag]['basis']]
            require(ms[tag]['den']==d*(1<<24),tag)
            output(out,tag,transformed(tag,S,K,SCALE<<24))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('maps',type=Path)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    generate(args.source,args.maps,args.output)
