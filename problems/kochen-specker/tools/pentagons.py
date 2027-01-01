"""Two five-cycles of bases. Enumerate all symmetry cases and check their traces."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
if not __debug__:
    raise SystemExit("Keep assertions enabled.")

RANGE = range(5)
INDEX = Path('cert/pentagons.json')
DEFAULT = Path('scratch/pent')
# P is a private ray within a pentagon, C a shared ray, S a vertex in an isolated basis.
TYPES = ('S','P','SS','PS','PP','C','PSS','PPS','CS','PC')
# Images, in order, of the centres in the first cycle. A dash marks an unmatched centre.
MATCHES = ('0----','02---','0-2--','024--','02-3-','0241-','02413')
D5 = [tuple((s*x+d)%5 for x in RANGE) for s,d in product((1,-1), RANGE)]


def orbit(pairs):
    return {tuple(sorted((a[x],b[y]) if not flipped else (b[y],a[x]) for x,y in pairs))
            for a,b,flipped in product(D5,D5,(0,1))}


def matches():
    def adjacent(i,j):
        return (i-j)%5 in (1,4)
    candidates = set()
    for n in range(1,6):
        for A in combinations(RANGE,n):
            for B in permutations(RANGE,n):
                if all(not adjacent(A[i],A[j]) or not adjacent(B[i],B[j])
                       for i,j in combinations(range(n),2)):
                    candidates.add(tuple(zip(A,B)))
    sizes = []
    for code in MATCHES:
        pairs = [(i,int(v)) for i,v in enumerate(code) if v!='-']
        covered = orbit(pairs)
        assert covered and covered<=candidates
        sizes.append(len(covered))
        candidates.difference_update(covered)
    assert not candidates
    print("Distinct nonempty matchings",sum(sizes),"in orbits",sizes)


def roles():
    candidates = set()
    for mask in range(1024):
        # Only the second pentagon. Bit i denotes the private ray of side i.
        # Bit 5+i denotes centre i. No two contacts may be within distance 2.
        side = [i for i in RANGE if mask>>i&1]
        centre = [i for i in RANGE if mask>>(5+i)&1]
        if len(centre)>1 or any((i-j)%5 in (1,4) for i,j in combinations(side,2)):
            continue
        if not all((j-i)%5==3 for i in side for j in centre):
            continue
        for singles in range(3):
            weight = len(side)+2*len(centre)+singles
            if 1<=weight<=3:
                candidates.add((tuple(side),tuple(centre),singles))
    parts=[]
    for nr,role in enumerate(TYPES):
        p,c,s = (role.count(letter) for letter in "PCS")
        assert len(role)==p+c+s
        if p==2:
            seed=(0,2)
        else:
            seed=tuple(range(p))
        shared=(3 if p else 0,) if c else ()
        covered=set()
        for perm in D5:
            def image(i):
                targets={perm[i],perm[(i+1)%5]}
                return next(j for j in RANGE if {j,(j+1)%5}==targets)
            covered.add((tuple(sorted(map(image,seed))),tuple(perm[j]for j in shared),s))
        assert covered and covered<=candidates
        candidates-=covered
        parts.append(len(covered))
        for j in range(len(role)):
            sub=role[:j]+role[j+1:]
            assert not sub or sub in TYPES[:nr]
    assert not candidates
    print("Neighbour types before relabelling the two triples",parts)


def basis_shape(bases):
    """Check the exact incidence pattern, without trusting a root index or specific labels."""
    if len(bases)!=12 or len(set(bases))!=12 or any(v.bit_count()!=3 or v>>26 for v in bases):
        return False
    if sum(bool(sum(1 for v in bases if (v>>i)&1))for i in range(26))!=26:
        return False
    if any((v&w).bit_count()>1 for v,w in combinations(bases,2)):
        return False
    g={v:{w for w in bases if v!=w and v&w} for v in bases}
    remaining=set(g)
    parts=[]
    while remaining:
        start=remaining.pop()
        comp={start}
        todo=[start]
        while todo:
            v=todo.pop()
            for w in g[v]-comp:
                comp.add(w)
                remaining.remove(w)
                todo.append(w)
        if len(comp)>1 and any(len(g[v])!=2 for v in comp):
            return False
        parts.append(len(comp))
    return sorted(parts)==[1,1,5,5]


def two_cycles():
    B=[7<<20,7<<23]
    for j in (0,10):
        for i in RANGE:
            B.append((1<<j+i)|(1<<j+5+i)|(1<<j+5+(i+1)%5))
    assert basis_shape(B)
    assert not basis_shape(B[:-1]+[B[2]])
    matches()
    roles()


def read(i,p,reader):
    p=Path(p)
    before=hashlib.sha256(p.read_bytes()).hexdigest()
    s=subprocess.check_output([reader,str(i),p],text=True).strip()
    m=re.fullmatch(r'Case (\d+) words (\d+) signs (\d+) capacity (\d+) angle (\d+) need (\d+) marking (\d+)',s)
    assert m and int(m[1])==i
    stats=dict(zip(('words','signs','capacity','angle','need','marking'),map(int,m.groups()[1:])))
    assert stats['words']==sum(v for k,v in stats.items()if k!='words')
    h=hashlib.sha256()
    count=0
    with gzip.open(p,'rb')as f:
        while data:=f.read(1<<20):
            count+=len(data)
            h.update(data)
    assert count==4*stats['words'] and before==hashlib.sha256(p.read_bytes()).hexdigest()
    print(s,flush=True)
    return {'case':i,'counts':stats,'sha256':h.hexdigest()}


def negative(reader,path):
    # Mutate the small control in a private directory. A compressed stream may not
    # contain extra proof words or a deferral, even if its prefix is correct.
    raw=gzip.decompress(Path(path).read_bytes())
    assert len(raw)>4
    with tempfile.TemporaryDirectory(dir='scratch',ignore_cleanup_errors=True)as work:
        p=Path(work)/'test.gz'
        for change in (raw[:-4],raw+b'\0'*4,b'\xfd\xff\xff\xff',b'\x01\0\0\0',b'\0'*4):
            p.write_bytes(gzip.compress(change,mtime=0))
            answer=subprocess.run([reader,'16',p],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            assert answer.returncode!=0
        p.unlink()
    print("Rejected all five altered streams.")


def run(reader,ensure,compare=True):
    two_cycles()
    table=[]
    stats=Counter()
    for i in range(16,-1,-1):
        p=ensure(i)
        row=read(i,p,reader)
        if i==16:
            negative(reader,p)
        table.append(row)
        stats.update(row['counts'])
    table.reverse()
    if compare:
        assert table==json.loads(INDEX.read_text())
    print("All 17 cases checked",dict(stats))
    return table


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cases-only',action='store_true')
    args=p.parse_args()
    if args.cases_only:
        two_cycles()
    else:
        run(DEFAULT/'reader',lambda i:DEFAULT/f'{i}.gz')
