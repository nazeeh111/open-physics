"""Check the printed one-based presentation directly, including every forcing step."""
from pathlib import Path
from itertools import combinations
import re,json
if not __debug__:raise SystemExit('Use Python without -O')
doc=Path('UPPER.md').read_text().replace('−','-')
names={}
for line in doc.splitlines():
 if line.startswith('|') and '(' in line and line.count('|')==7:
    for i in (1,3,5):
        a,v=line.split('|')[i:i+2]
        if not a:continue
        assert int(a) not in names
        names[int(a)]=tuple(map(int,v.strip('()').split(',')))
V=range(1,32)
assert sorted(names)==list(V)
assert [list(names[i]) for i in V]==json.loads(Path('cert/upper.json').read_text())['rays']
def perp(i,j):
    return sum(x*y for x,y in zip(names[i],names[j]))==0
edges={frozenset((i,j)) for i,j in combinations(V,2) if perp(i,j)}
bases={frozenset(t) for t in combinations(V,3) if all(perp(*u) for u in combinations(t,2))}
sides={frozenset(u) for b in bases for u in combinations(b,2)}
def parse(k):
    z=[frozenset(map(int,m.split(','))) for m in re.findall(r'\(([0-9,]+)\)',doc.split('```')[k])]
    assert len(z)==len(set(z))
    return set(z)
assert parse(1)==bases and parse(3)==edges-sides
def ints(row):return list(map(int,row.strip('()').split(',')))
roots=set()
for line in doc.split('## Six cases')[1].splitlines():
 if not re.match(r'^\|[123],',line):continue
 _,start,steps,bad,_=line.split('|')
 marked=ints(start)
 roots.add(tuple(marked))
 for j in ints(steps):
    zero={i for i in V if any(perp(i,v) for v in marked)}
    assert j not in marked and j not in zero and any(b-zero=={j} for b in bases)
    marked.append(j)
 t=frozenset(ints(bad))
 assert t in bases and all(any(perp(i,v) for v in marked) for i in t)
assert roots=={(1,4),(1,5),(2,4),(2,5),(3,6),(3,9)}
print('Verified the printed vectors, 17 bases, 20 additional pairs and 6 chains.')
