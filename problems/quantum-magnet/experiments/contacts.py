"""Short-range binary grid. Build every check, verify local commutation and
seam maps, count the two simulated lattice axes, and delete excess contacts.

No symbolic algebra dependency. Run ./run experiments/contacts.py to check
the recorded output. Only --record replaces the JSON file.
"""
from __future__ import annotations
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json

FILE = Path(__file__).resolve()
ROOT = FILE.parents[1]


def expect(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def row_rank(rows):
    table = {}
    for row in rows:
        s = sum(1 << v for v in row)
        while s:
            j = s.bit_length()
            if j not in table:
                table[j] = s
                break
            s ^= table[j]
    return len(table)


def xor_words(words):
    a = set()
    for row in words:
        a.symmetric_difference_update(row)
    return a


def transpose(checks,n):
    columns = [set() for i in range(n)]
    for j,row in enumerate(checks):
        for i in row:
            columns[i].add(j)
    return columns


def coordinate(m, scale, base, p, width):
    columns = []
    for t in range(base*scale**m):
        mark = next((j for j in range(m) if t % scale**(j+1) == p*scale**j),None)
        if mark is not None:
            columns.extend([(t,1<<mark)]*width)
        columns.append((t,0))
    return columns


def ramps(t,p,m):
    # Ordinary base-six words on the lower digits.
    a = []
    f,B = 0,1
    for _ in range(m):
        t,d = divmod(t,6)
        reserved = (d==p-1 or d==p)
        a.append(B-f if d==p-1 else (f if d==p else B))
        f = B*(d - (d>p-1) - (d>p)) + (0 if reserved else f)
        B *= 4
    return a


class Device:
    def __init__(self,m,base,width=3,reverse=False,flat=None):
        self.m, self.base = m, base
        self.axis = [coordinate(m,6,base,p,width) for p in (3,2)]
        self.L = len(self.axis[0])
        expect(len(self.axis[1])==self.L,"unequal sides")
        self.reverse, self.flat = reverse, flat
        self.sites, self.ids, self.missing, self.anchors = [], [], [], []
        self.height = [[ramps(t,p,m) for t,_ in v] for p,v in zip((3,2),self.axis)]
        for y,(b,j) in enumerate(self.axis[1]):
            for x,(a,i) in enumerate(self.axis[0]):
                self.missing.append(i|j)
                self.anchors.append((a,b))
                face = {}
                for g in range(2**m):
                    if g & (i|j):
                        continue
                    z = sum(min(u,v) for t,(u,v) in enumerate(
                        zip(self.height[0][x],self.height[1][y])) if g >> t & 1)
                    expect(0<=z<self.L, "invalid height")
                    face[g] = len(self.sites)
                    self.sites.append((x,y,z))
                self.ids.append(face)
        self.faces = [set() for _ in self.sites]
        self.stars = []
        self.edges = []
        self.positive = []
        self.where = []
        self.corners = []
        self.tracks = []
        self.splits = []
        for y in range(self.L):
            for x in range(self.L):
                i = self.cell(x,y)
                self.add_edge(i,self.cell(x-1,y))
                self.add_edge(i,self.cell(x,y-1))
        for y in range(self.L):
            for x in range(self.L):
                self.add_vertex(x,y)

    def cell(self,x,y):
        return x % self.L + self.L*(y % self.L)

    def plus(self,j):
        return ((j.bit_length()-1)%2==0) != self.reverse if self.flat is None else self.flat

    def add_edge(self,f,g):
        j = self.missing[f] ^ self.missing[g]
        expect(j.bit_count()<=1,"consecutive contacts")
        if j and self.missing[f] & j:
            f,g = g,f
        tracks = []
        def put(labels,pivot):
            q = len(self.where)
            self.where.append(self.sites[pivot])
            tracks.append((q,pivot))
            self.tracks.append(len(self.edges))
            for a in labels:
                self.faces[a].add(q)
            self.positive.append(set(labels))
        for k,u in self.ids[g].items():
            v = self.ids[f][k]
            if not j:
                put([u,v],v)
            else:
                w = self.ids[f][k|j]
                if self.plus(j):
                    put([u,v,w],u)
                else:
                    put([u,v],v)
                    put([u,w],w)
        self.edges.append(tracks)

    def add_vertex(self,x,y):
        f,h,k,s = [self.cell(a,b) for a,b in ((x,y),(x-1,y),(x,y-1),(x-1,y-1))]
        adj = [f,h,k,s]
        zero,omit = self.missing[f],0
        for a in adj:
            zero &= self.missing[a]
            omit |= self.missing[a]
        varying = omit ^ zero
        repeated = sum(1<<l for l in range(self.m)
                       if varying & (1<<l) and self.plus(1<<l))
        around = [2*f,2*k,2*f+1,2*h+1]
        for label in range(2**self.m):
            if label & (zero|repeated):
                continue
            selected = {v for a in adj for w,v in self.ids[a].items()
                        if not (label^w) & ~(repeated|self.missing[a])}
            support = set()
            for t in around:
                marks = [q for q,p in self.edges[t] if p in selected]
                support.update(marks)
                slots = set().union(*(self.positive[q] for q,_ in self.edges[t]))
                expect(xor_words(self.positive[q] for q in marks) == (selected & slots),
                       "invalid vertex restriction")
            self.stars.append(support)
            self.corners.append((x,y))

    def prune(self):
        """Replace six-body stars and faces with one added pin per split."""
        for dim,(rows,opposite) in enumerate(((self.stars,self.faces),(self.faces,self.stars))):
            adj = transpose(opposite,len(self.where))
            for i,s in enumerate(rows.copy()):
                if len(s)<=5:
                    continue
                expect(len(s)==6,"unexpected long row")
                if dim==0:
                    pair = {min(v for v in s if self.tracks[v]%2==k) for k in range(2)}
                else:
                    dirs = Counter(self.tracks[v] for v in s)
                    pair = {v for v in s if dirs[self.tracks[v]]==1}
                expect(len(pair)==2,"bad port assignment")
                changed = xor_words(adj[v] for v in pair)
                expect(len(changed)==4 and max(len(opposite[j]) for j in changed)<=4,
                       "two splits use one row")
                q = len(self.where)
                self.where.append(self.where[min(pair)])
                rows[i] = (s - pair) | {q}
                rows.append(pair | {q})
                for j in changed:
                    opposite[j].add(q)
                self.splits.append((dim,i,q,sorted(pair)))

    def stats(self, rank=True):
        n = len(self.where)
        sx,sz = transpose(self.stars,n),transpose(self.faces,n)
        for row in self.stars:
            expect(not xor_words(sz[i] for i in row), "anticommuting X,Z")
        logical = n-row_rank(self.faces)-row_rank(self.stars) if rank else None
        if rank:
            expect(logical==2, "wrong number of logical qubits")
        mix = Counter((len(a),len(b)) for a,b in zip(sx,sz))
        def dist(i,j):
            return sum(min(abs(x-y),self.L-abs(x-y)) for x,y in zip(self.where[i],self.where[j]))
        rows = self.stars+self.faces
        hist = Counter(map(len,rows))
        return dict(qubits=n, k=logical, rows=list(map(len,(self.stars,self.faces))),
                    weights=sorted(hist.items()), max_weight=max(hist),
                    max_degree=max(sum(q) for q in mix),
                    degree_histogram=sorted([a,b,n] for (a,b),n in mix.items()),
                    max_diameter=max(dist(i,j) for s in rows for i,j in combinations(s,2)),
                    max_density=max(Counter(self.where).values()), junctions=mix[3,3],
                    split_count=len(self.splits))

    def logical(self):
        """Parallel horizontal cuts: add a transmitted section or test its value."""
        L = self.L
        mask = sum(1 << i for i in range(self.m) if self.plus(1 << i))
        x, z = [set() for _ in range(L)], [set() for _ in range(L)]
        across = [(a % L,a//L) for a in range(L*L)]
        for f,(i,j) in enumerate(across):
            other = self.cell(i,j-1)
            # The pivot used to decompose a b section can be on either side.
            for q,p in self.edges[2*f+1]:
                source = f if p in self.ids[f].values() else other
                g, = (g for g,v in self.ids[source].items() if v==p)
                if not (g & ~mask):
                    x[i].add(q)
                if sum(v in self.positive[q] and not (u & mask)
                       for u,v in self.ids[f].items())%2:
                    z[j].add(q)
        for dim,row,q,pair in self.splits:
            # X splitting maps the Z operators, and conversely.
            for v in z if dim==0 else x:
                if len(set(pair)&v)%2:
                    v.add(q)
        V = transpose(self.stars,len(self.where))
        F = transpose(self.faces,len(self.where))
        expect(all(not xor_words(F[i] for i in a) for a in x),"X not closed")
        expect(all(not xor_words(V[i] for i in a) for a in z),"Z not closed")
        expect(all(len(a & b)%2==1 for a in x for b in z),"wrong crossing parity")
        # Tensor-basis proof says each axis changes by stabilizers only.
        for family,presentation in [(x,self.stars),(z,self.faces)]:
            expect(row_rank(presentation+[row ^ family[0] for row in family[1:]]) ==
                   row_rank(presentation), "extra logical hidden in the copies")
        if L%2==0:
            x.pop()
            z.pop()
        return x,z

    def describe(self, ranks=True):
        before = self.stats(rank=ranks)
        self.prune()
        after = self.stats(rank=ranks) if self.splits else before.copy()
        X,Z = self.logical()
        expect(after["max_weight"]<=5 and after["max_degree"]<=6,"excess contacts")
        return dict(side=self.L, m=self.m, base=self.base, reverse=self.reverse,
                    uniform_sign=self.flat, before=before, after=after,
                    cut_lengths=[sorted(Counter(map(len,f)).items()) for f in [X,Z]])


def compute():
    runs = []
    for m,b,mode,rev in ((1,1,None,False),(1,1,None,True),(2,1,None,False),
                         (2,1,None,True),(2,1,True,False),(2,1,False,False)):
        report = Device(m,b,reverse=rev,flat=mode).describe()
        runs.append(report)
        print(m,mode,rev,report["after"]["qubits"],report["after"]["junctions"],
              report["after"]["split_count"],flush=True)
    return dict(sources={FILE.name:hashlib.sha256(FILE.read_bytes()).hexdigest()},runs=runs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    path = ROOT/"runs"/"contacts.json"
    result = compute()
    raw = json.dumps(result,indent=2,allow_nan=False)+"\n"
    if args.record:
        path.write_text(raw)
    else:
        expect(json.loads(path.read_text()) == json.loads(raw),"record changed")


if __name__ == "__main__":
    main()
