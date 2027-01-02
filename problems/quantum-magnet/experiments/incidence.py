"""An explicit local CSS check reduction and finite path tests.

All matrices are binary. The final validation compares stabilizer row spaces
under an independently propagated circuit; it does not infer equality from k.
Use ./run experiments/incidence.py [--record]. The record option replaces
runs/incidence.json.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import itertools
import json
from pathlib import Path

import rectangles as grid

HERE = Path(__file__).resolve()
ROOT = HERE.parents[1]


def check(condition, text):
    if not condition:
        raise ValueError(text)


def reduce_rows(rows):
    pivots = {}
    for row in rows:
        while row:
            a = max(row)
            if a not in pivots:
                pivots[a] = row
                break
            row = row ^ pivots[a]
    return pivots


def data(n, x, z):
    weights, degrees = [], []
    for rows in (x, z):
        weights.append(max(map(len, rows), default=0))
        degrees.append(Counter(i for row in rows for i in row))
    incident = [[] for _ in range(n)]
    for j, row in enumerate(x):
        for i in row:
            incident[i].append(j)
    for row in z:
        touched = Counter(j for i in row for j in incident[i])
        check(not any(v & 1 for v in touched.values()), "odd CSS overlap")
    dx, dz = degrees
    k = n - len(reduce_rows(x)) - len(reduce_rows(z))
    return dict(n=n, k=k, checks=[len(x),len(z)], weight=weights,
                degree=[max(a.values(),default=0) for a in degrees],
                total=max((dx[i]+dz[i] for i in range(n)),default=0),
                both_three=sum(dx[i]>=3 and dz[i]>=3 for i in range(n)))


def same_span(a, b):
    A, B = reduce_rows(a), reduce_rows(b)
    check(len(A) == len(B), "ranks differ")
    for row in B.values():
        while row:
            i = max(row)
            check(i in A, "missing generator")
            row = row ^ A[i]


def propagate(rows, cnots, x_axis):
    # Transpose the check list for independent Clifford propagation.
    columns = {}
    for j,row in enumerate(rows):
        for i in row:
            columns.setdefault(i,set()).add(j)
    for a,b in cnots:
        if not x_axis:
            a,b = b,a
        columns.setdefault(b,set()).symmetric_difference_update(columns.get(a,()))
    ans = [set() for _ in rows]
    for i,ids in columns.items():
        for j in ids:
            ans[j].add(i)
    return ans


def join_components(W, G):
    adj = [[] for _ in W]
    for i,j in G:
        adj[i].append(j)
        adj[j].append(i)
    seen = set()
    spare = []
    for i in range(len(W)):
        if i in seen:
            continue
        pool = [i]
        seen.add(i)
        for j in pool:
            for b in adj[j]:
                if b not in seen:
                    seen.add(b)
                    pool.append(b)
        ports = [q for q in pool for _ in range(3-len(adj[q]))]
        check(len(ports)>=2, "connection needs two free ports")
        spare.append(ports)
    for i in range(1,len(spare)):
        G.append((spare[i-1].pop(),spare[i].pop()))
    return len(spare)


def tree(n, edges):
    adj = [[] for _ in range(n)]
    for k,(i,j) in enumerate(edges):
        adj[i].append((j,k))
        adj[j].append((i,k))
    parent = {0:(0,None)}
    order = [0]
    for q in order:
        for v,e in adj[q]:
            if v not in parent:
                parent[v] = q,e
                order.append(v)
    check(len(order)==n, "not connected")
    chords = sorted(set(range(len(edges))) - {e for _,e in parent.values()})
    return parent,order,chords


def cycles(n, edges):
    """Ordered lists of edges for fundamental cycles, including parallel edges."""
    parent,_,chords = tree(n,edges)
    def route(i):
        path = []
        while i:
            i,e = parent[i]
            path.append(e)
        return path
    result = []
    for e in chords:
        i,j = edges[e]
        a,b = route(i),route(j)
        while a and b and a[-1]==b[-1]:
            a.pop()
            b.pop()
        result.append(a + list(reversed(b)) + [e])
    return result


def disk(n, edges):
    """Return graph and its cycle rows. Edges of the original graph come first."""
    basis = cycles(n, edges)
    out = edges.copy()
    faces = []
    def link(i,j):
        check(i!=j,"self link")
        out.append((i,j))
        return len(out)-1
    last = [{i} for i in range(len(edges))]
    layer = list(range(n))
    total = n
    for cycle in basis:
        for active in (True,False):
            old = layer
            layer = list(range(total,total+n))
            total += n
            legs = [link(u,v) for u,v in zip(old,layer)]
            horiz,mid = [],{}
            for e,(a,b) in enumerate(edges):
                i,j = layer[a],layer[b]
                if active and len(cycle)>5 and e in cycle:
                    mid[e] = total
                    part = {link(i,total),link(total,j)}
                    total += 1
                else:
                    part = {link(i,j)}
                horiz.append(part)
                faces.append(last[e] | part | {legs[a],legs[b]})
            last = horiz
            if active and len(cycle)<=5:
                faces.append(set().union(*(horiz[e] for e in cycle)))
            elif active:
                N = len(cycle)
                inner = list(range(total,total+N))
                total += N
                spokes = [link(mid[e],inner[j]) for j,e in enumerate(cycle)]
                rings = [link(inner[j],inner[(j+1)%N]) for j in range(N)]
                for j,b in enumerate(cycle):
                    a = cycle[j-1]
                    v, = set(edges[a]) & set(edges[b])
                    sides = {q for e in (a,b) for q in horiz[e] if layer[v] in out[q]}
                    check(len(sides)==2, "wrong midpoint")
                    faces.append(sides | {spokes[j-1],spokes[j],rings[j-1]})
                s,t,base = 0,N-1,rings[N-1]
                while t-s>2:
                    take_first = s+t == N-1
                    u,v = (s+1,t) if take_first else (s,t-1)
                    chord = link(inner[u],inner[v])
                    faces.append({base,rings[s if take_first else t-1],chord})
                    s,t,base = u,v,chord
                faces.append({rings[s],rings[s+1],base})
    vertices = [set() for _ in range(total)]
    for k,(i,j) in enumerate(out):
        vertices[i].add(k)
        vertices[j].add(k)
    check(max(map(len,vertices[:n]))<=4 and max(map(len,vertices))<=5,
          "vertex over capacity")
    check(max(map(len,faces),default=0)<=5, "long cycle")
    check(len(reduce_rows(faces)) == len(out)-total+1,"incomplete disk")
    for f in faces:
        check(not any(v%2 for v in Counter(i for e in f for i in out[e]).values()),
              "open cycle")
    return out,vertices,faces


class Compiler:
    def __init__(self,n,x,z):
        self.n = n
        # Unsigned identity labels are fixed zero and require no gadget.
        x, z = [row for row in x if row], [row for row in z if row]
        self.x = list(map(set,x))
        self.z = list(map(set,z))
        self.base = data(n,x,z)
        self.extended = [list(map(set,x)),list(map(set,z))]
        self.cnots = []
        self.stats = Counter()

    def new(self,axis):
        i = self.n
        self.n += 1
        self.extended[axis].append({i})
        return i

    def copy(self):
        copies = [set() for _ in range(self.n)]
        degree = Counter(i for row in self.x for i in row)
        links = []
        prev = {}
        for row in self.x:
            for i in sorted(row):
                if degree[i]>1 and copies[i]:
                    j = self.new(0)
                    self.cnots.append((j,i))
                    row.symmetric_difference_update({i,j})
                    links.append({prev[i],j})
                else:
                    j = i
                if i not in copies[i]:
                    copies[i].add(i)
                copies[i].add(j)
                prev[i] = j
        self.x.extend(links)
        self.z = [set().union(*(copies[i] or {i} for i in z)) for z in self.z]

    def split(self,j,B):
        row = self.x[j]
        check(B < row and B, "bad split")
        k = self.new(0)
        self.cnots.extend((k,i) for i in sorted(B))
        self.x[j] = (row-B) | {k}
        self.x.append(B | {k})
        for z in self.z:
            if len(B & z)%2:
                z.add(k)

    def prepare(self):
        self.copy()
        for j,row in enumerate(self.x):
            if len(row)>3:
                self.split(j,set(sorted(row)[2:]))
        links = []
        for v in self.x:
            for i in sorted(v):
                c = self.new(0)
                self.cnots.append((c,i))
                v.symmetric_difference_update({i,c})
                links.append({i,c})
                for row in self.z:
                    if i in row:
                        row.add(c)
        self.x.extend(links)
        check(max(map(len,self.x),default=0)<=3,"vertex weight")

    def thicken(self):
        vertices = self.x
        incident = [set() for _ in range(self.n)]
        for v,x in enumerate(vertices):
            for i in x:
                incident[i].add(v)
        by_layer = []
        used = []
        for z in self.z:
            contacts = set().union(*(incident[i] for i in z))
            idx = next((a for a,(q,v) in enumerate(used)
                        if not v & contacts and not z & q),len(used))
            if idx==len(used):
                used.append((set(),set()))
                by_layer.append([])
            used[idx][0].update(z)
            used[idx][1].update(contacts)
            by_layer[idx].append(z)
        self.stats["layers"] = 2*len(used)+1
        horizontal = [list(range(self.n))]
        vertical = []
        self.z = []
        for _ in range(2*len(used)):
            prev = horizontal[-1]
            side = [self.new(0) for v in vertices]
            vertical.append(side)
            top = [self.new(1) for i in prev]
            horizontal.append(top)
            for i,check_ids in enumerate(incident):
                targets = {side[v] for v in check_ids} | {prev[i]}
                self.z.append(targets | {top[i]})
                self.cnots.extend((q,top[i]) for q in sorted(targets))
        self.x = []
        for t,cols in enumerate(horizontal):
            for v,x in enumerate(vertices):
                new = {cols[i] for i in x}
                if t>0:
                    new.add(vertical[t-1][v])
                if t<len(vertical):
                    new.add(vertical[t][v])
                self.x.append(new)
        for j,rows in enumerate(by_layer):
            t = 2*j+1
            for z in rows:
                W = [horizontal[t][i] for i in sorted(z)]
                touched = sorted(set().union(*(incident[i] for i in z)))
                vi = [v+len(vertices)*t for v in touched]
                original = [tuple(i for i,a in enumerate(W) if a in self.x[v]) for v in vi]
                check(all(len(o)==2 for o in original),"bad bottom attachment")
                c = join_components(W,original)
                self.stats["joined"] += c-1
                self.fill(W,original,vi,[vertical[t-1][v] for v in touched],
                          [vertical[t][v] for v in touched])

    def fill(self,W,original,vi,down,up):
        G,V,F = disk(len(W),original)
        parent,order,chords = tree(len(V),G)
        self.stats["fillings"] += 1
        self.stats["new_edges"] += len(G)
        self.stats["pentagons"] += sum(len(f)==5 for f in F)
        label = [self.new(0 if j in chords else 1) for j in range(len(G))]
        # X-pin chords are free variables. Start each tree-edge bit at the
        # desired parity at its child, then accumulate from the leaves up.
        for i in reversed(order[1:]):
            par,e = parent[i]
            if i<len(W):
                self.cnots.append((W[i],label[e]))
            self.cnots.extend((label[k],label[e]) for k in sorted(V[i]-{e}))
        for j,inc in enumerate(V):
            self.z.append({label[k] for k in inc} | ({W[j]} if j<len(W) else set()))
        for f in F:
            self.x.append({label[k] for k in f})
        for j,v in enumerate(vi):
            self.x[v].add(label[j])
            if len(self.x[v])==6:
                spectator, = self.x[v]-set(W)-{label[j],up[j],down[j]}
                self.split(v,{spectator,down[j]})
                self.stats["last_splits"] += 1

    def verify(self):
        out = data(self.n,self.x,self.z)
        check(out["k"] == self.base["k"] and max(out["degree"]) <= 3
              and max(out["weight"])<=5, "wrong output parameters")
        for t,rows in enumerate((self.x,self.z)):
            result = propagate(self.extended[t],self.cnots,t==0)
            same_span(result,rows)
        return dict(original=self.base, reduced=out, operations=len(self.cnots),
                    stages=dict(self.stats))


def min_ordered_columns(cols):
    """Only weight-zero, singleton or ordinary edge columns are expected."""
    vv = []
    for word in grid.Elim(cols).kernel:
        parity = 0
        remaining = set(grid.indices(word))
        tau = []
        while remaining:
            allowed = [i for i in remaining if not parity or cols[i] & parity]
            check(allowed,"no extension of the defect trail")
            i = min(allowed)
            parity ^= cols[i]
            check(parity.bit_count()<=2,"too many active endpoints")
            remaining.remove(i)
            tau.append(i)
        check(not parity, "unfinished trail")
        vv.append(tau)
    return vv


def upper():
    """Enumerate every binary pair of 2 by 4 CSS matrices, dependencies allowed."""
    count = 0
    raw = 0
    saves = 0
    for a,b,c,d in itertools.product(range(16),repeat=4):
        if any((u & v).bit_count() & 1 for u in (a,b) for v in (c,d)):
            continue
        count += 1
        # Take the lower degree for each direction separately. Ties alternate.
        # Also choose nonoptimal axes to ensure actual two-endpoint trails occur.
        for tie in (0,1,2):
            paulis = []
            D = []
            for i in range(4):
                ex = sum(((x>>i)&1)<<j for j,x in enumerate((c,d),2))
                ez = sum(((x>>i)&1)<<j for j,x in enumerate((a,b)))
                choose = i%2 if tie==2 else (ex.bit_count(), i%2)<(ez.bit_count(),tie)
                D.append(ex if choose else ez)
                paulis.append(1 << (i if choose else i+4))
            paths = min_ordered_columns(D)
            comb = [a,b,c<<4,d<<4]+[sum(paulis[i] for i in p) for p in paths]
            check(grid.rank(comb)==4,"incomplete diagonalization")
            for u,v in itertools.combinations(comb,2):
                check(((u & v>>4) ^ (u>>4 & v)).bit_count()%2==0,"incompatible paths")
            raw += len(paths)
            saves += sum(len(p)>=2 for p in paths)
    return dict(lists=count,kernels=3*count,generators=raw,multisite=saves)


def convert(n,x,z):
    program = Compiler(n,x,z)
    program.prepare()
    program.thicken()
    return program.verify()


def compute():
    f = {3,4,5,6}
    steane = [f,{1,2,5,6},{0,2,4,6}]
    results = {}
    for x,z,k in [([], [{0}],0),([{0}], [set()],0),([set()]*100,[{0}],0),([],[],1)]:
        example = convert(1,x,z)
        check(example["reduced"]["k"]==k and example["reduced"]["n"]<=3,
              "pin or identity case")
    results["three_by_three"] = convert(3,[{0,1}]*3,[{0,1,2}]*3)
    results["seven"] = convert(7,steane,steane)
    # Long polygon including an assigned check with an isolated component.
    results["polygon"] = convert(10,[{i,(i+1)%8} for i in range(8)],
                                 [set(range(9)),set(range(8))])
    # Smallest repeated-contact toy with actual binary four-entry flag.
    f,s,_,coords = grid.assemble(2,(grid.PAIR,),(None,0),(None,0))
    results["snapshot"] = convert(len(coords), [set(grid.indices(u)) for u in s],
                                  [set(grid.indices(v)) for v in f])
    check(sum(r["stages"].get("last_splits",0) for r in results.values())>0,"missing split")
    check(sum(r["stages"].get("pentagons",0) for r in results.values())>0,"missing cap")
    # Nonplanar graph check independent of the CSS input presentation.
    K = list(itertools.product(range(3),range(3,6)))
    e,v,a = disk(6,K)
    return dict(sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                         for p in [HERE,HERE.with_name("rectangles.py")]},
                reductions=results, graph=[len(e),len(v),len(a)], paths=upper())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    path = ROOT/"runs"/"incidence.json"
    result = compute()
    if args.record:
        path.write_text(json.dumps(result, indent=2, allow_nan=False)+"\n")
    else:
        check(result == json.loads(path.read_text()), "record changed")
    for label,r in result["reductions"].items():
        print(label, r["original"]["n"], r["reduced"])
    print(result["paths"])


if __name__ == "__main__":
    main()
