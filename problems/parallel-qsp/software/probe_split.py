"""Find an exact two-probe certificate using integer scores.

Failure means only that this sufficient test did not return a certificate.
Use --resume with a completed certificate to recheck the input and witnesses.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from tempfile import NamedTemporaryFile
import json
import os

from probe_check import FORMAT, fingerprint, inventory, need, envelope, threshold, print_report, read, verify


class Inconclusive(Exception):
    pass


def closest_odd(z, base):
    """Return the odd power of base nearest to z on the log scale, using exact comparisons."""
    if z < 1:
        return -closest_odd(1/z, base)
    lo,hi = 0,1
    while base**(2*hi) <= z:
        lo,hi = hi,2*hi
        if hi > 65536:
            raise Inconclusive("score magnitude limit")
    while hi > lo+1:
        mid = (lo+hi)//2
        if base**(2*mid) <= z:
            lo = mid
        else:
            hi = mid
    if 2*lo+1 > 100000:
        raise Inconclusive("score magnitude limit")
    return 2*lo+1


def complete(optional, count, score, budget=40000):
    """Fill equal-drift entries. Stop as soon as the first feasible row is known."""
    if not optional:
        return [] if (count,score) == (0,0) else None
    if not 0 <= count <= sum(m for s,m in optional):
        return None
    if len(optional) == 1:
        return [count] if score == optional[0][0]*count else None
    if len(optional) == 2:
        (a,m),(b,n) = optional
        if a == b:
            if score != b*count:
                return None
            x = min(count,m)
        else:
            x,r = divmod(score-b*count,a-b)
            if r:
                return None
        return [x,count-x] if 0 <= x <= m and 0 <= count-x <= n else None
    states = {(0,0): ()}
    for w,m in optional:
        nxt = {}
        for (k,v),a in states.items():
            for j in range(min(count-k,m)+1):
                if len(nxt) >= budget:
                    raise Inconclusive("neutral-entry search exceeded its budget")
                nxt.setdefault((k+j,v+j*w),a+(j,))
        states = nxt
    out = states.get((count,score))
    return list(out) if out is not None else None


def corrections(items, power, residue):
    """Least penalty of reaching the chosen remainder from the cheapest subset.

    Moves are insertions or deletions. A closed string of changes can be
    discarded since all penalties are at least one. At most d-1 are needed.
    """
    best = {0:(Q(1),())}
    for i,step,penalty,m in items:
        if step%power == 0:
            continue
        for _ in range(min(m,power-1)):
            prev = best.copy()
            for k,(cost,path) in prev.items():
                j = (k+step)%power
                candidate = cost*penalty
                if j not in best or candidate < best[j][0]:
                    best[j] = (candidate,path+(i,))
    return best[residue][1] if residue in best else None


def propose(doc, points, base, power, given=None):
    table = inventory(doc)
    b = Q(base)
    x,y = map(Q,points)
    need(b > 1 and type(power) is int and 1 <= power <= 256, "invalid radix")
    need(x != y and max(abs(x),abs(y)) <= 1, "invalid probes")
    n = [m for _,_,m in table]
    s, take, idx, items = [], [], [], []
    if given is not None:
        need(type(given) is list and len(given)==len(n) and
             all(type(i) is int and abs(i)<=100000 for i in given),"score list")
    for i,(a,h,m) in enumerate(table):
        u,v = (x-a)**2+h, (y-a)**2+h
        if not u or not v:
            raise Inconclusive("a probe is a root")
        z = (v/u)**power
        w = closest_odd(z,b) if given is None else given[i]
        s.append(w)
        ref = b**w
        take.append(m if z < ref else 0)
        if z == ref:
            idx.append(i)
            if w%power:
                items.append((i,w,Q(1),m))
        elif z < ref:
            items.append((i,-w,ref/z,m))
        else:
            items.append((i,w,z/ref,m))
    target = threshold(n,s)
    def finish(counts):
        return complete([(s[i],n[i]) for i in idx],sum(n)//2-sum(counts),
                        target-sum(w*k for w,k in zip(s,counts)))
    more = finish(take)
    method = "product"
    if more is None:
        method = "remainders"
        # Neutral entries with nonzero remainder now participate in
        # the table. Only the divisible entries wait for completion.
        idx = [i for i in idx if s[i]%power==0]
        gap = (target-sum(w*k for w,k in zip(s,take)))%power
        moves = corrections(items,power,gap)
        if moves is None:
            raise Inconclusive("unreachable remainder")
        sign = [1 if k==0 else -1 for k in take]
        for i in moves:
            take[i] += sign[i]
        more = finish(take)
    if more is None:
        raise Inconclusive("no matching balanced witness was found")
    for i,v in zip(idx,more,strict=True):
        take[i] = v
    other = [m-k for m,k in zip(n,take)]
    layout = []
    for row in [take,other,n]:
        t = sum(row)
        # A compressed packet has j common quadratics and one further
        # quadratic. Try smaller packet degrees first, with no guess about j.
        # An interior peak rules out a mean of bare monic quadratics.
        mid = (x+y)/2
        lo,hi = sorted((x,y))
        options = [t//h for h in range(1 if (lo,hi)==(-1,1) else 2,98)
                   if t%h==0 and t//h>1 and sum(k%(t//h) for k in row)==t//h]
        if t <= 96:
            options.append(1)
        for p in options:
            try:
                envelope(table,row,p,-1,lo,mid)
                envelope(table,row,p,mid,hi,1)
            except ValueError:
                continue
            layout.append(p)
            break
        else:
            raise Inconclusive("no interval cover in the packet search")
    proof = {"format":FORMAT, "input":fingerprint(doc), "points":[str(x),str(y)],
             "base":str(b), "power":power, "scores":s, "take":take, "packets":layout, "method":method}
    try:
        verified = verify(doc,proof)
    except ValueError as exc:
        raise Inconclusive(str(exc)) from exc
    return proof,verified


def publish(doc, path, points, base, power, given=None, resume=False):
    need(type(power) is int and 1<=power<=256, "invalid power")
    need(given is None or (type(given) is list and all(type(w) is int for w in given)),
         "integer score list")
    if path.exists():
        if not resume:
            raise FileExistsError(path)
        proof = read(path)
        report = verify(doc,proof)
        need(list(map(Q,proof["points"])) == list(map(Q,points)) and
             Q(proof["base"])==Q(base) and proof["power"]==power and
             (given is None or given == proof["scores"]), "resume parameters")
        return report
    proof,report = propose(doc,points,base,power,given)
    with NamedTemporaryFile(mode="w",encoding="utf-8",dir=path.parent,delete=False) as f:
        tmp = Path(f.name)
        try:
            json.dump(proof,f,separators=(",",":"))
            f.write("\n")
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            tmp.unlink()
            raise
    try:
        need(verify(doc,read(tmp))==report, "replay mismatch")
        os.link(tmp,path)
    finally:
        tmp.unlink()
    return report


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path)
    p.add_argument("proof",type=Path)
    p.add_argument("--points",type=Q,nargs=2,default=[Q(-3,4),Q(3,4)])
    p.add_argument("--base",type=Q,default=Q(4))
    p.add_argument("--power",type=int,default=5)
    p.add_argument("--scores",type=Path)
    p.add_argument("--resume",action="store_true")
    a = p.parse_args()
    try:
        print_report(publish(read(a.input),a.proof,a.points,a.base,a.power,
                              read(a.scores) if a.scores else None,a.resume))
    except Inconclusive as exc:
        p.exit(3,"inconclusive: "+str(exc)+"\n")
