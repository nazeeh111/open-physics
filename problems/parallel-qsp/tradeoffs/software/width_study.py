"""Test cubic partitions of the same polynomial at successive widths.

The proposal is a sequence alignment at integer proxy scores. The checker
reconstructs the polynomial, the actual groups, interval bounds, and
a lower certificate for any assignment, without trusting those scores.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import prod
from pathlib import Path
from check import individual,insist,load,nat,root_list
from peak_check import projection
from report import as_csv,decimal
from three_probes import majority


def data(m,peak):
    target,bias,_ = projection(m)
    pts = root_list(target,load(peak/f"{m}.json")["roots"])
    insist(len(pts)==m and all((x,y,r)==(-u,v,s)
            for (x,y,r),(u,v,s) in zip(pts,pts[::-1])),"reflection")
    insist(all(x < -r for x,y,r in pts[:m//2]),"pair orientation")
    return target,bias,pts


def assign(pts,k):
    """Minimum grid product in an ordered family. No logarithms or floating ties."""
    m = len(pts)
    N = m//2
    L = N-k
    h = 2*k-N
    insist(0<=L<=h<=N and 2*N==m,"width range")
    def score(j):
        a,b,_ = pts[j]
        return abs(a)/(a*a+b*b)
    order = sorted(range(N),key=score,reverse=True)
    samples = [Q(i,16) for i in range(-16,17)]
    values = [[(2**64*((t-x)**2+y*y))//1 for x,y,_ in pts] for t in samples]
    def cost(row):
        return max(prod(v[i] for i in row) for v in values)
    # State t after i upper indices has used t of them in triples.
    prev = {0:(1,())}
    for i in range(h):
        nxt = {}
        a = order[i]
        pair = cost((a,m-1-a))
        def push(t,score,path):
            z = score,path
            if t not in nxt or z<nxt[t]:
                nxt[t] = z
        for t,(z,path) in prev.items():
            if i-t<h-L:
                push(t,z*pair,path+((a,m-1-a),))
            if t<L:
                use = (m-1-a,order[k-1-t],order[k+t])
                other = tuple(m-1-j for j in use)
                push(t+1,z*cost(use)*cost(other),path+(use,other))
        prev = nxt
    return [list(g) for g in prev[L][1]]


def propose(pts,k):
    from direct import block
    rows = assign(pts,k)
    return dict(groups=rows,witness=[block(pts,g,53)[2] for g in rows])


def audit(m,p,pts,k,proof):
    rows,wit = proof["groups"],proof["witness"]
    insist(len(rows)==len(wit)==k and all(len(g) in (2,3) for g in rows),"row sizes")
    insist(sorted(nat(i) for g in rows for i in g)==list(range(m)),"partition")
    bounds = [individual(pts,g,w) for g,w in zip(rows,wit)]
    low,high = [p[-1]*prod(b[t] for b in bounds) for t in (0,1)]
    universal,l = majority(pts,k,3)
    lower = max(p[0],universal*p[-1])
    insist(0<lower<=high and low<=high<low*(1+Q(1,1<<43)),"cost comparison")
    return low,high,lower,l


def controls(p,pts,saved):
    from copy import deepcopy
    from negative import reject
    bad = deepcopy(saved)
    bad["groups"][0][0] = bad["groups"][0][1]
    reject(lambda:audit(12,p,pts,5,bad),"partition")
    bad = deepcopy(saved)
    bad["groups"][0][0] = True
    reject(lambda:audit(12,p,pts,5,bad),"bad integer")
    bad = deepcopy(saved)
    bad["witness"][0][0] = "2"
    reject(lambda:audit(12,p,pts,5,bad),"invalid norm witness")
    reject(lambda:majority(pts,4,2),"odd cap or capacity")
    reject(lambda:majority(pts,3,3),"odd cap or capacity")
    reject(lambda:majority(pts,5,3,0,-1,2),"probe range")
    z = [(Q(0),Q(0),Q(0))]
    insist(majority(z,1,1)==(0,0),"zero reference")
    insist(majority(z,1,1,Q(1,2),0,1)==(1,1),"linear cap")


def study(peak,folder,generate=False):
    if generate:
        folder.mkdir(parents=True,exist_ok=True)
    rows = []
    for m in (12,24,36,48,60,72,96,120):
        p,bias,pts = data(m,peak)
        choices = range(m//3,min(m//2,m//3+4)+1)
        best = None
        for k in choices:
            path = folder/f"{m}-{k}.json"
            if generate and not path.exists():
                from poly import save
                cand = propose(pts,k)
                audit(m,p,pts,k,cand)
                save(path,cand)
            saved = load(path)
            low,high,lower,l = audit(m,p,pts,k,saved)
            if generate:
                insist(saved["groups"]==assign(pts,k),"proposal drift")
            # A solution at smaller width remains valid after padding by ones.
            if best is None or high<best[0]:
                best = high,k
            insist(lower<=best[0],"padded bound")
            rows.append(dict(m=m,k=k,pairs=3*k-m,forced=l,
                             lower=decimal(lower,lower=True),raw_low=decimal(low,lower=True),
                             raw_high=decimal(high),active=best[1],achieved_high=decimal(best[0]),
                             ratio_upper=decimal(best[0]/lower)))
            if m==12 and k==5:
                controls(p,pts,saved)
            print(m,k,l,best[1],rows[-1]["lower"],rows[-1]["achieved_high"],flush=True)
    text = as_csv(rows)
    pth = folder/"study.csv"
    if generate and not pth.exists():
        with pth.open("x",encoding="utf-8") as f:
            f.write(text)
    insist(pth.read_text(encoding="utf-8")==text,"width table drift")
    print("Replayed",len(rows),"variable-width assignments and lower bounds")


if __name__=="__main__":
    base = Path(__file__).resolve().parents[1]/"counts"
    p = ArgumentParser(description=__doc__)
    p.add_argument("--peak",type=Path,default=base/"peak")
    p.add_argument("--folder",type=Path,default=base/"width")
    p.add_argument("--generate",action="store_true")
    opts = p.parse_args()
    study(opts.peak,opts.folder,opts.generate)
