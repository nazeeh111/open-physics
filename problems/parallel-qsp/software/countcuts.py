#!/usr/bin/env python3
"""Optimize two factors on binary multiplicities by cutting integer count boxes."""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from pathlib import Path

from countcuts_check import verify
from norms import as_bernstein, halves
from profiles import derivative, factors
from solve import save
from verify import integer, read, require


def sub(m, u):
    return tuple(a-b for a,b in zip(m,u))


def candidate(box, m, d):
    """Return a feasible column near the box center, or None if infeasible."""
    (a,b), *rest = box
    low = max(0,a,-b,d-sum(hi for _,hi in rest))
    high = min(m[0]+m[1],2*m[0]-a,2*m[1]+b,d-sum(lo for lo,_ in rest))
    center = (low+high)//2
    for size in (center,center+1,center-1):
        if not low<=size<=high:
            continue
        left = max(0,size-m[1],(size+a+1)//2)
        right = min(m[0],size,(size+b)//2)
        if left>right:
            continue
        x = (left+right)//2
        tail = [(i+j)//2 for i,j in rest]
        extra = d-size-sum(tail)
        for j,(lower,upper) in enumerate(rest):
            add = min(upper-tail[j],max(lower-tail[j],extra))
            tail[j] += add
            extra -= add
        require(extra==0,"center construction")
        return (x,size-x,*tail)
    return None


class Search:
    def __init__(self, doc):
        self.doc = doc
        self.q, self.m = factors(doc["types"])
        self.n = sum(self.m)
        self.d = self.n//2
        self.p = doc["precision"]
        self.B = 1 << (self.p+3*self.n.bit_length()+6)
        self.rows, self.grid, self.norms = {}, {}, {}
        self.best = None
        self.test(tuple(doc["best"]))
        for op in doc["actions"]:
            if op[0]=="cut":
                self.row(op[1],op[2])
        # Initial columns near the proportional share, and their neighbors.
        u = tuple(doc["best"])
        for i,t in enumerate(u):
            if t==0:
                continue
            for j,w in enumerate(u):
                if j!=i and w<self.m[j]:
                    v = list(u)
                    v[i] -= 1
                    v[j] += 1
                    self.test(tuple(v))
        _, peak = self.norm(self.m)
        self.row(peak,-peak)
        self.row(-peak,peak)

    def values(self, x):
        # These are proposals only. The verifier computes its own rigorous
        # log intervals by fixed-point squaring, with no decimal arithmetic.
        if x not in self.grid:
            with localcontext() as ctx:
                ctx.prec = self.p+30
                scale = (1 << self.p)/Decimal(2).ln()
                nums = [(a*self.B+b*x)*self.B+c*x*x for a,b,c in self.q]
                self.grid[x] = tuple(int(Decimal(t).ln()*scale) if t else None for t in nums)
        return self.grid[x]

    def avoid(self, t):
        for i in range(2*len(self.m)+1):
            for x in (t-i,t+i):
                if -self.B<=x<=self.B and None not in self.values(x)+self.values(-x):
                    return x
        raise ArithmeticError("no nearby test point")

    def norm(self, u):
        if u in self.norms:
            return self.norms[u]
        if not sum(u):
            return 0, self.avoid(0)
        start, _ = as_bernstein(derivative(self.q,u))
        pending = [(0,self.B,start)]
        choices = set()
        while pending:
            x,h,coeff = pending.pop()
            if min(coeff)>=0:
                choices.add(x+h)
            elif max(coeff)<=0:
                choices.add(x-h)
            elif h==1:
                choices.update((x-1,x,x+1))
            else:
                a,b,_ = halves(coeff)
                pending.extend(((x-h//2,h//2,a),(x+h//2,h//2,b)))
        samples = []
        for x in choices:
            v = self.values(x)
            if all(not i or t is not None for i,t in zip(u,v)):
                samples.append((sum(i*t for i,t in zip(u,v) if i),x))
        score,t = max(samples)
        self.norms[u] = score,self.avoid(t)
        return self.norms[u]

    def row(self, x, y):
        if (x,y,False) in self.rows:
            return
        for avg in (False,True):
            a,b = self.values(x),self.values(y)
            if avg:
                if None in self.values(-x)+self.values(-y):
                    # A verified single pair from a checkpoint need not
                    # stay off the zeros after reflection.
                    continue
                a = tuple(i+j for i,j in zip(a,self.values(-x)))
                b = tuple(i+j for i,j in zip(b,self.values(-y)))
            z = sub(a,b)
            h = z[0]+z[1]
            intercept = 2*sum(t*j for t,j in zip(self.m,b))+self.d*h
            grad = [z[0]-z[1]]+[2*v-h for v in z[2:]]
            f = 1 if avg else 2
            self.rows[x,y,avg] = intercept*f,tuple(t*f for t in grad)

    def test(self, u):
        a,x = self.norm(u)
        b,y = self.norm(sub(self.m,u))
        if self.best is None or a+b<self.best:
            self.best = a+b
            self.doc["best"] = list(u)
        self.row(x,y)
        self.row(y,x)

    def bound(self, box):
        # Four times the log objective in tick units. The guard also covers
        # coefficient-rounding errors at corners with infeasible counts.
        threshold = 4*(self.best+128*self.n+16)
        chosen = None
        for key,(base,grad) in self.rows.items():
            lower = base+sum(w*(a if w>=0 else b) for w,(a,b) in zip(grad,box))
            if lower>=threshold:
                return ["cut",*key]
            for j,(w,(a,b)) in enumerate(zip(grad,box)):
                if not w or a==b:
                    continue
                steps = (threshold-lower+abs(w)-1)//abs(w)
                if steps>b-a:
                    continue
                t = a+steps-1 if w>0 else b-steps
                # Prefer a larger discarded fraction without using floats.
                length = b-a+1
                if chosen is None or steps*chosen[1] < chosen[0]*length:
                    chosen = steps,length,j,t
        if chosen is not None:
            return ["split",*chosen[2:]]
        return None

    def step(self,box):
        u = candidate(box,self.m,self.d)
        if u is None:
            return ["empty"]
        op = self.bound(box)
        if op:
            return op
        self.test(u)
        if all(a==b for a,b in box):
            return ["leaf"]
        op = self.bound(box)
        if op:
            return op
        _,j = max((b-a,i) for i,(a,b) in enumerate(box))
        return ["split",j,sum(box[j])//2]


def start(items,gap=36,precision=None):
    _,m = factors(items)
    require(len(m)>=2,"use the one-type formula below two locations")
    d = sum(m)//2
    u = [n//2 for n in m]
    for i in [i for i,n in enumerate(m) if n%2][:d-sum(u)]:
        u[i] += 1
    if precision is None:
        precision = max(64,integer(gap,1)+sum(m).bit_length()+12)
    return dict(format="pqsp-count-cuts-1",types=items,precision=precision,gap=gap,
                best=u,actions=[])


def run(doc,items,gap,budget=-1,path=None):
    require(integer(budget)>=-1,"negative budget")
    checked = verify(doc,items,gap)
    stack = checked["frontier"]
    if stack and budget!=0:
        used = 0
        if all(2*i==m for i,(_,_,m) in zip(doc["best"],items)):
            used = len(stack) if budget<0 else min(budget,len(stack))
            doc["actions"].extend([["equal"] for _ in range(used)])
            del stack[-used:]
        else:
            search = Search(doc)
        while stack and (budget<0 or used<budget):
            box = stack.pop()
            op = search.step(box)
            if op[0]=="split":
                _,j,t = op
                a,b = box[j]
                left,right = box[:],box[:]
                left[j],right[j] = (a,t),(t+1,b)
                stack.extend((right,left))
            doc["actions"].append(op)
            used += 1
            if path is not None and used%1024==0:
                save(doc,path)
    result = verify(doc,items,gap,complete=not stack)
    if path is not None:
        save(doc,path)
        require(verify(read(path),items,gap)==result,"checkpoint mismatch")
    return result


def main():
    a = ArgumentParser(description=__doc__)
    a.add_argument("input",type=Path)
    a.add_argument("proof",type=Path)
    a.add_argument("--resume",action="store_true")
    a.add_argument("--steps",type=int,default=10000)
    a.add_argument("--gap",type=int,default=36)
    a.add_argument("--precision",type=int)
    args = a.parse_args()
    if args.input.resolve()==args.proof.resolve() or (not args.resume and args.proof.exists()):
        a.error("use a fresh proof file or --resume, separate from the input")
    if args.resume and args.precision is not None:
        a.error("resume retains the existing precision")
    items = read(args.input)
    doc = read(args.proof) if args.resume else start(items,args.gap,args.precision)
    result = run(doc,items,args.gap,args.steps,args.proof)
    print("smaller bin",doc["best"],"unvisited",len(result.pop("frontier")),result)


if __name__=="__main__":
    main()
