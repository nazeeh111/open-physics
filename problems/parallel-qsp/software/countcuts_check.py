#!/usr/bin/env python3
"""Verify two-bin count boxes using only integer arithmetic and local power tests."""
from argparse import ArgumentParser
from functools import lru_cache
from math import comb

from profiles_check import parse, slope, trinomials
from verify import integer, read, require


@lru_cache(maxsize=32768)
def binary_log(z, bits):
    """Return L with L <= 2**bits * log2(z) < L+2, for positive integer z."""
    top = z.bit_length()-1
    if top < 0 or z <= 0:
        raise ValueError("log domain")
    w = bits+5
    m = (z << w) >> top
    result = top
    for _ in range(bits):
        square = m*m
        bit = int(square >= 2 << (2*w))
        m = square >> (w+bit)
        result = result*2+bit
    # Each rounded mantissa is in [1,2) and loses at most 2/2**w in
    # log2. The propagated loss is below one tick. The final unreported
    # mantissa contributes less than one more tick.
    return result


def possible(box, base, target):
    """At fixed difference parity, attainable sums form a step-two interval."""
    low, high = box[0]
    left = target-sum(b for a, b in box[1:])
    right = target-sum(a for a, b in box[1:])
    for bit in (0, 1):
        a = low+((low-bit) % 2)
        b = high-((high-bit) % 2)
        if a <= b:
            lo = max(left, a, -b, 0)
            hi = min(right, 2*base[0]-a, 2*base[1]+b, base[0]+base[1])
            if lo+(lo-bit) % 2 <= hi:
                return True
    return False


def point(box, d):
    require(all(a == b for a, b in box), "not a point")
    diff, *rest = [a for a, _ in box]
    remaining = d-sum(rest)
    require((remaining-diff) % 2 == 0, "point parity")
    return ((remaining+diff)//2, (remaining-diff)//2, *rest)


class Reader:
    def __init__(self, types, precision):
        self.q = trinomials(types)
        self.m = tuple(t[2] for t in types)
        self.n = sum(self.m)
        self.p = precision
        self.B = 1 << (precision + 3*self.n.bit_length()+6)
        self.rows = {}
        self.bounds = {}
        locations = {(x,h): i for i,(x,h,_) in enumerate(types)}
        self.flip = [locations.get((-x,h)) for x,h,_ in types]

    def values(self, t):
        if t not in self.rows:
            b = self.B
            require(abs(t) <= b, "outside interval")
            w = [a*b*b+c*b*t+d*t*t for a,c,d in self.q]
            require(min(w) >= 0, "negative distance")
            self.rows[t] = tuple(binary_log(v, self.p) if v else None for v in w)
        return self.rows[t]

    def signature(self, u):
        def sig(v):
            if None in self.flip:
                return v
            return min(v, tuple(v[i] for i in self.flip))
        return sorted((sig(u), sig(tuple(a-b for a,b in zip(self.m,u)))))

    def enclose(self, u):
        """Isolate critical regions using dominance of the Taylor constant."""
        if u in self.bounds:
            return self.bounds[u]
        if not sum(u):
            return 0, 0
        p = slope(u, self.q)
        deg = len(p)-1
        poly = [a*self.B**(deg-i) for i,a in enumerate(p)]
        pending = [(0, self.B)]
        tests = set()
        while pending:
            x, h = pending.pop()
            a = [h**j*sum(c*comb(i,j)*x**(i-j) for i,c in enumerate(poly) if i>=j)
                 for j in range(deg+1)]
            if abs(a[0]) >= sum(map(abs,a[1:])):
                tests.add(x+h if a[0] >= 0 else x-h)
            elif h == 1:
                tests.add(x)
            else:
                pending.extend(((x-h//2,h//2), (x+h//2,h//2)))
        greatest = None
        for t in tests:
            v = self.values(t)
            if any(m and a is None for a,m in zip(v,u)):
                continue
            score = sum(m*a for m,a in zip(u,v) if m)
            greatest = score if greatest is None else max(greatest, score)
        require(greatest is not None, "no positive norm sample")
        # Squared degree at most 2*n. Markov and the chosen B cost <1 tick.
        self.bounds[u] = greatest, greatest+2*sum(u)+1
        return self.bounds[u]

    def objective(self, u):
        a = self.enclose(u)
        b = self.enclose(tuple(m-c for m,c in zip(self.m,u)))
        return a[0]+b[0], a[1]+b[1]

    def cut(self, box, x, y, average):
        # Compute the affine lower bound at the corner minimizing it.
        # Coordinates are u0-u1, u2, u3,... . Keep 2*u in the calculation.
        v, w = self.values(integer(x)), self.values(integer(y))
        require(None not in v+w, "test meets a zero")
        if average:
            vn, wn = self.values(-x), self.values(-y)
            require(None not in vn+wn, "reflected test meets a zero")
            v = tuple(a+b for a,b in zip(v,vn))
            w = tuple(a+b for a,b in zip(w,wn))
        dif = [a-b for a,b in zip(v,w)]
        slopes = [dif[0]-dif[1]] + [2*d-dif[0]-dif[1] for d in dif[2:]]
        diff, *rest = [a if t>=0 else b for (a,b),t in zip(box,slopes)]
        n = self.n//2-sum(rest)
        doubled = [n+diff, n-diff]+[2*i for i in rest]
        lower = sum(u*xv+(2*m-u)*yv for m,u,xv,yv in zip(self.m,doubled,v,w))
        return lower//(4 if average else 2)


def verify(doc, expected, gap, complete=False, winner=False):
    """Replay a preorder tree. The unvisited stack is the resume frontier."""
    require(doc["format"]=="pqsp-count-cuts-1", "wrong certificate format")
    types = parse(expected)
    require(len(types)>=2 and parse(doc["types"])==types, "external types")
    require(integer(doc["gap"],1)==integer(gap,1), "external tolerance")
    p = integer(doc["precision"],1)
    n = sum(t[2] for t in types)
    require(p >= gap+n.bit_length()+8, "coarse precision")
    rd = Reader(types,p)
    base = rd.m
    u = tuple(integer(i,0) for i in doc["best"])
    require(len(u)==len(base) and sum(u)==n//2 and all(a<=b for a,b in zip(u,base)),
            "invalid allocation")
    chosen = rd.signature(u)
    full_lo, full_hi = rd.enclose(base)
    lo, hi = rd.objective(u)
    exact = True
    lower = lo
    root = [(-base[1],base[0])]+[(0,t) for t in base[2:]]
    stack = [root]
    for op in doc["actions"]:
        require(stack and type(op) is list and op, "bad proof length")
        box = stack.pop()
        if op[0]=="split":
            _, j, t = op
            j = integer(j,0)
            require(j<len(box) and box[j][0]<=integer(t)<box[j][1], "bad split")
            left, right = box[:], box[:]
            left[j] = (box[j][0],t)
            right[j] = (t+1,box[j][1])
            stack.extend((right,left))
        elif op==["empty"]:
            require(not possible(box,base,n//2), "nonempty box")
        elif op==["equal"]:
            require(all(2*a==b for a,b in zip(u,base)), "unequal factors")
        elif op==["leaf"]:
            v = point(box,n//2)
            require(all(0<=i<=m for i,m in zip(v,base)), "invalid leaf")
            if rd.signature(v)!=chosen:
                price, _ = rd.objective(v)
                lower = min(lower,price)
                exact &= price>=hi
        elif op[0]=="cut":
            _, x, y, average = op
            require(type(average) is bool, "bad reflection flag")
            require(rd.cut(box,x,y,average)>=hi, "unsupported lower bound")
        else:
            raise ValueError("unknown step")
    require(not complete or not stack, "unfinished proof")
    exact &= not stack
    require(not winner or exact, "winner not proved")
    if all(2*a==b for a,b in zip(u,base)):
        top = bottom = 0
    else:
        top, bottom = hi-full_lo, max(0,lower-full_hi) if not stack else 0
    require(top>=bottom and (not complete or top-bottom<=1 << (p-gap)), "cost gap")
    return dict(frontier=stack, exact=bool(exact), precision=p,
                log2_squared=(bottom,top), actions=len(doc["actions"]))


def main():
    a = ArgumentParser(description=__doc__)
    a.add_argument("input")
    a.add_argument("proof")
    a.add_argument("--gap",type=int,default=36)
    a.add_argument("--complete",action="store_true")
    a.add_argument("--winner",action="store_true")
    args = a.parse_args()
    check = verify(read(args.proof),read(args.input),args.gap,args.complete,args.winner)
    print("unvisited",len(check.pop("frontier")),check)


if __name__ == "__main__":
    main()
