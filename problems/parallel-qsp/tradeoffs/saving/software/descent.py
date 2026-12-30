"""Exact arithmetic smoke check of the class-exchange subproblem in Section 10.

Input points are the Gaussian rational enclosure CENTERS, without a claim about the
enclosed algebraic roots. The contacts are artificial test positions. All equalities
and exchange comparisons use Fractions for the chosen rounded matrix. This is not
an implementation of the multiscale existence proof.
"""
from decimal import Decimal, localcontext
from functools import lru_cache
from math import lcm
from fractions import Fraction as Q
from itertools import product
from hashlib import sha256
from pathlib import Path
from json import loads


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)



@lru_cache(maxsize=4096)
def integer_row(row):
    d = lcm(*(v.denominator for v in row))
    return tuple(v.numerator*(d//v.denominator) for v in row), d


def exact_dot(a, b):
    u, d = integer_row(tuple(a))
    v, e = integer_row(tuple(b))
    return Q(sum(x*y for x, y in zip(u, v, strict=True)), d*e)


dot=exact_dot


def matvec(a,x):
    return act(tuple(tuple(row) for row in a),tuple(x))


@lru_cache(maxsize=4096)
def act(a,x):
    return tuple(dot(row,x) for row in a)


def add(a,b,factor=1):
    return tuple(x+factor*y for x,y in zip(a,b))


def linear_combination(basis,weights):
    return tuple(dot(col,weights) for col in zip(*basis))


def solve(a,b):
    rows=[list(r)+[v] for r,v in zip(a,b)]
    for j,r in enumerate(rows):
        pivot=r[j]
        require(pivot>0,"Gram restriction is not positive definite")
        r[:]=[v/pivot for v in r]
        for i,s in enumerate(rows):
            if i!=j:
                s[:]=add(s,r,-s[j])
    return tuple(row[-1] for row in rows)


def logarithm(value):
    """Take the dyadic approximation used as part of this finite test fixture."""
    with localcontext() as context:
        context.prec=96
        y=Decimal(value.numerator)/Decimal(value.denominator)
        return Q(int(y.ln()*(1<<256)),1<<256)


def read_centers(path):
    data=loads(path.read_bytes())
    row=data
    scale=1<<row["precision"]
    return tuple((Q(u,scale),Q(v,scale)) for u,v in row["centers"])


def run(path):
    bases=read_centers(path)
    n=len(bases)
    require(n==8,"wrong input shape")
    # Two zero-total classes share one physical site. There is a further end
    # control class and one reference. Each has prescribed class increments ±2.
    a=(bases[0][0]+Q(1,1024),bases[0][1])
    b=(bases[2][0]+Q(1,1024),bases[2][1])
    c=(bases[5][0]+Q(1,1024),bases[5][1])
    d=(Q(-97,100),Q())
    e=(Q(-999,1000),Q())
    points=(*bases,a,b,b,c,d,e,(Q(),Q(7)))
    size=len(points)
    unit=[tuple(Q(i==j) for j in range(size)) for i in range(size)]
    radius=Q(1,1<<64)
    matrix=[]
    for i,(x,y) in enumerate(points):
        row=[]
        for j,(s,t) in enumerate(points):
            dist=(x-s)**2+(y-t)**2
            require(not dist or dist>4*radius**2,"intersecting distinct sites")
            item=-logarithm(dist)/2 if dist else -logarithm(radius)
            if i==j and i>=n:
                item+=1 if i<n+4 else 5
            row.append(item)
        matrix.append(tuple(row))

    def pair(x,y):
        return dot(x,matvec(matrix,y))
    raw=[add(unit[j],unit[j+1],-1) for j in (n,n+2,n+4)]
    at=[*range(n),n,n+2,n+4,n+6]
    end=raw[-1]
    basevec=[unit[j] for j in at]
    w=[add(unit[j],unit[-1],-1) for j in at]
    for j in (0,1,2):
        w[j]=add(w[j],end)
    def projection(basis):
        rest=[[pair(x,y) for y in basis] for x in basis]
        def action(x):
            v=solve(rest,[pair(y,x) for y in basis])
            return linear_combination(basis,v)
        return action
    all_proj=projection(raw)
    macro_proj=projection(raw[:2])
    reduced=[add(x,all_proj(x),-1) for x in basevec]
    pg=[macro_proj(v) for v in w]
    g=[pair(v,v) for v in pg]
    for v in reduced:
        require(all(pair(v,x)==0 for x in raw),"stationarity")
    reduced_gram=[[pair(x,y) for y in reduced] for x in reduced]
    count=0
    for i,j in product(range(len(at)),repeat=2):
        v=add(pg[i],pg[j],-1)
        require(pair(v,v)>=max(0,g[i]/2-g[j],g[j]/2-g[i]),"directional gain")
        count+=1
    print("input hash",sha256(path.read_bytes()).hexdigest())
    print("ordered projection comparisons",count)
    cases=checks=steps=0
    for h,den,orientation in product(range(1,n),[3,17,10**43+87],[0,1]):
        residue=Q(1,den)
        weights=[2*(orientation-Q(h,n))]*n+[residue,-residue,Q()]
        weights=tuple([*weights,-sum(weights)])
        initial=dot(weights,matvec(reduced_gram,weights))
        objective=initial
        while True:
            upper=[i for i,x in enumerate(weights) if i>=n or x<0]
            lower=[i for i,x in enumerate(weights) if i>=n or x>0]
            scores=matvec(reduced_gram,weights)
            best=None
            for i,j in product(upper,lower):
                if i==j:
                    continue
                D=reduced_gram[i][i]+reduced_gram[j][j]-2*reduced_gram[i][j]
                change=4*(scores[i]-scores[j]+D)
                best=min(best,(change,i,j)) if best else (change,i,j)
            step,i,j=best
            if step>-1:
                break
            weights=list(weights)
            weights[i]+=2
            weights[j]-=2
            weights=tuple(weights)
            objective+=step
            steps+=1
            require(sum(weights)==0 and objective>=0,"infeasible descent")
            require(steps<5000,"unexpected descent length")
        alpha=linear_combination(reduced,weights)
        require(pair(alpha,alpha)==objective<=initial,"objective mismatch")
        require(all(x in (0,1) for x in [t/2+Q(h,n) for t in alpha[:n]]),"base labels")
        require((weights[n]-residue)%2==0 and (weights[n+1]+residue)%2==0,"residue")
        for i,j in product(upper,lower):
            if i==j:
                continue
            d0=add(w[i],w[j],-1)
            v=add(pg[i],pg[j],-1)
            trial=add(alpha,add(d0,v,-1),2)
            bound=pair(d0,d0)-pair(v,v)+Q(1,4)
            require(-pair(alpha,d0)<=bound,"exchange inequality after projection")
            require(pair(trial,trial)>=objective-1,"unseen improvement")
            checks+=1
        cases+=1
    print("initial states",cases,"accepted moves",steps,"final ordered exchanges",checks)
    print("PASS for the rational surrogate only")


if __name__=="__main__":
    run(Path(__file__).with_name("centers.json"))
