"""Exact checks for common lifts of arbitrary height.

Run python3 -BSO liftcheck.py. Only standard-library integers and fractions
are used. Finite-grid checks exercise the level reduction. Tied examples
use continuity for the unsampled point and rational bounds for the signs.
"""
from fractions import Fraction as F
from itertools import product
from math import prod


def require(ok, claim):
    if not ok:
        raise ArithmeticError(claim)


def level_grid():
    # Coordinates are in half units. Each product below is a squared
    # modulus times a power of 4 which cancels in the norm ratio.
    X = range(-2, 3)
    H = (0, 1, 2, 4, 16)
    cases = [[(-2,0),(1,1),(2,0),(26,2)], [(1,0)]*3+[(4,0)],
             [(-30,0),(53,73),(0,80),(2,0)]]
    checks = levels = 0
    for roots in cases:
        for groups in (([0,1],[2,3]), ([0],[1],[2,3]), ([0,1,2,3],[])):
            A = [[[prod((x-roots[j][0])**2+h*h+roots[j][1]**2 for j in g)
                   for h in H] for x in X] for g in groups]
            P = [[prod(B[i][j] for B in A) for j in range(len(H))] for i in range(len(X))]
            def maximum(values,u):
                return max(row[j] for row,j in zip(values,u))
            def ratio(u):
                return F(prod(maximum(B,u) for B in A),maximum(P,u))
            cache = {}
            for u in product(range(len(H)),repeat=len(X)):
                p = maximum(P,u)
                if p not in cache:
                    env = [max(j for j,c in enumerate(row) if c<=p) for row in P]
                    keep = {max(range(len(X)),key=lambda i:B[i][env[i]]) for B in A}
                    few = [j if i in keep else 0 for i,j in enumerate(env)]
                    require(maximum(P,env)==p and ratio(few)>=ratio(env),"sparse level")
                    cache[p]=ratio(env)
                    levels+=1
                require(ratio(u)<=cache[p],"level domination")
                checks+=1
    print("grid lifts",checks,"levels",levels)


def prefix():
    total=0
    for n,delta in product(range(13),(0,-1)):
        radii=[12+2**j for j in range(n)]
        start=[1] if delta==-1 and n else []
        pairs=(n-len(start))//2
        for choices in product((1,-1),repeat=pairs):
            signs=start+[u for sign in choices for u in (sign,-sign)]
            if len(signs)<n:
                signs.append(-1)
            require(all(abs(delta+sum(signs[:p]))<=1 for p in range(n+1)),"prefix")
            for v,w in ((1,1),(4,1),(2**80,2),(2**250,2**100)):
                value=F(v*v,w*w)**delta
                for r,s in zip(radii,signs):
                    value*=F(r*r+v*v,r*r+w*w)**s
                require(F(w*w,v*v)<=value<=F(v*v,w*w),"radial summation")
                total+=1
    print("parity and radial comparisons",total)


def distance():
    # The lower bound for the vertical cost is for moduli >=12 only.
    tests = remote = 0
    for x,y,v in product((-1,0,1),(-1,0,1),(2,3,4,8,100,2**32,2**100)):
        for w in (0,F(1,3),1,F(v,2)):
            for r in (0,1,2,12,13,15,3*v*v,2**160):
                for cosine in (F(-1),F(-3,5),F(0),F(5,13),F(1)):
                    a=cosine*r
                    b2=r*r-a*a
                    high=(x-a)**2+b2+v*v
                    low=(y-a)**2+b2+w*w
                    require(v*v*low<=(v*v+8)*high,"direct high comparison")
                    if abs(a)<=F(v*v,16) and w<=1:
                        require(4*(high-low)>=v*v,"positive gain")
                    tests+=1
                    if r<12:
                        continue
                    rise=F(v*v-w*w,2*((r+1)**2+v*v))
                    require(8*rise>=min(F(v*v,(r-1)**2),1),"vertical debit")
                    remote+=1
    print("distance comparisons",tests,"remote vertical lower bounds",remote)


def remote_budget():
    # Make z = j log 2 and V = 4^j-1, so the ceiling pins the
    # largest feasible z. Use a rational choice of the repeated root.
    # log 2 = sum_{j>=1} 1/(j 2^j), with tail at most 2^(-128).
    low=sum(F(1,j*(2**j)) for j in range(1,129))
    high=low+F(1,2**128)
    require(F(69,100)<low<high<F(7,10),"binary logarithm bounds")
    checked=0
    for j in (8,9,15,23,32,64,128):
        a,b=low*j,high*j
        top=4**j
        V=top-1
        v=F(top,4)
        for denom in (j,2*j,10*j,j*j,j**3):
            n=denom*top**2
            s0,s1=a*a/denom,b*b/denom
            B=b+s1
            t=a-1+s0/2
            d=n-1
            R=1+d/t
            require(2<=B<=n and 5<=a<=b<=denom,"feasible z")
            require(v<=V and v>=12 and R>=12 and t+F(1,12)<=B,"root data")
            # At +1 the marker gain is <= v/7 = exp(2z)/28.
            # log 28>3 by e<3. Use log(u)<=u-1 for the repeated factor.
            A=((R-1)**2+v*v)/(R+1)**2
            require(2*b-3+d*(A-1)/2<0,"strict crossing on the right")
            require(v/14>1 and v/14==F(top,56),"gain at tie")
            checked+=1
    print("ceiling-pinned remote witnesses",checked,"largest degree bits",n.bit_length())


def budget():
    # Check both branches of the real marker construction. For the
    # small branch take the largest power of 2 bounded by each of
    # exp(2t), sqrt(n), divided by B^2. This only loses a fixed factor.
    low=sum(F(1,j*(2**j)) for j in range(1,129))
    high=low+F(1,2**128)
    small=large=0
    for k in (32,48,64,80,96,124,256,512,1024):
        n=1<<k
        for B in (16,23,32,k,2*k,5*k,6*k,20*k,n//2,n):
            t=B-1
            d=n-1
            R=1+F(d,t)
            require(R>=2 and 1+d/(R-1)==B,"exact budget")
            require(F(n,1)/(R+1)>=F(B,6),"marker gain")
            if B<=8*k*low:
                u=min(int((2*t)//high),k//2)
                v=F(2**u,B**2)
                require(v>=2 and u*high<=2*t,"small height")
                # First log <= log(2t) + u log 2 - 2 log B
                # <= 2t + log(2/B). Use B>=16 for a strict margin.
                slack=1-3*low+F(2*t*t,d)+v*v*t*t/(2*d)
                require(slack<0,"small-budget crossing")
                small+=1
            else:
                require(B>8*k*high,"branch separation")
                require(d*(3*R-1)/(2*(R+1)**2)>=F(5*t,18)>k*high+1,
                        "large-budget crossing")
                large+=1
    print("ordinary-budget crossings",small,"small and",large,"large")


def integer_ties():
    # Give the whole lift value v^2 = R+1. The function printed below
    # is the squared full ratio against the real peak, evaluated with
    # exact integers. Opposite signs give a tie by the intermediate
    # value theorem. The lower bound uses v/14, independent of x.
    for n,R in ((2048,257),(4095,487),(4096,512),(8192,901)):
        h=R+1
        d=n-1
        den=14**2*(R+1)**(2*d)
        def compare(x):
            return ((13-x)**2+h)*((R-x)**2+h)**d-den
        require(compare(-1)>0>compare(1),"direct integer crossing")
        require(h>196 and 2*(n//2)>=d,"positive marker gain")
    print("direct full-product crossings",4)


if __name__=="__main__":
    level_grid()
    prefix()
    distance()
    remote_budget()
    budget()
    integer_ties()
