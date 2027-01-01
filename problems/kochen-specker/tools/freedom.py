"""Small integer calculation for the number of real parameters in FREEDOM.md."""
from functools import cache
from fan import F, rational, slope
from shares import S

if not __debug__:
    raise SystemExit("Use assertions.")


def choose2(d):
    return d*(d-1)//2


def paths(n,s):
    """Minimum number of two-edge paths with total degree s."""
    a,b=divmod(s,n)
    return n*choose2(a)+b*a


@cache
def star(n):
    """Square-free edge upper bounds, using only the inequalities in the note."""
    if n<2:
        return 0
    best=0
    for D in range(1,n):
        r=n-D-1
        bound=min(n*D//2,D+D//2+r+star(r))
        if D==4 and r and paths(r,2*star(r))+star(r)>choose2(r):
            bound=min(bound,4+2+r+star(r)-1)
        # Cubic special cases and the 4-regular case on fourteen.
        if (n,D)==(7,3):
            bound=min(bound,9)
        if (n,D) in ((8,3),(14,4)):
            bound=min(bound,n*D//2-1)
        while paths(n,2*bound)>choose2(n):
            bound-=1
        best=max(best,bound)
    return best


def angular():
    a=rational(156,10000)
    c=rational(4,1000)
    def H(x):
        u=2+x
        return u*F(rational(2)/u)-2*F(rational(1))
    x=rational(4,5)
    y=rational(2)/(2+x)
    z=F(y)-y*slope(y)
    assert z.h<a.l and (H(x)-x*z).h<rational(92,10000).l
    unit=2*F(rational(1,2))-F(rational(1))
    assert unit.h<a.l and H(2).h<2*a.l
    for q in range(4):
        for mates in range(q+1):
            bound=min((2*H(rational(q,2))).h,(mates*unit+(q-mates)*H(1)).h)
            assert bound<=(a*q+c*(4-mates)).l
    print("Angular inequalities checked with denominator",S)


def lower(n,t):
    # A necessary number of edges. For large w we use the degree count only.
    w=3*t-n
    assert w>=0
    m=max(3*t,n+(3*t+1)//2)
    if w<=12:
        # Test all possible numbers of shared vertices, so that no
        # comparison of the successive extremal bounds is needed.
        while all(312*(m-3*t+star(s))+80*(s+w-star(s))+276*(w-s)<10000
                  for s in (range(1,w+1) if w else [0])):
            m+=1
    return m


@cache
def block(d,full):
    if not full:
        return d+star(d)
    ans=0
    for o in range(1,d):
        g=d-o
        if o==1:
            ans=max(ans,2*d-2)
            continue
        for u in range(star(o)+1):
            # The g vertices induce a matching and cannot contain
            # a triangle with any vertex in the other o.
            for h in range(g//2+1):
                # Each mixed edge ends at a vertex among the g.
                x=min(o*(g-h),g+choose2(o)-paths(o,2*u))
                while x>=0 and (paths(g,x)+paths(o,2*u)>choose2(o) or
                                paths(o,x)+paths(g,2*h)>choose2(g) or
                                paths(o,2*u+x)+paths(g,2*h+x)>choose2(d)):
                    x-=1
                if x>=0:
                    ans=max(ans,g+min(star(d),h+u+x))
    return ans


def envelope(bound):
    # For cost >= bound we need r >= ceil(bound/2) blocks.
    # A single block has at most 30 - 3r vertices.
    r=(bound+1)//2
    rows={(3,0):3}
    upper={}
    for step in range(1,10):
        new={}
        for (n,p),edges in rows.items():
            for cost in (1,2):
                for d in range(3,31-n):
                    if p+cost+2*((30-n-d)//3)<bound:
                        continue
                    assert d<=30-3*r
                    key=n+d,p+cost
                    new[key]=max(new.get(key,0),edges+block(d,cost==2))
        rows=new
        for (n,p),edges in rows.items():
            if p>=bound:
                upper[n]=max(upper.get(n,0),edges)
    return upper


def main():
    angular()
    print("Orders from 3 through 18")
    print("Edge bounds",*[star(d) for d in range(3,19)])
    print("Two parameters",*[block(d,True) for d in range(3,19)])
    print("One parameter",*[block(d,False) for d in range(3,19)])
    # Include all smaller n allowed by basis coverage, using T>=11.
    for threshold in (12,11,10,9,8):
        D=envelope(threshold)
        print('At least',threshold,'parameters, edge ceilings from n =',min(D),
              *(D[n] for n in sorted(D)))
        possible=[]
        for n,M in sorted(D.items()):
            for t in range(11,M//3+1):
                if lower(n,t)<=M:
                    possible.append((n,t))
        print('Remaining pairs',possible)
        if threshold==12:
            assert not possible
        if threshold==11:
            assert all(t>=14 for n,t in possible)
        if threshold==10:
            assert all(t>=13 for n,t in possible)
        if threshold==9:
            assert all(t>=12 or n==30 for n,t in possible)
    for n in range(26,31):
        print('Lower at',n,'from T=11 to 16',*[lower(n,t) for t in range(11,17)])


if __name__=='__main__':
    main()
