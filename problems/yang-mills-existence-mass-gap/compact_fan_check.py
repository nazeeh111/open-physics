"""Verify compact-coordinate fans with wrap at the terminal vertex."""
from itertools import product

def fan(a,v,h,c,r):
    p=[(0,0),(1,0)]
    u=1
    while u<v:
        b=h*2*u//v
        p += [(x,h*u//v) for x in range(u+1,u+c(u)+1)]
        p += [(u+c(u),y) for y in range(h*u//v+1,b+1)]
        p += [(x,b) for x in range(u+c(u)+1,2*u+1)]
        u*=2
    tail=[(a-x,y) for x,y in reversed(p)]
    p += [(x,h) for x in range(v+1,a-v)]
    p += tail
    assert len(p)==a+2*h+1 and p[-1]==(a,0)
    edges=set()
    for (x,y),(z,w) in zip(p,p[1:]):
        assert (z-x,abs(w-y)) in ((1,0),(0,1))
        e=(x%r, min(y,w), z==x)
        assert e not in edges
        edges.add(e)
    return len(edges)

def checks():
    paths=full=slots=0
    for r in range(4,100):
        for a in sorted({4,r,r-1,r//2}):
            v=1
            while 4*v<=a:
                for h,turn in product(range(v),range(3)):
                    c=lambda u: (0,u//2,u-1)[turn]
                    slots+=fan(a,v,h,c,r)
                    paths+=1
                    full+=a==r
                v*=2
    # Positive slots at period two must not be merged by unordered endpoints.
    slots2={(x,(x+1)%2) for x in range(2)}
    assert len(slots2)==2 and len({tuple(sorted(e)) for e in slots2})==1
    print("compact fans, full turns, edge slots",paths,full,slots)
    tests=0
    for h,R in product((2,4,8,16,32,64,128),range(1,513)):
        n=(R+h-1)//h
        lens=[R//n + (i<R%n) for i in range(n)]
        assert max(lens)<=h and min(lens)*2>=min(h,R)
        assert n*min(h,R)<=2*R
        tests+=1
    print("compact partitions",tests)
if __name__=="__main__":
    checks()
