"""Integer coefficient expansion for the nonproduct local comparison."""
from collections import defaultdict


def add(*terms):
    z=defaultdict(int)
    for t in terms:
        for k,v in t.items():
            z[k]+=v
    return {k:v for k,v in z.items() if v}


def mul(*terms):
    r={(0,0):1}
    for f in terms:
        z=defaultdict(int)
        for (i,j),x in r.items():
            for (k,l),y in f.items():
                z[i+k,j+l]+=x*y
        r=z
    return dict(r)


def const(c):
    return {(0,0):c}


def mat():
    # eta = (3+u)/11, xi = v/11. Each entry scaled by 11^4.
    a={(0,0):3,(1,0):1}
    b={(0,1):1}
    c=const(11)
    H=add(a,b,c)
    q=add(a,mul(const(-1),b))
    r=add(c,a)
    s=add(c,b)
    A=add(mul(const(2),add(a,b),r,H,H),mul(const(-1),q,q,r,r))
    B=mul(const(-1),q,q,r,s)
    C=add(mul(const(4),a,b,H,H),
          mul(q,q,add(mul(add(mul(const(2),a),const(-11)),H),
                      const(121),mul(const(-1),a,a))))
    return A,B,C,add(mul(A,C),mul(const(-1),B,B))


def check():
    a,_,c,d=mat()
    for p,n in [(a,14),(c,14),(d,41)]:
        if not (len(p)==n and (0,0) in p and min(p.values())>0):
            raise ValueError("nonpositive coefficient or incorrect support")
    print("Strict two-by-two test verified. Positive terms",len(a),len(c),len(d))


if __name__=="__main__":
    check()
