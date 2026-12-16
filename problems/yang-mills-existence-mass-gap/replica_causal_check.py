"""Predictable temporal substitution with noncommuting quaternion frames."""
from itertools import product


def mul(x,y):
    sign=(1 if x*y>0 else -1)
    a=abs(x)-1
    b=abs(y)-1
    if a==0 or b==0:
        return sign*(a+b+1)
    if a==b:
        return -sign
    return sign*(1 if (b-a)%3==1 else -1)*(7-a-b)


def inv(x):
    return x if abs(x)==1 else -x


def M(x,y):
    return tuple(mul(a,b) for a,b in zip(x,y))


def I(x):
    return tuple(map(inv,x))


def cycle(x,k):
    return x[k:]+x[:k]


def check():
    frames=[((2,3,4),(3,4,2),(-4,2,3)),((3,2,1),(-4,1,2),(3,-4,1))]
    group=(1,-1,2,-2,3,-3,4,-4)
    tested=lost=0
    for h,g,gnew in frames:
        R=M(g,h)
        v=M(g,I(gnew))
        for k in (1,2):
            for terminal in (True,False):
                seen=set()
                constant=None
                for b in product(group,repeat=3):
                    Rnew=M(gnew,M(h,b))
                    assert M(R,M(b,I(Rnew)))==v
                    target=cycle(Rnew,k) if terminal else Rnew
                    out=M(I(R),M(cycle(v,k),target))
                    before=cycle(b,k) if terminal else b
                    fac=M(out,I(before))
                    if constant is None:
                        constant=fac
                    assert constant==fac
                    assert M(R,M(out,I(target)))==cycle(v,k)
                    if terminal:
                        lost+=M(R,M(out,I(Rnew)))!=cycle(v,k)
                    seen.add(out)
                    tested+=1
                assert len(seen)==8**3
    assert lost>0
    return tested,lost


if __name__=="__main__":
    print("triangular identities and terminal-frame omissions:",*check())
