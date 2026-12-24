"""An independent vertical sweep, using half-angles for the strict test."""
from fractions import Fraction as F
from functools import cache
from math import isqrt
from pathlib import Path
import gzip
import json

M = 10**8
U = 2**100


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def divide(a,b,up):
    return -(-a//b) if up else a//b


@cache
def angle(a,b,up):
    """One-sided bound for atanh(a/b) by decreasing the argument."""
    require(0<=a<b,"argument")
    v = divide(a*U,b,up)
    multiplier = 1
    while 4*v>U:
        require(v<U and multiplier<256,"angle reduction")
        root = isqrt(U*U-v*v)
        if not up:
            root += 1
        v = divide(v*U,U+root,up)
        multiplier *= 2
    t = F(v,U)
    # 0 <= t <= 1/4. Work directly with powers, bounding the positive tail.
    value = sum(t**j/j for j in range(1,64,2))
    if up:
        value += t**65/(65*(1-t*t))
    return multiplier * value


def beyond(x,z):
    if x>z:
        x,z = z,x
    if x<=0:
        return False
    n = x*x+z*z
    if n>=M*M:
        return True
    r = isqrt(n*U*U)//M
    lower = angle(r,U,False)*U/r
    if x==z:
        upper = F(M*M,M*M-x*x)
    else:
        upper = angle((z-x)*M,M*M-x*z,True)*M/(z-x)
    return lower>upper


def vertical(rectangles):
    # On the vertical strip [a,b] we need z >= max(a,1/5).
    # Only use rectangles whose x-spans cover this entire closed strip.
    ends = sorted({0,M} | {p for r in rectangles for p in r[:2]})
    n = count = 0
    for a,b in zip(ends,ends[1:]):
        if 2*a*a>=M*M:
            break
        floor = max(a,20_000_000)
        ceiling = 99_950_000
        while floor<ceiling:
            step = max([v for l,h,u,v in rectangles if l<=a and b<=h and u<=floor]+[floor])
            if step==floor:
                require(beyond(a,floor),("vertical gap",a,b,floor))
                count += 1
                break
            floor = step
        n += 1
    return n,count


def read():
    result = []
    for name in sorted((Path(__file__).resolve().parent/"tiles").glob("*.gz")):
        raw = json.loads(gzip.decompress(name.read_bytes()))
        for r,_ in raw["rectangles"]:
            x,X,z,Z = r
            require(0<=x<X<M and 0<z<Z<M and X*X+Z*Z<M*M,"rectangle")
            result.append(tuple(r))
    return result


def main():
    rows = read()
    n,m = vertical(rows)
    print("Vertical check",len(rows),"rectangles,",n,"strips,",m,"supporting-plane tests")
    try:
        vertical([t for t in rows if t[0]!=0])
    except ArithmeticError:
        pass
    else:
        raise ArithmeticError("missing axis strip was accepted")


if __name__=="__main__":
    main()
