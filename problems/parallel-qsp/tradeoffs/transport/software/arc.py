"""Rational 20-root instance of the phase obstruction.

Every bracket comes from opposite signs of a rational polynomial. The
twenty disjoint brackets exhaust the degree. The direct product bounds
control all separated assignments without enumerating those assignments.
"""
from fractions import Fraction as Q
from math import prod
import json
import projections as p

N = 20
B = Q(1,300)
D = Q(1,17100)
S = Q(1,450)
ROOTS = [(Q(0),D)]*(N-1)+[(Q(2),B)]


def check(ok):
    p.require(ok, "arc certificate failed")


def sign(t):
    # Sign of Re P(t) - Im P(t)/S using Gaussian integers.
    x, y = t.numerator, t.denominator
    a, b = 1, 0
    for u, v in ROOTS:
        c, d = (x-u*y)/v, -y
        check(c.denominator==1)
        z = int(c)
        a,b = a*z-b*d, b*z+a*d
    return a*S.numerator-b*S.denominator


def isolate():
    grid = [Q(-105,100),Q(-95,100)]
    grid.extend(D*j/8 for j in range(-120,121))
    grid.extend([Q(95,100),Q(105,100)])
    signs = list(map(sign,grid))
    check(all(signs))
    boxes = []
    for a,b,x,y in zip(grid,grid[1:],signs,signs[1:]):
        if x*y>=0:
            continue
        for _ in range(80):
            t = (a+b)/2
            v = sign(t)
            check(v)
            if v*x>0:
                a=t
            else:
                b=t
        check(sign(a)*sign(b)<0 and a<b)
        boxes.append((a,b))
    check(len(boxes)==N)
    check(all(x[1]<y[0] for x,y in zip(boxes,boxes[1:])))
    return boxes


def weights(bounds):
    a,b = bounds
    check(a*b>0 and b<2)
    lo,hi = min(a*a,b*b),max(a*a,b*b)
    m = N-1
    return (1/(1+m*D*((a-2)**2+B**2)/(B*(lo+D**2))),
            1/(1+m*D*((b-2)**2+B**2)/(B*(hi+D**2))))


def product_bounds(boxes):
    roots = [((a+b)/2,Q(0)) for a,b in boxes]
    re, im, _, scale = p.root_product(roots,range(1,len(roots)+1))
    check(not any(im))
    low,high,_,_ = p.norm_bounds(re,scale)
    check(all(-2<=a<=b<=2 for a,b in boxes))
    err = len(roots)*3**(len(roots)-1)*max((b-a)/2 for a,b in boxes)
    check(low>err)
    return low-err,high+err


def report():
    boxes = isolate()
    wl,wh = weights(boxes[0]),weights(boxes[-1])
    q = N//2
    gap = Q(q,N-1)*(wh[0]-wl[1])
    check(gap>Q(1,5))
    re,im,_,scale = p.root_product(ROOTS,range(1,N+1))
    Qxi = p.add([v*S.numerator for v in re],
                [v*S.denominator for v in im],-1)
    lo,hi,_,_ = p.norm_bounds(Qxi,scale*S.numerator)
    approximate = product_bounds(boxes)
    check(approximate[0]<=hi and lo<=approximate[1])
    numerator = (1-boxes[0][1])*(1+boxes[-1][0])*prod(
        1-max(abs(a),abs(b)) for a,b in boxes[1:-1])
    check(all(-1<a<b<1 for a,b in boxes[1:-1]))
    separated = numerator/hi
    first = product_bounds(boxes[:q-1]+boxes[-1:])
    second = product_bounds(boxes[q-1:-1])
    check(separated>100 and first[1]*second[1]<3*lo)

    def display(pair):
        return p.interval(*pair,1,8)

    return {"degree":N, "height_common":str(D), "height_single":str(B),
            "phase_half_angle_tangent":str(S), "isolated_real_roots":len(boxes),
            "left_root_modulus":display((-boxes[0][1],-boxes[0][0])),
            "right_root":display(boxes[-1]), "left_weight":display(wl),
            "right_weight":display(wh), "separation_probability_lower":display((gap,gap))[0],
            "full_norm":display((lo,hi)), "separated_cost_lower":display((separated,separated))[0],
            "one_joined_split":display((first[0]*second[0]/hi,first[1]*second[1]/lo))}


if __name__=="__main__":
    print(json.dumps(report(),indent=2))
