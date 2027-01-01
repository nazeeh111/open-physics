"""Uniform certificates for two equal factors over a common lift.

Run python3 -BSO robust.py band.json. Only integer and rational
arithmetic is used. Every successful result proves bounds on the
continuous rectangle, including the limit of unbounded heights.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt, lcm, prod
from pathlib import Path
import argparse
import json


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def unique(pairs):
    obj={}
    for k,v in pairs:
        require(k not in obj, "duplicate field")
        obj[k]=v
    return obj


def number(q):
    require(type(q) in (str,int), "use integers or quoted rationals")
    return Q(q)


def read(raw):
    require(type(raw) is dict and set(raw)=={'k','q','sites'} and
            type(raw['k']) is int and type(raw['q']) is int and
            raw['k']==2 and raw['q']==4 and type(raw['sites']) is list,
            'expected the balanced eight-site problem')
    roots=[]
    for row in raw['sites']:
        require(type(row) is list and len(row) in [2,3] and
                type(row[-1]) is int and row[-1]==1,
                'expected simple sites')
        roots.append((number(row[0]),number(row[1]) if len(row)==3 else Q(0)))
    require(len(roots)==8, 'expected eight roots')
    return tuple(roots)


# All indices in the certificate are one-based, in the supplied order.
ALL = tuple(range(1,9))
BEST=(1,4,5,8)
NEXT=(1,3,6,8)
P_LO=Q('0.00137253590929767444316045653871333081296754341185003524')
P_HI=P_LO+Q(1,10**56)
X0=Q('-0.8970971664003792031529875624416928411311742225')

# Pointwise witnesses (x,v) and lower decimal truncations used to
# specify the proposed upper bounds. They are proposals only, and
# every claimed inequality is checked independently below.
POINTS={
    (1,4,5,8):(
        '-0.6494258223738597356321584510734874898683900346',
        '0.1427109715625853490472015694451455062628752785',
        '0.13715200915896952504312612920459829413'),
    (2,3,6,7):(
        '-1',
        '0.0398191567537155192091519924492491365783132306',
        '0.16243155154718486111186461265267209536'),
    (1,3,6,8):(
        '0.0133003915083541173826845445749702356475586768',
        '0.1984416707450448546156522164876094436049450387',
        '0.12366042851710362196287494055741471212'),
    (2,4,5,7):(
        '-1',
        '0.0398191567537155192091519924492491365783132306',
        '0.32601459780322325645432238896811481096'),
}


def complement(group):
    return tuple(i for i in ALL if i not in group)


def value(roots,group,x,v=0):
    return prod((x-a)**2+b*b+v*v for a,b in (roots[i-1] for i in group))


def convolve(p,q):
    """Unnormalized homogeneous coefficients, rows are increasing powers of y."""
    n,m=len(p)+len(q)-1,len(p[0])+len(q[0])-1
    a=[[0]*m for _ in range(n)]
    for j,row in enumerate(p):
        for h,b in enumerate(q):
            for i,v in enumerate(row):
                for k,w in enumerate(b):
                    a[j+h][i+k]+=v*w
    return a


def integers(roots):
    d=lcm(*(v.denominator for pair in roots for v in pair))
    return d, tuple((int(d*a),int(d*b)) for a,b in roots)


def homogeneous(roots,group,v=None):
    """For v=None compactify with y=v²/(1+v²), otherwise fix v."""
    d,pairs=integers(roots)
    out=[[1]]
    scale=1
    for i in group:
        a,b=pairs[i-1]
        l,r=-d-a,d-a
        row=[l*l+b*b, 2*(l*r+b*b), r*r+b*b]
        other=[d*d,2*d*d,d*d]
        if v is None:
            factor=[row,other]
            scale*=d*d
        else:
            w=Q(v)**2
            factor=[[x*w.denominator+y*w.numerator for x,y in zip(row,other)]]
            scale*=d*d*w.denominator
        out=convolve(out,factor)
    return out,scale


def bernstein(p):
    """Return integer Bernstein control net and its positive common scale."""
    n,m=len(p)-1,len(p[0])-1
    binoms=[[comb(n,j)*comb(m,i) for i in range(m+1)] for j in range(n+1)]
    scale=lcm(*(a for row in binoms for a in row))
    return (tuple(tuple(x*(scale//b) for x,b in zip(row,d))
                  for row,d in zip(p,binoms)),scale)


def halves(row):
    """Return both midpoint restrictions multiplied by 2^degree."""
    a,b=[],[]
    while row:
        j=len(row)-1
        a.append(row[0]<<j)
        b.append(row[-1]<<j)
        row=tuple(x+y for x,y in zip(row,row[1:]))
    return tuple(a),tuple(reversed(b))


def split(net,axis):
    if axis==1:
        net=tuple(zip(*net))
    a,b=map(tuple,zip(*(halves(row) for row in net)))
    if axis==1:
        return tuple(zip(*a)),tuple(zip(*b))
    return a,b


def diff(p,q,num,den):
    return tuple(tuple(num*x-den*y for x,y in zip(a,b)) for a,b in zip(p,q))


def dec(x,d=15):
    if x<0:
        return '-'+dec(-x,d)
    return str(x//10**d)+'.'+str(x%10**d).zfill(d)


def root_interval(l,h,d=15):
    def scaled(v):
        return isqrt(v.numerator*10**(2*d)//v.denominator)
    return dec(scaled(l),d),dec(scaled(h)+1,d)


def mixed_nonnegative(F,G):
    """Certify F>=0 or G>=0 at each point, via one nonnegative linear combination."""
    if all(min(row)>=0 for row in F) or all(min(row)>=0 for row in G):
        return True
    # Find lambda >=0 with every coefficient of F+lambda G nonnegative.
    lo,ld,hi,hd=0,1,1,0
    for row1,row2 in zip(F,G):
        for f,g in zip(row1,row2):
            if f<0:
                if g<=0:
                    return False
                if -f*ld>lo*g:
                    lo,ld=-f,g
            elif g<0 and (hd==0 or f*hd<hi*(-g)):
                hi,hd=f,-g
            if hd and lo*hd>hi*ld:
                return False
    return True


def line_bound(roots,group,v,cap):
    """Prove A(x,v)<=cap for every x."""
    h,s=homogeneous(roots,group,v)
    (row,),factor=bernstein(h)
    todo=[(tuple(cap.numerator*s*factor-cap.denominator*a for a in row),0)]
    leaves=depth=0
    while todo:
        r,j=todo.pop()
        if min(r)>=0:
            leaves+=1
            depth=max(depth,j)
        else:
            require(j<144 and min(r[0],r[-1])>=0, ('failed line bound',group,v,cap))
            todo.extend((child,j+1) for child in halves(r))
    return leaves,depth


def certify(roots,group,m,window=None):
    """Bound a normalized factor on the full compact domain.

    When a window is supplied, bound the complement of that window.
    The window gives rational bounds for ordinary x and height v.
    """
    h,s=homogeneous(roots,group)
    k,t=homogeneous(roots,complement(group))
    A,l=bernstein(h)
    B,j=bernstein(k)
    require(l*s==j*t, 'unequal common scales')
    C=tuple(tuple(l*s*(row==0) for _ in r) for row,r in enumerate(A))
    F=diff(C,A,m.numerator,m.denominator)
    alpha=m*m/P_LO
    G=diff(B,A,alpha.numerator,alpha.denominator)
    if window is not None:
        x0,x1,v0,v1=window
        tl,th=(1+x0)/2,(1+x1)/2
        yl,yh=v0**2/(1+v0**2),v1**2/(1+v1**2)
    stack=[(F,G,0,0,0)]
    certified=inside=depth=0
    while stack:
        f,g,i,j,level=stack.pop()
        depth=max(depth,level)
        if mixed_nonnegative(f,g):
            certified+=1
            continue
        if window is not None:
            tx,ty=1<<((level+1)//2),1<<(level//2)
            if (tl*tx<=i and i+1<=th*tx and yl*ty<=j and j+1<=yh*ty):
                inside+=1
                continue
        require(level<340,('unresolved rectangle',group,level,i,j))
        axis=level%2
        fd,gd=split(f,axis),split(g,axis)
        for u in [0,1]:
            stack.append((fd[u],gd[u],i if axis else 2*i+u,
                          2*j+u if axis else j,level+1))
    return certified,inside,depth


def box(x):
    return x if isinstance(x,Box) else Box(x)


class Box:
    """Closed rational interval."""
    __slots__=('l','h')
    def __init__(self,l,h=None):
        self.l=Q(l)
        self.h=Q(l if h is None else h)
        require(self.l<=self.h,'bad interval')
    def __add__(self,other):
        rhs=box(other)
        return Box(self.l+rhs.l,self.h+rhs.h)
    __radd__=__add__
    def __neg__(self):
        return Box(-self.h,-self.l)
    def __sub__(self,other):
        return self+(-box(other))
    def __mul__(self,other):
        rhs=box(other)
        endpoints=[a*b for a in (self.l,self.h) for b in (rhs.l,rhs.h)]
        return Box(min(endpoints),max(endpoints))
    __rmul__=__mul__
    def inv(self):
        require(self.l>0,'nonpositive inverse')
        return Box(1/self.h,1/self.l)


def derivatives(roots,group,x,w):
    """The product and the first and second partials of its log in x,w=v²."""
    value=Box(1)
    X=Y=XX=XY=YY=Box(0)
    for i in group:
        a,b=roots[i-1]
        t=x-a
        q=t*t+b*b+w
        u=q.inv()
        v=2*t*u
        value=value*q
        X=X+v
        Y=Y+u
        XX=XX+2*u-v*v
        XY=XY-v*u
        YY=YY-u*u
    return value,X,Y,XX,XY,YY


def unique_contact(roots,group,window):
    """Prove the maximum is on P=p, then isolate a unique contact."""
    xl,xh,vl,vh=window
    x=Box(xl,xh)
    # Enclose all solutions of P(x,w)=p for x in this window. At these
    # solutions w is strictly positive and varies smoothly with x.
    gap=Q(1,10**8)
    w=Box(vl*vl-gap,vh*vh+gap)
    require(w.l>0 and -1<=xl<=xh<=1,'invalid interior rectangle')
    left=derivatives(roots,ALL,x,Box(w.l))[0]
    right=derivatives(roots,ALL,x,Box(w.h))[0]
    require(left.h<P_LO and P_HI<right.l,('contact level',group))
    _,a,b,ax,aw,bw=derivatives(roots,group,x,w)
    _,c,d,cx,cw,dw=derivatives(roots,complement(group),x,w)
    require((b-d).h<0,('decreasing vertical ratio',group))
    # On P=p the sign of the horizontal derivative is that of N.
    N=a*d-b*c
    if xl==-1:
        require(N.h<0,('endpoint orientation',group))
        return "left endpoint"
    require(-1<xl<xh<1,'unexpected window')
    Nx=ax*d+a*cw-aw*c-b*cx
    Nw=aw*d+a*dw-bw*c-b*cw
    require((Nx*(b+d)-Nw*(a+c)).h<0, ('strictly decreasing contact numerator',group))
    return "interior"


def cell(v,d=12):
    n=10**d
    low=(v.numerator*n)//v.denominator
    return Q(low,n),Q(low+1,n)


def window_text(w,d=12):
    n=10**d
    require(all((u*n).denominator==1 for u in w),'window rounding')
    return [dec(int(u*n),d) for u in w]


def code(group):
    return ''.join(map(str,group))


def ranking(roots,lenses,levels):
    # Use rational lower tests on the real axis and
    # on the real axis with some grid values raised to 1/10.
    small=Q(1,10)
    grid=[Q(i,32) for i in range(-32,33)]
    raises=[(x,small) for x in grid if value(roots,ALL,x,small)<=P_LO]
    pools=[[(x,0) for x in grid],[(x,0) for x in grid]+raises]
    groups=[(1,)+choices for choices in combinations(range(2,9),3)]
    def lower(g,pool):
        return prod(max(value(roots,b,x,v) for x,v in pool)
                    for b in (g,complement(g)))/P_HI
    real,raised=[{g:lower(g,pool) for g in groups} for pool in pools]
    require(len(groups)==35,'allocation count')
    rest=[g for g in groups if g not in (BEST,NEXT)]
    winners=[min((real[g],g) for g in groups if g!=BEST),
             min((real[g],g) for g in rest),
             min((raised[g],g) for g in rest)]
    require(winners[0][0]>levels[BEST][1], 'best not separated')
    short=Q('0.104')
    small_counts=line_bound(roots,NEXT,small,short)
    short_next=short*lenses[complement(NEXT)][1]/P_LO
    require(winners[1][0]>short_next,'small-cap rank two unresolved')
    require(winners[2][0]>levels[NEXT][1],'large-cap rank two unresolved')
    return {
        'tested_splits':len(groups),
        'lower_other_than_first_at_zero':root_interval(winners[0][0],winners[0][0],6)[0],
        'runner_up_cap_0.1_upper':root_interval(short_next,short_next,6)[1],
        'lower_excluding_top_two_at_zero':root_interval(winners[1][0],winners[1][0],6)[0],
        'lower_excluding_top_two_at_cap_0.1':root_interval(winners[2][0],winners[2][0],6)[0],
        'grid_points_raised_at_cap_0.1':len(raises),
        'runner_up_line_leaves_depth':small_counts,
        'strict_order_for_every_cap':[code(BEST),code(NEXT)]
    }


def slope_net(h,k):
    def derivative(a):
        d=len(a)-1
        return [[(j+1)*x-(d-j)*y for x,y in zip(a[j+1],a[j])]
                for j in range(d)]
    numerator=diff(convolve(h,derivative(k)),
                   convolve(k,derivative(h)),1,1)
    return bernstein(numerator)[0]


def slope_bound(roots,group,r):
    """Prove r*B>A or B_y*A > B*A_y on the compact square."""
    h,s=homogeneous(roots,group)
    k,t=homogeneous(roots,complement(group))
    A,l=bernstein(h)
    B,j=bernstein(k)
    require(l*s==j*t, 'incompatible scales')
    rows=diff(B,A,r.numerator,r.denominator)
    sign=slope_net(h,k)
    todo=[(rows,sign,0)]
    first=second=depth=0
    while todo:
        f,d,k=todo.pop()
        depth=max(depth,k)
        if all(min(row)>0 for row in f):
            first+=1
        elif all(min(row)>0 for row in d):
            second+=1
        elif k>=80:
            raise ArithmeticError(('unresolved ratio or derivative',group,r))
        else:
            todo.extend((a,b,k+1) for a,b in zip(split(f,k%2),split(d,k%2)))
    return (first,second,depth)



def common_lift(roots):
    """For all 70 oriented factors, maximization can stay on P<=p."""
    grid=[Q(j,32) for j in range(-32,33)]
    totals=[0,0,0]
    groups=0
    for g in combinations(ALL,4):
        lower=max(value(roots,g,x) for x in grid)**2 / P_HI
        threshold=Q(5) if g in POINTS else Q(99,100)*lower
        require(1<threshold<lower, ('invalid real comparison',g))
        a,b,depth=slope_bound(roots,g,threshold)
        totals=[totals[0]+a,totals[1]+b,max(totals[2],depth)]
        groups+=1
    require(groups==70,'missing orientation')
    return {'oriented_factors':groups, 'ratio_boxes':totals[0],
            'derivative_boxes':totals[1], 'maximum_depth':totals[2]}


def run(roots):
    base=value(roots,ALL,X0)
    require(P_LO<=base<=P_HI, 'uncertified real peak sample')
    baseline=line_bound(roots,ALL,Q(0),P_HI)
    lenses={}
    report={}
    for group,params in POINTS.items():
        x,v,m=map(Q,params)
        hi=m+Q(1,10**38)
        require(-1<=x<=1 and 0<=v<=Q(1,4),'bad lower witness')
        require(value(roots,ALL,x,v)<=P_LO,('witness exceeds lower peak',group))
        lo=value(roots,group,x,v)
        require(lo<hi, 'bad upper endpoint')
        fixed=certify(roots,group,hi)
        floor=hi-Q(1,10**32)
        require(0<floor and floor**2*P_HI<lo**2*P_LO,'invalid contact margin')
        window=(*cell(x),*cell(v))
        plateau=certify(roots,group,floor,window)
        require(plateau[1]>0,'no contact rectangle')
        kind=unique_contact(roots,group,window)
        lenses[group]=(lo,hi,window)
        report[code(group)]={
            'x_and_v_bounds':window_text(window),
            'contact':kind,
            'uniform_covered_exempt_depth':fixed,
            'plateau_covered_exempt_depth':plateau
        }
    levels={}
    costs={}
    for group in [BEST,NEXT]:
        l,h,ca=lenses[group]
        a,b,cb=lenses[complement(group)]
        require(ca[1]<cb[0] or cb[1]<ca[0], 'contacts do not separate')
        require(ca[2]>cb[3], 'different governing cap')
        levels[group]=(l*a/P_HI,h*b/P_LO)
        costs[code(group)]={
            'plateau_cost':root_interval(*levels[group],24),
            'least_cap_attaining_plateau':window_text(ca[2:])
        }
    return {'baseline_leaves_depth':baseline,'one_common_worst_lift':common_lift(roots),
            'ranking':ranking(roots,lenses,levels),'costs':costs,'factors':report}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',nargs='?',type=Path,
                        default=Path(__file__).with_name('band.json'))
    args=parser.parse_args()
    data=json.loads(args.input.read_text(encoding='utf-8'),object_pairs_hook=unique)
    print(json.dumps(run(read(data)),indent=2))
