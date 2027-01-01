"""Two projected pentagon charts from closed-curve intervals."""

from fractions import Fraction as Q
from itertools import product

import free
import mirrors as m
from free import A,B,D,H,S,I,root


def anchors(f):
    if f==0:
        return ((B-2*A)/root(5),I(0)),(-S/root(5),I(S)),(A/root(5),I(B))
    return ((1/root(2),I(0)),(A/root(2),H/root(3)),(I(0),(Q("1.5")-3*S)/root(3)))


def primitive(knots,rates,start,end):
    """Endpoint envelopes valid by linear interpolation over each entire panel."""
    def shift(v,r,w):
        return tuple(b+w*d for b,d in zip(v,r,strict=True))
    left=[start]
    right=[end]
    if start is not None:
        for j in range(20):
            left.append(shift(left[-1],rates[j],knots[j+1]-knots[j]))
    for j in reversed(range(20)):
        right.append(shift(right[-1],rates[j],knots[j]-knots[j+1]))
    right.reverse()
    if start is not None:
        for u,v in zip(left,right,strict=True):
            for x,y in zip(u,v,strict=True):
                x.intersect(y)
    ans=[]
    for j in range(20):
        table=right if j>=10 or start is None else left
        ans.append((table[j],table[j+1]))
    return ans


def curves(f,knots,top,right,rates):
    # Dispose of the bilinear top chord. Left and right are absolute positions.
    point,mid,last=anchors(f)
    if f==0:
        left_rates=rates["a"]
        left_pts=primitive(knots,left_rates,point,mid)
        right_rates=[(-I(*w)/root(5),I(B)) for w in top]
        right_pts=primitive(knots,right_rates,None,last)
        top_rates=rates["b"]
        chord=m.add(last,m.mult(-1,mid))
    else:
        start=(I(0),I(0))
        left_rates=[last]*20
        left_pts=primitive(knots,left_rates,start,last)
        right_rates=[(-(I(*w)+D)/root(2),H/root(3)) for w in right]
        right_pts=primitive(knots,right_rates,point,mid)
        top_rates=rates["2"]
        chord=m.add(mid,m.mult(-1,last))
    top_rates=[m.mult(-1,m.add(w,chord)) for w in reversed(top_rates)]
    zero=(I(0),I(0))
    top_pts=primitive(knots,top_rates,zero,zero)
    return left_pts,left_rates,right_pts,right_rates,top_pts,top_rates


def tangents(knots,edge,i,j):
    L,Lp,R,Rp,T,Tp=edge
    def columns(k):
        s,t=knots[i+k],knots[j+k]
        x=m.add(m.add(R[j][k],m.mult(-1,L[j][k])),m.mult(t,Tp[i]))
        y=m.add(T[i][k],m.add(m.mult(1-s,Lp[j]),m.mult(s,Rp[j])))
        return x,y
    points=[columns(k) for k in range(2)]
    def vertex(si,ti,selection):
        return tuple(tuple(points[k][axis][a][selection[2*axis+a]] for a in (0,1))
                     for axis,k in enumerate((ti,si)))
    return [[vertex(s,t,sel) for s,t in product((0,1),repeat=2)] for sel in product((0,1),repeat=4)]


def distance_box(f,knots,edge,i,j,refine):
    # Phi=(1-s)L(t)+sR(t)+t T(s). Each component is bounded by
    # the four corners of any subrectangle by bilinear interpolation.
    L,_,R,_,T,_=edge
    def point(si,ti):
        s,t=knots[i+si],knots[j+ti]
        return m.add(m.add(m.mult(1-s,L[j][ti]),m.mult(s,R[j][ti])),m.mult(t,T[i][si]))
    rect=[point(s,t) for s,t in product((0,1),repeat=2)]
    corners=anchors(f)
    tips=list(corners)+[(x,-y) for x,y in corners[1:]]
    def axis(p,q):
        return max(Q(),p.lo-q.hi,q.lo-p.hi)**2,max(abs(p.lo-q.hi),abs(p.hi-q.lo))**2
    def distances(box):
        res=[]
        for a,b in tips:
            l,u=axis(box[0],a)
            r,v=axis(box[1],b)
            res.append((m.root(l+r),m.high_root(u+v)))
        return res
    def hull(rows):
        return tuple(I(min(r[k].lo for r in rows),max(r[k].hi for r in rows)) for k in (0,1))
    bounds=distances(hull(rect))
    if refine==1 or min(z[0] for z in bounds)>Q(".16"):
        return tuple(zip(*bounds))
    def sample(a,b):
        s,t=Q(a,refine),Q(b,refine)
        weights=((1-s)*(1-t),(1-s)*t,s*(1-t),s*t)
        return tuple(sum((r[k]*w for r,w in zip(rect,weights)),I(0)) for k in (0,1))
    samples={(a,b):sample(a,b) for a,b in product(range(refine+1),repeat=2)}
    def tile(a,b):
        return distances(hull([samples[a+x,b+y] for x,y in product((0,1),repeat=2)]))
    rows=[tile(a,b) for a,b in product(range(refine),repeat=2)]
    return tuple(min(r[k][0] for r in rows) for k in range(5)),tuple(max(r[k][1] for r in rows) for k in range(5))


def rebuild(cert,verbose=True):
    knots,top,right=m.derivatives(cert)
    rates=free.free_rates(cert,knots,verbose=False)
    result={}
    for f in (0,1):
        edges=curves(f,knots,top,right,rates)
        lift=m.high_root(1+[Q(".11"),Q(".175")][f]**2)
        tip_cells=({(0,0),(0,19),(19,19)},{(19,0),(19,19),(0,19)})[f]
        rmax,ell_min,j_min=Q(0),Q(1),Q(1)
        for i,j in product(range(20),repeat=2):
            lo,hi=distance_box(f,knots,edges,i,j,1)
            if (min(lo)==0)!=((i,j) in tip_cells):
                lo,hi=distance_box(f,knots,edges,i,j,4)
            assert (min(lo)==0)==((i,j) in tip_cells),(f,i,j,lo,hi)
            if min(lo)==0:
                rmax=max(rmax,hi[lo.index(0)])
            assert sum(x<=Q(".085") for x in lo)<=1
            box=m.scaled_sample_set(tangents(knots,edges,i,j))
            triples=((1,3,2),(1,0,2)) if (i,j) in ((0,19),(19,0)) else ((0,2,3),(0,1,3))
            metrics=[m.metric(box,tri,lift) for tri in triples]
            ell_min=min(ell_min,*(t[1] for t in metrics))
            j_min=min(j_min,*(t[2] for t in metrics))
            result[f,i,j]=(lo,hi,metrics)
        if verbose:
            print("F%d independent triangles 800"%(f+1),"minimum ell",m.report(ell_min,True),
                  "minimum density",m.report(j_min,True),"tip radii below",m.report(rmax),flush=True)
    return result


if __name__=="__main__":
    cert=m.inputs()
    rebuild(cert)
