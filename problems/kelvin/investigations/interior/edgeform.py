#!/usr/bin/env python3
"""Boundary-only curvature charges in the all-wavelength lower pencil."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from tempfile import mkstemp
import os
import sys
from hashlib import sha256
import curvature_bounds
import material

BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/"investigations"/"rebuild"))
import replay
from replay import cr,double,grid,tip,mirrors
import angles,charts
import validation

if not __debug__:
    raise RuntimeError("assertions required")
SCRATCH=BASE/".scratch"/"interior"

LIM=(Q(".04968"),Q(".06313"),Q())
COST=(Q(".010"),Q(".014"),Q())
H=(Q(".149"),Q(".225"),Q())
PRICE=(Q(".0661"),Q(".0884"),Q())

def prices(cert):
    path=Path(__file__).with_name("samples.txt")
    assert sha256(path.read_bytes()).hexdigest()=="d07bfa05bcb86dbcee388a43c367ec808288238cb15e16ba33e29c443acfeca6"
    env,k=curvature_bounds.make(path,cert)
    assert len(k)==2
    for f,bound in enumerate(k):
        t=LIM[f]
        assert bound<t and t*t<COST[f]
        assert t*Q("1.000001")/(1-t*t/COST[f])<PRICE[f]
        assert PRICE[f]<Q(".15") and PRICE[f]*H[f]<Q(".032")
        print("F"+str(f+1),"energy",COST[f],"boundary",PRICE[f])
    for key,v in env.items():
        f=curvature_bounds.FAMILY[curvature_bounds.LABEL.index(key[0])]
        assert all(x<y and h>0 for x,y,h,q in v)
        assert v
        cert["edge_min"][key]=min(q-PRICE[f]*h for x,y,h,q in v)
    assert len(cert["edge_min"])==147

def edge(f,arcs,knots,tag,dist,J0,J1,det,ell,bounds):
    side=cr.outer(tag)
    zero=Q(),Q(),Q()
    if not side:return zero
    name=cr.SEAM[f][side[0]]
    if not name:return zero
    i=side[1]
    if name.startswith("-"):
        name=name[1:];i=19-i
    near=i==19 or (i==0 and name not in ("12","flat12","8"))
    if near:
        d2=dist(tag)/ell
        slow=tip.root(J0*det*d2)
        fast=tip.root(J1*d2)+Q(1,tip.ONE)
        assert Q(1,2000)<slow<=fast<Q(1,125)
        cost=Q(".157") if name!="8" else Q()
        cost+=PRICE[f]*H[f]*tip.high(Q(".97"),9)
        return Q(),Q(),cost*fast*tip.high(slow,9)
    x,y=knots[i],knots[i+1]
    if name=="8":
        v,w=Q(".159"),Q(".160")
    else:
        v,w=arcs[name,i][2:]
    q=bounds[name,i]
    return (y-x)*w*max(0,-q),(y-x)*v*max(0,q),Q()

def triangle(f,points,record,lo,knots,arcs,reserve,bounds):
    (a,b,c),ell,j0,j1,weights,variance=record
    assert 0<j0<=j1 and min(ell,a,c)>0
    tags=[tuple(sorted((points[k-1],points[k-2]))) for k in (0,1,2)]
    def dist(tag):
        (x0,y0),(x1,y1)=tag
        x,y=knots[x1]-knots[x0],knots[y1]-knots[y0]
        return (x/a)**2+((y-b*x/a)/c)**2
    verts=[(knots[x],knots[y]) for x,y in points]
    def diff(i,j):
        return mirrors.add(verts[i],mirrors.mult(-1,verts[j]))
    area=abs(mirrors.det(diff(1,0),diff(2,0)))/2
    diameter=max(map(dist,tags))
    p=Q(".1893")
    ck=j1*p*p*diameter/ell
    costs=[edge(f,arcs,knots,t,dist,j0,j1,(a*c*ell)**2,ell,bounds) for t in tags]
    w=1-reserve-COST[f]
    loss=sum(2*p*(1+p)*neg+Q(5,2)*price for neg,pos,price in costs)*diameter/(2*area*ell)
    er=max(Q(1,22),3*loss/w)
    ak=w-(1+1/er)*loss
    assert ak>0
    def basis(k):
        x,y=diff(k-1,k-2)
        return a*y-b*x,-c*x
    values=[basis(k) for k in (0,1,2)]
    mat=[[w*ell*mirrors.dot(x,y)/area for y in values] for x in values]
    for k,(neg,pos,price) in enumerate(costs):
        mat[k][k]+=pos-(1+er)*(neg+Q(55,32)*price)
        v=(1+er)*(neg/3+Q(45,32)*price)
        for i in (k-1,k-2):
            for j in (k-1,k-2):
                mat[i][j]+= -v if i==j else v
    M=area*j1/3
    I=tuple(area*(sum(weights)-x)/6 for x in weights)
    gamma=area*(sum(x*x for x in weights)+sum(weights)**2)/(12*j0)
    return (tags,mat,M,I),(area*j0,gamma,area*variance/j0),ak,ck/ak

def prepare():
    raw=mirrors.inputs(BASE/"references"/"s20v2_a15_rect48_y3reg_surrogate.json")
    cert=angles.velocity_data(raw)
    validation.test_turn(cert)
    cells={(2,i,j):value for (i,j),value in mirrors.rebuild(cert).items()}
    cells.update(charts.rebuild(cert))
    # The exact chord proof also certifies all 55 additional signed targets.
    q={tuple(k):tuple(map(Q,v[:2])) for k,v in raw["robin"]}
    cert["robin"]=[(k,(*q[tuple(k)],v[2],v[3])) for k,v in cert["robin"]]
    return cert,cells

def pencils(cert,cells):
    cert["edge_min"]={}
    prices(cert)
    S,E=double.geometry(cert)
    j,gd,eg=[Q(cert["bridge"][k]) for k in ("j","G_relative","eps_grad")]
    assert j<Q(".000003")
    old=replay.triangle
    cache={}
    try:
        replay.triangle=lambda *args: triangle(*args,cert["edge_min"])
        for reserve in (Q(".52"),Q(".00002")):
            rows,v,a,k=replay.assemble(cert,cells,reserve)
            G,W=double.volumes(S,v)
            assert k<Q(".001") and 0<G<12 and 0<W<Q(".03")
            assert (reserve-eg)/(1+gd)>(Q(".519") if reserve>Q(".1") else Q())
            print("Pencil reserve",reserve,"budget",mirrors.report(a,True),"ratio",mirrors.report(k),
                  "Gamma",mirrors.report(G),"D",mirrors.report(W),flush=True)
            cache[reserve]=rows,(G,W,k)
    finally:
        replay.triangle=old
    return S,E,cache

def tests(cert,cells,mode):
    S,E,cache=pencils(cert,cells)
    if mode=="local":return
    SCRATCH.mkdir(parents=True,exist_ok=True)
    paths=[]
    try:
        for _ in range(2):
            fd,name=mkstemp(dir=SCRATCH,prefix="elimination-")
            os.close(fd)
            paths.append(Path(name))
        double.build(paths[0])
        if mode!="outer":
            replay.gamma(cert,S,E,paths[0],cache)
        if mode!="gamma":
            grid.build_h(paths[1])
            replay.outer(cert,S,E,*paths,cache)
    finally:
        for p in paths:p.unlink(missing_ok=True)

if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--mode",choices=["local","gamma","outer","full"],default="full")
    a=p.parse_args()
    material.check()
    tests(*prepare(),a.mode)
