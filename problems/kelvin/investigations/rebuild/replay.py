#!/usr/bin/env python3
"""Retest the smooth all-direction spectral inputs with independent local geometry."""

import argparse
import os
import sys
import tempfile
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

import mirrors

BASE=mirrors.BASE
sys.path.insert(0,str(BASE/"proofs"))
import comparison as cr
import double
import grid
import tip


def regular(orientations,arcs,knots,tag):
    side=cr.outer(tag)
    zero=(Q(),Q())
    if side is None:
        return zero
    name=orientations[side[0]]
    k=side[1]
    if name.startswith("-"):
        name=name[1:]
        k=19-k
    if name in ("","8") or k==19 or (k==0 and name not in ("12","flat12")):
        return zero
    low,high,v,w=arcs[name,k]
    assert low<=high and 0<v<=w
    width=knots[k+1]-knots[k]
    return max(-low,0)*width*w,max(low,0)*width*v


def triangle(f,points,record,lo,knots,arcs,reserve):
    (a,b,c),ell,j0,j1,*flux=record
    assert 0<j0<=j1 and min(ell,a,c)>0
    tags=[tuple(sorted((points[k-1],points[k-2]))) for k in (0,1,2)]

    def segment(tag):
        (x0,y0),(x1,y1)=tag
        return knots[x1]-knots[x0],knots[y1]-knots[y0]
    def length2(tag):
        x,y=segment(tag)
        return (x/a)**2+((y-b*x/a)/c)**2

    verts=[(knots[x],knots[y]) for x,y in points]
    e,f0=(mirrors.add(t,mirrors.mult(-1,verts[0])) for t in verts[1:])
    area=abs(mirrors.det(e,f0))/2
    assert area>0
    diameter=max(map(length2,tags))
    p=Q(".1893")
    ck=j1*p*p*diameter/ell
    signed=[regular(cr.SEAM[f],arcs,knots,tag) for tag in tags]
    w,V,ev,er,ak,terminal,edges=tip.revised(
        f,lo,j0,j1,area,p,ck,points,tags,cr.outer,cr.SEAM,length2,signed,
        (a*c*ell)**2,diameter,ell,knots,reserve)
    if flux and f<2 and min(lo)>0:
        # Face-specific ceilings from the bulk Hessian fields.
        # Retain the old Young parameter, which remains an admissible split.
        d=min(Q(".14"),min(lo))
        bound=(Q(".149"),Q(".225"))[f]
        drop=(Q(".23")**2-bound**2)*tip.high(d,18)
        V-=drop
        ak+=(1+1/ev)*drop*ck
        assert V>0
    # The affine basis gradients are the perpendicular edge vectors divided
    # by the triangle area. A simultaneous sign does not affect the form.
    def basis(k):
        x,y=mirrors.add(verts[k-1],mirrors.mult(-1,verts[k-2]))
        return (a*y-b*x,-c*x)
    values=[basis(k) for k in (0,1,2)]
    M=area*j1/3
    I=area*(j0+j1)/6
    mat=[[w*ell*mirrors.dot(x,y)/area for y in values] for x in values]
    for k,((neg,pos),price) in enumerate(zip(edges,terminal)):
        mat[k][k]+=pos-(1+ev)*V*M-(1+er)*(neg+Q(55,32)*price)
        v=(1+er)*(neg/3+Q(45,32)*price)
        for i in (k-1,k-2):
            for j in (k-1,k-2):
                mat[i][j]+= -v if i==j else v
    vol=(area*j0,area*((j0+j1)/2)**2/j0,area*((j1-j0)/2)**2/j0)
    if flux:
        weights,variance=flux
        I=tuple(area*(sum(weights)-x)/6 for x in weights)
        gamma=area*(sum(x*x for x in weights)+sum(weights)**2)/(12*j0)
        vol=(area*j0,gamma,area*variance/j0)
    return (tags,mat,M,I),vol,ak,ck/ak


def original(cell):
    _,lo,hi,metrics=cell
    return (tuple(map(Q,lo)),tuple(map(Q,hi)),
            [(tuple(map(Q,L)),Q(e),Q(a),Q(b)) for L,e,a,b in metrics])



def radius_allowance():
    # Sharper radial distortion from the geometric audit. The 1.25 used
    # by tip.universal is replaced by 1.14 for mass and 1.15 for energy.
    x=Q(".10")
    width=(Q("1.57")+x)/(Q("1.57")-x)
    assert width<Q("1.14") and width/(1-x*x/2)**2<Q("1.15")
    a,b,z,delta=Q(".007"),Q(".085"),Q("1.016"),Q(".35")
    log=Q("2.5")
    from math import factorial
    assert sum(log**j/factorial(j) for j in range(19))>b/a
    p=Q("1.28")
    I=mirrors.power(a,32)/p
    L=I*(log+1/p-Q(".5")+a*a*log/(b*b-a*a))
    assert Q("1.15")*z*z*Q(".23")**2*(1+1/delta)*L<Q(".001")
    assert Q("1.14")*z*Q(".23")**2*2*(1+delta)*I/(b*b-a*a)<Q(".032")
    return a

def assemble(cert,new,reserve):
    max_radius=radius_allowance()
    tip.universal()
    knots=list(map(Q,cert["knots"]))
    arcs={tuple(key):tuple(map(Q,row)) for key,row in cert["robin"]}
    cells={tuple(key):original(row) for key,row in cert["cells"] if tuple(key) not in new}
    cells.update(new)
    assert set(cells)==set(product(range(3),range(20),range(20)))
    rows=[[],[],[]]
    vols=[[],[],[]]
    budget=Q(1)
    factor=Q()
    for (f,i,j),(lo,hi,metrics) in sorted(cells.items()):
        corners=({(0,0),(0,19),(19,19)},{(19,0),(0,19),(19,19)},{(19,0),(19,19)})
        assert (min(lo)==0)==((i,j) in corners[f])
        if min(lo)==0:
            assert hi[lo.index(0)]<max_radius
        assert sum(t<=Q(".085") for t in lo)<=1
        x,y=(j+1,j) if (i,j) in ((0,19),(19,0)) else (j,j+1)
        u,v,r,s=(i,x),(i+1,x),(i+1,y),(i,y)
        for points,record in zip(((u,v,r),(u,s,r)),metrics,strict=True):
            if len(record)==4 and points[1]==s:
                points=(u,r,s)
            z,vol,a,k=triangle(f,points,record,lo,knots,arcs,reserve)
            rows[f].append(z)
            vols[f].append(vol)
            budget=min(budget,a)
            factor=max(factor,k)
    assert budget>Q(".1") and factor<Q(".001")
    stats=[[sum(t) for t in zip(*v)] for v in vols]
    return rows,stats,budget,factor


def check_control(cert):
    reserve=Q(".00002")
    rows,stats,*_=assemble(cert,{},reserve)
    old,mass=cr.reconstruct(cert,improve=True,reserve=reserve,verbose=False)
    assert old==rows and stats==mass
    print("Control with published enclosures matches all 2400 project matrices exactly.")


def charge(cert,geometry,price,lam,raw,d,f):
    G,W,k=geometry
    j=Q(cert["bridge"]["j"])
    em=Q(cert["bridge"]["eps_mass"])
    if price:
        assert 1/price+((1+j)*mirrors.high_root(W)+j*mirrors.high_root(G))**2/d+G*k/f<1/raw
    return (lam/(1+lam*Q(".001")/(1-f))-d-em)/(1+j)



def reduce_core(exe,rows,lam):
    # Delegate the stiffness and protected integer elimination to the
    # project. Replace the scalar incident pressure weight by its three
    # exact affine integrals where a density approximation was supplied.
    inner=double.inner_labels(rows)
    scalar=[[(tags,H,M,Q(0) if isinstance(I,tuple) else I) for tags,H,M,I in rr] for rr in rows]
    def slot(k):
        if k==1240:
            return 80
        return k if k<80 else k+1
    ret=[]
    for f,matrix in enumerate(double.entries(scalar,lam)):
        for tags,_,_,weights in rows[f]:
            if isinstance(weights,tuple):
                for t,v in zip(tags,weights,strict=True):
                    matrix[double.dof(t,inner),1240]+=v
        lower={double.triangular(slot(i),slot(j)):(x*double.ONE)//1 for (i,j),x in matrix.items()}
        for i in range(1241):
            lower[i,i]=lower.get((i,i),0)-1241
        neg,lo,_,rem=double.run_engine(exe,1241,81,lower)
        assert neg==0 and lo>0
        ret.append(rem)
    print("Positive eliminations at shift",lam,"on all three charts.",flush=True)
    return ret

def gamma(cert,S,E,exe,cache):
    # Only the four primitive comparisons used by directions.md.
    lines=[
        (Q(".52"),Q("1.2"),[3,5,6],Q(".5"),Q(),Q(),Q("1.196")),
        (Q(".52"),Q("1.46"),[0],Q(".5"),Q(".55"),Q(".055"),Q("1.196")),
        (Q(".00002"),Q("2.775"),[1,2,4],Q(".65"),Q(".70"),Q(".102"),Q("2.65")),
        (Q(".00002"),Q("3.45"),[7],Q(".5"),Q(),Q(),Q("3.40")),
    ]
    for reserve,lam,ids,raw,price,d,goal in lines:
        rows,geometry=cache[reserve]
        loss=Q(".5") if price else Q()
        assert charge(cert,geometry,price,lam,raw,d,loss)>goal
        R=reduce_core(exe,rows,lam)
        q=(0,0,0)
        for i in ids:
            bits=double.flips[i]
            A,n,g=double.assemble(R,S,E,q,bits)
            assert g==0 or price
            _,sizes,_=double.reflection(S,E,q,bits)
            for k,b in enumerate(sizes):
                A[n+k,n+k]+=(b*double.ONE*(Q(1,double.PEN)-1/raw))//1
            neg,lo,_,_=double.run_engine(exe,n+g,0,A)
            print("Gamma",bits,"shift",lam,"excess index",neg-g,"least pivot",lo,flush=True)
            assert neg-g==int(sum(bits)==1)


def outer(cert,S,E,exe,checker,cache):
    rows,geometry=cache[Q(".00002")]
    # Uniform right-hand bound lambda - .037 for lambda in [0,.480].
    charge(cert,geometry,Q(".58"),Q(".480"),grid.RAW,Q(".035"),Q(".5"))
    j=Q(cert["bridge"]["j"])
    em=Q(cert["bridge"]["eps_mass"])
    assert Q(".035")+em+Q(".480")**2*Q(".002")+2*j<Q(".037")
    A=[grid.shrink(exe,reduce_core(exe,rows,s)) for s in (Q(),Q(".480"))]
    data=grid.entries3(A,grid.ports(S,E))
    job=grid.engine(checker)
    bad=[]
    try:
        grid.positive_controls(job)
        nodes=sorted(grid.nodes(),key=lambda q:(grid.norm2(q),q))
        assert len(nodes)==129
        least=None
        for i,q in enumerate(nodes):
            count,lo,_=grid.ask(job,grid.matrix(data,q,grid.schedule(q)))
            least=lo if least is None else min(lo,least)
            if count!=8:
                bad.append((q,count))
            if i%32==0:
                print("Outer grid completed",i+1,"of",len(nodes),"failures",len(bad),flush=True)
        assert not bad,bad
        print("All 129 outer nodes passed. Least protected pivot",least)
    finally:
        job.stdin.close()
        assert job.wait()==0


def tests(cert,new,mode):
    S,E=double.geometry(cert)
    cache={}
    j,gd,eg=[Q(cert["bridge"][k]) for k in ("j","G_relative","eps_grad")]
    assert j<Q(".000003")
    for reserve in (Q(".52"),Q(".00002")):
        rows,v,a,k=assemble(cert,new,reserve)
        G,W=double.volumes(S,v)
        print("Reserve",reserve,"budget",mirrors.report(a,True),"ratio",mirrors.report(k),
              "Gamma",mirrors.report(G),"D",mirrors.report(W),flush=True)
        assert 0<G<12 and 0<W<Q('.03')
        assert (reserve-eg)/(1+gd)>(Q(".519") if reserve>Q(".1") else Q())
        cache[reserve]=(rows,(G,W,k))
    if mode=="local":
        return
    tmp=BASE/".scratch"/"rebuild"
    tmp.mkdir(parents=True,exist_ok=True)
    paths=[]
    try:
        for _ in range(2):
            handle,name=tempfile.mkstemp(dir=tmp,prefix="solver-")
            os.close(handle)
            paths.append(Path(name))
        double.build(paths[0])
        if mode!="outer":
            gamma(cert,S,E,paths[0],cache)
        if mode!="gamma":
            grid.build_h(paths[1])
            outer(cert,S,E,*paths,cache)
    finally:
        for path in paths:
            path.unlink(missing_ok=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode",choices=("local","gamma","outer","full"),default="full")
    parser.add_argument("--control",action="store_true")
    parser.add_argument("--flat-only",action="store_true")
    parser.add_argument("--challenge",action="store_true")
    parser.add_argument("--with-speeds",action="store_true")
    parser.add_argument("--surrogate",type=Path)
    parser.add_argument("--bulk",type=Path)
    args=parser.parse_args()
    if args.challenge and (args.with_speeds or args.flat_only):
        parser.error("--challenge requires the reconstruction without stored speeds")
    D=mirrors.inputs(args.surrogate)
    if args.bulk:
        from hashlib import sha256
        import json
        raw=args.bulk.read_bytes()
        assert sha256(raw).hexdigest()==D["pins"]["research_v2/cert/c1_bulk_cert.json"]
        fields=json.loads(raw,parse_float=Q)["faces"]
        assert fields["F1"]["upper"]["d^.36_Hess"]<Q(".149")
        assert fields["F2"]["upper"]["d^.36_Hess"]<Q(".225")
    published=D
    if args.control:
        check_control(D)
    if not (args.with_speeds or args.flat_only):
        import angles
        # Withhold every speed, every metric and 55 redundant Robin ranges.
        # Keeping the table only for separate diagnostics makes accidental
        # dependence on the omitted fields a failing lookup.
        kept=[(key,tuple(row[:2])) for key,row in published["robin"]
              if key[0] in ("12","24","b","2")]
        assert len(kept)==73 and all(len(row)==2 for key,row in kept)
        sparse={key:published[key] for key in ("bridge","knots","patches","oriented_links")}
        sparse["robin"]=kept
        D=angles.velocity_data(sparse)
        import validation
        validation.test_turn(D)
    cells={(2,i,j):value for (i,j),value in mirrors.rebuild(D).items()}
    if not args.flat_only:
        import charts
        cells.update(charts.rebuild(D))
    if args.challenge:
        import validation
        assert not args.flat_only
        validation.consistency(published,D,cells)
    tests(D,cells,args.mode)
