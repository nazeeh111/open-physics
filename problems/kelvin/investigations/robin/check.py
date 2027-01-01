#!/usr/bin/env python3
"""Verify signed Robin intervals with exact samples and arclength interpolation."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
from subprocess import run
from contextlib import contextmanager
from tempfile import mkstemp
from os import close
from io import StringIO
import json
import math
import modes

if not __debug__:
    raise RuntimeError("assertions required")

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]
SCRATCH=BASE/".scratch"/"robin"
REF=BASE/"references"
RAW="s20v2_a15_rect48_y3reg_surrogate.json"
LTPS="s20v2_a15_rect48_y3reg_ltps.json"
PINS={
    RAW:"939d10af763d04fef49ff9c1b53ee2f033e8602c091069dff6e02dd1dc6375b4",
    LTPS:"125e3d00f9d538130d64cc82c8c6e0a91c853b086877540d34088dddf31aa2ee",
    "goal_b_coercivity_cert.json":"1a70abe424ed1fc6c62d67a3ddcd033a5ab9e1552e4cf2f7859cec071e2584bc",
}
SPEC=[
    "b4243541c237fb3feb1406d8d19e1014daba36c6be4aa20ab0aa84a63ed96e00",
    "dcc61756657e50f19eb2ec4e1f145fb454c786c115269039e468672249fbf1b2",
]

@contextmanager
def executable():
    SCRATCH.mkdir(parents=True,exist_ok=True)
    fd,name=mkstemp(prefix="verify-",dir=SCRATCH)
    path=Path(name)
    try:
        close(fd)
        yield path
    finally:
        path.unlink(missing_ok=True)

def pinned(path):
    data=path.read_bytes()
    assert sha256(data).hexdigest()==PINS[path.name]
    return json.loads(data)

def dy(x,pad=0):
    a=F(x)*(1<<80)
    return f"{math.floor(a)-pad} {math.ceil(a)+pad}"

def spec(f):
    # Recover the source's exact binary64 constants and mode ordering.
    n=48
    um,ur,vr,cp=((-0.056,0.39,0.415,.45),(.354,.356,.335,.88))[f]
    bulk=[(k-j,j) for k in range(n+1) for j in range(f,k+1,2)]
    off,cnt,ring=[],[],[]
    for i in range(3):
        for a,b in zip([13,14,15],[17,21,25] if i else [11,13,16]):
            off.append(len(ring))
            r=sorted(((k,l) for k in range(a+1) for l in range(b+1) if k*b+l*a<=a*b),
                     key=lambda z:(sum(z),z))
            ring.extend(r)
            cnt.append(len(r))
    xi=-8.517193191416238
    dx=1.927941727443246
    knots=[F(xi)+F(dx)*F(t,4) for t in (0,2,3,5,7,9,10,12)]
    def low(x):
        v=float(x)
        return math.nextafter(v,-math.inf) if v>x else v
    kl=set()
    for k in knots:
        l=low(k)
        if l==k:kl.add(l)
        else:kl.update([math.nextafter(l,-math.inf),math.nextafter(-low(-k),math.inf)])
    bi,bj=map(list,zip(*bulk))
    ra,rb=map(list,zip(*ring))
    s=dict(face_id=f,n_rings=3,xi0=xi,dxi=dx,delta=dx/4,gamma_scale=2.75,r_pow=8,
        u_mid=um,u_rad=ur,v_rad=vr,n_bulk=len(bulk),bulk_i=bi,bulk_j=bj,c0_param=cp,
        rot_c=([1.,.40574731497870625,-.7790841867789704],
               [1.,-.2842304455271693,.8185006443936125])[f],
        rot_s=([-0.,.9139852933103303,.6269193169068491],
               [-0.,.9587559928550261,.5745056093087701])[f],
        th_half=[1.,1.08,1.08],ring_off=off,ring_cnt=cnt,ring_a=ra,ring_b=rb,
        n_ring_terms=len(ring),n_total=len(ring)+len(bulk),knots_xi=sorted(kl),
        raw_knots_f=sorted({-low(-x) for x in knots}),
        bulk_a_lo_f=low(knots[6]) if low(knots[6])<knots[6] else math.nextafter(low(knots[6]),-math.inf))
    digest=sha256(json.dumps(s,sort_keys=True).encode()).hexdigest()
    assert digest==SPEC[f],(f,digest,xi,dx,kl,s["rot_c"],s["rot_s"])
    return s,knots,[bulk,*[ring[i:i+j] for i,j in zip(off,cnt)]]

def stream(surrogate,ltps):
    data,raw=pinned(surrogate),pinned(ltps)
    cert=pinned(BASE/"references"/"goal_b_coercivity_cert.json")
    j=list(map(modes.dyadic,data["jet_qd4_hex"]))
    pi,alpha,t=modes.exact_modes(raw,j)
    output=StringIO()
    def out(*args):
        print(*args,file=output)
    for z in (pi,alpha,t):out(dy(z,1))
    for z in j[:5]:out(dy(z))
    for name,index in modes.SITES:
        records=raw[name][index]
        out(len(records))
        for a,b,p,q,c,d,k,*v in records:
            out(a,b,p,q,c,d,k,dy(modes.dyadic(v),int(a+t*b<F("2.75"))))
    for f in range(2):
        s,knots,rows=spec(f)
        for x in ("u_mid","u_rad","v_rad","c0_param"):out(dy(s[x]))
        for i in range(3):
            for k in ("rot_c","rot_s","th_half"):out(dy(s[k][i]))
        for k in knots:out(dy(k))
        co=list(map(modes.dyadic,data[f"c{1+f}_lin_qd4_hex"]))
        assert len(co)==sum(map(len,rows))
        k=0
        for row in rows:
            out(len(row))
            for a,b in row:
                out(a,b,dy(co[k]))
                k+=1
    knots=list(map(F,cert["knots"]))
    assert len(knots)==21 and all(k+l==1 for k,l in zip(knots,reversed(knots)))
    assert knots[0]==0 and knots[1]==F(".006")
    for k in knots:out(dy(k))
    targets={(n,j):tuple(map(F,row)) for (n,j),row in cert["robin"]}
    assert len(targets)==128
    for name in ("12","24","b","2","a","flat12","flat24"):
        for i in range(0 if name in ("12","flat12") else 1,19):
            x,y,z,w=targets[name,i]
            assert all((v*(1<<80)).denominator==1 for v in (x,y,z,w))
            out(dy(x),dy(y),dy(z),dy(w))
    return output.getvalue()

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--surrogate",type=Path,default=REF/RAW)
    p.add_argument("--ltps",type=Path,default=REF/LTPS)
    p.add_argument("--family",choices=["12","24","48"])
    p.add_argument("--all",action="store_true")
    p.add_argument("--speeds",action="store_true")
    p.add_argument("--debug",action="store_true")
    args=p.parse_args()
    payload=stream(args.surrogate,args.ltps)
    with executable() as exe:
        run(["c++","-std=c++17","-O2","-Wall","-Wextra",str(HERE/"robin.cpp"),"-o",str(exe)],check=True)
        run([str(exe),args.family or "0",str(int(args.all)),str(int(args.speeds)),str(int(args.debug))],
            input=payload,check=True,text=True)

if __name__=="__main__":
    main()
