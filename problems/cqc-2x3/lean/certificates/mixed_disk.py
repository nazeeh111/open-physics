"""Verify parsed trees with cuts in all three variables.

For a fixed direction, two paths can share a price only if the exact same
intervals and truncation length occur on both. A price is an equality of
the original contact costs. Each leaf and each binary join remains a Lean
theorem, including the test that an absent second direction is legal.
"""
from pathlib import Path
from collections import defaultdict
import re
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from record_replay import require
import kernel_batch as k
import disk_frontier
import typed_disk as disk
import typed_frontier as typed
import series_contact as prices
import jet_reference as j
import probe_blocks as blocks
import motion

NS=prices.NS
def addresses(tag):
    cfg=json.loads((HERE/"batches"/(tag+".json")).read_bytes())
    require(all(cfg["only"][str(i)]=="D" for i in cfg["addresses"]),tag)
    return frozenset(cfg["addresses"])


# These blocks run two independent addresses per host. Shorter reductions
# bound peak memory and retain all original terms and path arguments.
COMPACT=addresses("medorder")|addresses("higher")
CLUSTERS=addresses("cluster")
COALESCED=addresses("prices")|addresses("quarter")|addresses("taillower")|addresses("siblings")|addresses("tailmiddle")|addresses("quarterb")|addresses("taillarge")|addresses("quarterc")|CLUSTERS
PACKED=addresses("packed")|COALESCED
MIXED=frozenset([997,1191])|addresses("loworder")|COMPACT|PACKED


def intervals(text,prefix):
    stream=iter(text.splitlines())
    def visit(bits,xx,zz,uu):
        tokens=next(stream,None)
        require(tokens is not None and len(bits)<81,bits)
        if tokens.startswith("p "):
            t=tokens.split()
            disk.ticket(t)
            yield bits,xx,zz,uu,t
            return
        require(tokens in ("x","z","u"),tokens)
        for b in "01":
            yield from visit(bits+b,xx+(b if tokens=="x" else ""),
                             zz+(b if tokens=="z" else ""),uu+(b if tokens=="u" else ""))
    yield from visit(prefix,"","","")
    require(next(stream,None) is None,"surplus split data")


def interval(bits,symmetric=False):
    require(re.fullmatch("[01]*",bits) and len(bits)<=43,bits)
    lo,hi=(-j.UNIT if symmetric else 0),j.UNIT
    term="(I.sym unit)" if symmetric else "I.zeroOne"
    for t in bits:
        mid=(lo+hi)//2
        if t=="0":
            hi=mid
            term+=".firstHalf"
        else:
            lo=mid
            term+=".lastHalf"
    return term,(lo,hi)


def lift(a):
    c,x,y,xx,xy,yy,l,h=a.data
    return motion.Jet((c,x,y,0,xx,xy,yy,0,0,0),l,h)


def evaluate(box,key,span=170):
    rev,tight,xx,zz,n=key
    a,u=interval(xx)
    b,v=interval(zz)
    x=j.linear(*box[:2],j.coordinate(u,True))
    z=j.linear(*box[2:],j.coordinate(v,False))
    X,Y=(z,x) if rev else (x,z)
    cuts=[*range(0,n,span),n]
    S,T,states,proposed=prices.sequence_at(X,Y,n,cuts,tight)
    require(lift(S).same(lift(X)*lift(X)) and lift(T).same(lift(Y)*lift(Y)),key)
    return a,b,lift(X),lift(S),lift(T),cuts,states,proposed


def text(ns,deps,body,names):
    return motion.script(ns,deps,"open Fragments.Parsed\n"+body,names)


def group(i,label,seq,key,data,parsed):
    rev,tight,xx,zz,n=key
    a,b,x,s,t,cuts,states,proposed=data
    ns=NS+f".Tile{i}C{seq}"
    def part(z):
        require(0<=z<100,z)
        return f"ProofDisk{i:04d}Part{100000+100*seq+z}"
    def price(z):
        return f"state{z}"
    mode=str(tight).lower()
    desired="("+", ".join(map(prices.jet,proposed))+")"
    source=f"Visit.seedAt {label} {str(rev).lower()} {a} {b}"
    header=f"""noncomputable def source := {source}
noncomputable def S : J := {s}
noncomputable def T : J := {t}
noncomputable def proposed : Contact.Costs := {desired}
noncomputable def frame := Visit.assemble source (Contact.pack proposed)

theorem link : square source.X = S ∧ square source.Z = T ∧ True := by decide +kernel

theorem ready : source.ready = true := by decide +kernel

theorem state0 : Contact.state S T 0 = {prices.state(states[0])} := by rfl
"""
    proof="CQC.Cover.Grid.Lanes.Cost.verify (by decide +kernel)" if i in COALESCED else "by decide +kernel"
    inputs=[parsed,"Visit"]+(["LaneCost"] if i in COALESCED else [])
    yield part(0),text(ns,inputs,header,["link","ready","state0"])
    previous=part(0)
    for k0,(lo,hi) in enumerate(zip(cuts,cuts[1:]),1):
        conclusion=f"""theorem {price(hi)} : Contact.state S T {hi} = {prices.state(states[hi])} :=
  Contact.extend (i := {lo}) (n := {hi-lo}) {price(lo)} ({proof})
"""
        names=[price(hi)]
        if hi==n:
            conclusion+=f"""
theorem terminal :
    Visit.terminal {mode} S T {n} {prices.state(states[n])} = proposed := by
  decide +kernel

theorem cost : Visit.costsAt source {mode} {n} = Contact.pack proposed :=
  Visit.price ⟨link.1,link.2.1⟩ {price(n)} terminal
"""
            names+=["terminal","cost"]
        yield part(k0),text(ns,[previous],conclusion,names)
        previous=part(k0)


def leaf(i,label,seq,key,data,price,idx,bits,uu,tokens):
    rev,tight,xx,zz,order=key
    a,b,x,s,t,*_=data
    intervalTerm,(lo,hi)=interval(uu,True)
    node=f"(Parsed.tests {label} Parsed.value{i})"
    goal=f"{node}.checked {k.path(bits)}"
    ns=NS+f".Tile{i}C{seq}.Leaf{idx}"
    def part(z):
        require(0<=z<200,z)
        return f"ProofDisk{i:04d}Part{1000000+200*idx+z}"
    tag=disk.ticket(tokens)
    rule=tag.split(",",1)[1][:-1]
    path=f"""noncomputable def interval : I := {intervalTerm}

theorem found : ∀ q, (Visit.tree {label} value{i} q).atPath {k.path(bits)} =
    .single (q {str(rev).lower()} {str(tight).lower()} {tag} {a} {b} interval) :=
  fun _ => rfl
"""
    require(int(tokens[1])==order,idx)
    limit=28 if i in COALESCED else 41 if i in PACKED else 96 if i in COMPACT else 155
    big=tokens[2] in {"M","N","G"} and max(int(tokens[4]),int(tokens[5]) if tokens[2]=="M" else 0)>limit
    if not big:
        body=path+f"""
theorem computed : CQC.Cover.Vertical.Horizontal.Fast.check {rule} frame interval = true :=
  by decide +kernel

theorem checked : {goal} :=
  Visit.use_leaf found ready cost computed
"""
        yield part(0),text(ns,[price],body,["found","computed","checked"])
        return
    ticket=blocks.parse(tokens)
    kind,_,radius,n,k2,shift=ticket
    _,_,_,_,_,displace=blocks.forms(ticket)
    u=motion.axis(lo,hi,3)
    w=u*u
    bjet=motion.constant(shift)
    z=motion.O+bjet*(u-x) if kind=="M" else bjet
    r=t*(z*z)
    rdef=f"noncomputable def R : J := {r}\n" if displace else ""
    second=f" ∧\n    {displace} = R" if displace else ""
    body=path+f"""
noncomputable def W : J := {w}
{rdef}
theorem inputs : square (J.zVar interval) = W{second} := by decide +kernel

theorem also (ok : Probe.check {rule} frame interval = true) :
    {goal} :=
  Visit.use_original found ready cost ok
"""
    if i in PACKED:
        yield part(0),text(ns,[price,"LaneMotion"],body,["found","inputs","also"])
        yield from blocks.units(ns,part,part(0),ticket,(s,t,w,r),goal,
                                size=240,group=1,packed=True)
    else:
        yield part(0),text(ns,[price,"GainCheckpoint"],body,["found","inputs","also"])
        yield from blocks.units(ns,part,part(0),ticket,(s,t,w,r),goal)


def generate(i,entry):
    if i in COALESCED:
        from compact_disk import compact
        yield from compact(i,individual(i,entry),limit=42 if i in CLUSTERS else 14)
    else:
        yield from individual(i,entry)


def individual(i,entry):
    label,record,back,front=entry
    tag,ds=typed.decoded()[i]
    require(label=="r"+tag and ds[1][1]==back and (ds[0][1] if 0 in ds else None)==front,i)
    require(0<=i<1272 and (i<992)==(front is not None),"row kind")
    name=f"ProofDisk{i:04d}"
    parsed=name+"Part40000"
    if max(map(k.cells,(back,front)))>(56 if i in COMPACT or i in PACKED else 160):
        from chunk_reader import units
        yield from units(i,ds)
    else:
        yield parsed,disk.source(i,ds)
    groups=defaultdict(list)
    seen=set()
    need={path[1:]:row for path,row in disk_frontier.tickets(entry).items() if row is not None}
    for rev,(tight,source) in sorted(ds.items(),reverse=True):
        for path,xx,zz,uu,row in intervals(source,str(1-rev)):
            require(path not in seen and need[path]==row,path)
            seen.add(path)
            groups[bool(rev),tight,xx,zz,int(row[1])].append((path,uu,row))
    require(seen==set(need) and len(groups)<9000,i)
    checked={}
    deps=[]
    for seq,(key,items) in enumerate(groups.items()):
        data=evaluate(record["box"],key,336 if i in COALESCED else 170)
        for price,src in group(i,label,seq,key,data,parsed):
            yield price,src
        for path,uu,row in items:
            idx=len(checked)
            for unit,code in leaf(i,label,seq,key,data,price,idx,path,uu,row):
                yield unit,code
            checked[path]=f"Tile{i}C{seq}.Leaf{idx}.checked"
            deps.append(unit)
    node=f"(tests {label} value{i})"
    parents=[]
    if front is None:
        parents.append(f"private theorem absent : {node}.checked [true] := by\n"
                       "  unfold Test.checked\n  decide +kernel\n")
        checked["1"]="absent"
    def join(bits):
        if bits in checked:
            return checked[bits]
        require(len(bits)<81,bits)
        a,b=(join(bits+j) for j in "01")
        here=f"step{i}at{bits or 'Root'}"
        parents.append(f"private theorem {here} : {node}.checked {k.path(bits)} :=\n"
                       f"  Test.join {node} {k.path(bits)} {a} {b}\n")
        return here
    result=join("")
    require(len(parents)==len(seen)-1+(2 if front is None else 0),(len(parents),len(seen)))
    body="\n".join(parents)+f"""
theorem disk{i} : RowChecks.disk directions ({i} : Address) = true :=
  Parsed.complete reading{i} {result}
"""
    yield name,text(NS,deps,body,[f"disk{i}"])
