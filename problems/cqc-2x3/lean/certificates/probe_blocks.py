"""Propose short certificates for the near, gain and moving series.

The tree decides the kind of probe, the lengths, the displacement and the
radius. Coefficients below are proposed witnesses. The source equations,
every block of steps and the last Boolean are checked separately by Lean.
"""
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import motion
from motion import O, Z, C, ratio, constant, require, literal, script
import kernel_batch as batch


def step_extra(t,z,r,i,state):
    l,h,p,q,k,right,pw,w=state
    e=ratio(1,2*i+3)
    return (z*l,t*h,(z+t)*p+t*h,(z+t)*q+z*l,
            k+((p+q)*ratio(1,i+2)-C*h)*e,
            r*right,(z+r)*pw+r*right,w+(pw-C*ratio(i+1,1)*right)*e)


def parse(row):
    require(row[0]=="p" and len(row)>=5 and row[2] in {"G","M","N"},"probe")
    kind=row[2]
    require(len(row)=={"G":6,"M":7,"N":5}[kind],kind)
    order=int(row[1])
    a,n=map(int,row[3:5])
    k=int(row[5]) if kind=="M" else n
    b=int(row[-1]) if kind!="N" else 0
    require(0<=a<motion.U and 0<n<=6000 and 0<k<=6000 and 0<order<=6000,"orders")
    require(kind!="G" or 0<=b<=motion.U,"gain ratio")
    return kind,order,a,n,k,b


def forms(ticket):
    kind,order,a,n,k,b=ticket
    if kind=="M":
        return (f"moving {a} {n} {k} ({b})","verdict","probe",
                f"{a} {n} {k} ({b}) F{n} R{k}",f" (j := R{k})",
                f"shifted frame (J.zVar interval) (J.point ({b}))")
    if kind=="G":
        return (f"gain {a} {n} ({b})","gainVerdict","probe_gain",
                f"{a} {n} ({b}) F{n} R{n}",f" (j := R{n})",
                f"square frame.Z*square (J.point ({b}))")
    return (f"near {a} {n}","nearVerdict","probe_near",f"{a} {n} F{n}","","")


def chains(ticket,values):
    kind,order,a,n,k,b=ticket
    s,t,w,r=values
    yield ("F","source","S T W","Forward","forward",n,
           (O,O,O,O,Z,Z,Z,Z,Z,O,O,Z),motion.step_f,(s,t,w))
    if kind=="M":
        yield ("R","displaced","T W R","Reverse","reverse",k,
               (O,O,Z,Z,Z,Z,Z,Z,O,O,Z),motion.step_r,(t,w,r))
    if kind=="G":
        yield ("R","extra","T W R","Extra","extra",n,
               (O,O,O,O,Z,O,O,Z),step_extra,(t,w,r))


def units(ns,base,header,ticket,values,goal,size=64,group=2,packed=False):
    require(type(size) is int and 1<=size<=(256 if packed else 128)
            and type(group) is int and 1<=group<=4,"bounds")
    kind,order,a,n,k,b=ticket
    parts=[]
    counter=1
    for tag,at,args,ty,rule,limit,state,step,inputs in chains(ticket,values):
        start=0
        previous=header
        body=[]
        names=[]
        for i in range(limit):
            state=step(*inputs,i,state)
            end=i+1
            if end-start<size and end<limit:
                continue
            name=f"step{tag}{end}"
            cert=f"step{tag}{start}" if start else "(Eq.refl _)"
            data=tag+str(end)
            ruleproof=(f"CQC.Cover.Grid.Lanes.{ty}.verify" if packed else f"Motion.{ty}.fromKey")
            body.append(f"""noncomputable def {data} : Motion.{ty} :=
  {literal(state)}

theorem {name} : Motion.{at} {args} {end} = {data} :=
  Motion.advance_{rule} (i := {start}) (n := {end-start}) {cert}
    ({ruleproof} (by decide +kernel))""")
            names.append(name)
            start=end
            if len(names)==group or end==limit:
                current=base(counter)
                yield current,script(ns,[previous],"\n\n".join(body),names)
                names=[]
                body=[]
                previous=current
                counter+=1
        require(start==limit and not names,(ns,tag))
        parts.append(previous)
    _,verdict,proof,args,param,displace=forms(ticket)
    first="inputs.1" if displace else "inputs"
    final=f"""theorem computed :
    Motion.{verdict} frame (J.zVar interval) {args} = true := by
  decide +kernel

theorem checked : {goal} := by
  apply also
  refine Motion.{proof} (v := F{n}){param} ?_{" ?_" if displace else ""} computed
  · change Motion.source (square source.X) (square source.Z) (square (J.zVar interval)) {n} = F{n}
    rw [link.1,link.2.1,{first}]
    exact stepF{n}"""
    if displace:
        fun="displaced" if kind=="M" else "extra"
        final+=f"""
  change Motion.{fun} (square source.Z) (square (J.zVar interval))
      ({displace}) {k} = R{k}
  rw [link.2.1, inputs.1, inputs.2]
  exact stepR{k}"""
    yield base(counter),script(ns,parts,final,["computed","checked"])


def shared(i,entry,path,row,index):
    label,record,tree,front=entry
    require(front is None and re.fullmatch("[01]*",path) and 0<=index<100,"path")
    kind,order,a,n,k,b=ticket=parse(row)
    probe,_,_,_,_,displace=forms(ticket)
    s,t,w,r=motion.point(record["box"],path,b)
    if kind=="G":
        r=t*(constant(b)*constant(b))
    prefix=f"ProofDisk{i:04d}Part"
    def base(j):
        require(0<=j<200,"block count")
        return prefix+str(70000+200*index+j)
    ns=motion.NS+f".Cost{i}.Rule{path or 'Root'}"
    goal=f"(Sweep.Contact.inspect {label} archive (Contact.pack proposed)).checked {batch.path(path)}"
    half="(I.sym unit)"+"".join(".firstHalf" if x=="0" else ".lastHalf" for x in path)
    rdef=f"noncomputable def R : J := {r}\n" if displace else ""
    second=f" ∧\n    {displace} = R" if displace else ""
    body=f"""noncomputable def interval : I := {half}
noncomputable def frame : Frame :=
  Sweep.Contact.contactFrame {label} (Contact.pack proposed)

noncomputable def W : J := {w}
{rdef}
theorem ready : source.ready = true := by decide +kernel

theorem inputs : square (J.zVar interval) = W{second} := by decide +kernel

theorem also (ok : Probe.check (.{probe}) frame interval = true) :
    {goal} :=
  Sweep.Contact.attach (p := .{probe}) (f := frame) (i := interval)
    (n := {order}) rfl link.2.2 rfl rfl ready ok"""
    yield base(0),script(ns,[prefix+"50000","ContactPath","GainCheckpoint"],body,["ready","inputs","also"])
    yield from units(ns,base,base(0),ticket,(s,t,w,r),goal)
