"""Equality certificates for a shared contact in a refined tail calculation."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import jet_reference as j
from entry_jets import jet
from record_replay import require

NS="CQC.Cover.Boxes.Recorded.Concrete.Checked"


def state(v):
    *jets,(l,h)=v
    require(len(jets)==7,"seven values")
    return "("+", ".join(map(jet,jets))+f", ⟨{l},{h}⟩)"


def sequence(box,n,cuts):
    x=j.linear(*box[:2],j.coordinate((0,j.UNIT),True))
    z=j.linear(*box[2:],j.coordinate((0,j.UNIT),False))
    return sequence_at(z,x,n,cuts,True)


def sequence_at(X,Y,n,cuts,tight):
    """Original two-argument recurrence at a possibly subdivided contact."""
    s,t=j.raw(X,X),j.raw(Y,Y)
    r=(s+t).enclosure()[1]
    require(0<r<j.UNIT,"contact radius")
    left=right=p=q=j.ONE
    k=d=w=j.ZERO
    power=(j.UNIT,j.UNIT)
    times=set(cuts)
    saved={0:(left,right,p,q,k,d,w,power)}
    mul=j.raw
    const=j.fraction(79,100)
    for i in range(n):
        a=mul(s,left)
        b=mul(t,right)
        m=j.fraction(1,2*i+3)
        k=k+mul(mul(p+q,j.fraction(1,i+2))-mul(const,right),m)
        d=d+mul(q-mul(const,right),m)
        w=w+mul(p-mul(mul(const,j.fraction(i+1,1)),right),m)
        p=mul(s+t,p)+b
        q=mul(s+t,q)+a
        left,right=a,b
        power=j.times((r,r),power)
        if i+1 in times:
            saved[i+1]=(left,right,p,q,k,d,w,power)
    require(set(saved)==times,"cut endpoints")
    e=j.divide(power,(j.UNIT-r,j.UNIT-r))
    if not tight:
        return s,t,saved,tuple(v.attach(0,e[1]) for v in (k,d,w))
    b=j.times(e,j.ratio(2,2*n+3))
    half=j.ratio(1,2)
    triple=(k.attach(0,b[1]),d.attach(0,j.times(e,half)[1]),
            w.attach(0,(b if half[1]<=s.enclosure()[0] else e)[1]))
    return s,t,saved,triple


def module(ns,imports,body,reports):
    head="".join(f"import CQC.{name}\n" for name in imports)
    return head+f"""
noncomputable section
namespace {ns}
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Vertical.Arithmetic.Contact
set_option maxHeartbeats 1600000000
set_option maxRecDepth 131072
set_option synthInstance.maxSize 8192

{body}

end {ns}
"""+''.join(f"#print axioms {ns}.{n}\n" for n in reports)


def row(i,entry,cuts):
    label,plan=entry[:2]
    require(label[1]=="T" and 992<=i<1272 and entry[3] is None,"tail entry")
    tree=entry[2].splitlines()
    require(all(l=="u" or l.startswith("p ") for l in tree),"shared contact required")
    orders=set(int(l.split()[1]) for l in tree if l.startswith("p "))
    require(len(orders)==1,"one truncation order")
    n=orders.pop()
    require(cuts==sorted(set(cuts)) and cuts[0]==0 and cuts[-1]==n and len(cuts)>2,"split")
    s,t,v,result=sequence(plan["box"],n,cuts)
    ns=NS+f".Cost{i}"
    name=f"ProofDisk{i:04d}"
    header=name+"Part50000"
    literal="("+", ".join(map(jet,result))+")"
    body=f"""noncomputable def archive := (directions {i}).back.text
noncomputable def source := Sweep.Contact.seed {label}
noncomputable def S : J := {jet(s)}
noncomputable def T : J := {jet(t)}
noncomputable def proposed : Costs := {literal}

theorem link : square source.X = S ∧ square source.Z = T ∧ Sweep.Contact.amount archive = {n} := by
  decide +kernel

theorem initial : state S T 0 = {state(v[0])} := by rfl

theorem terminal : close S T {n} {state(v[n])} = proposed := by decide +kernel

noncomputable def probes (w : Costs) : Bool :=
  Sweep.Contact.reading {label} archive (pack w)

theorem original : RowChecks.disk directions ({i} : Address) = probes (close S T {n} (state S T {n})) := by
  have id : RowChecks.disk directions ({i} : Address) =
      (Sweep.Refined.readTest {label} true archive && true) := rfl
  rw [id,Bool.and_true,Sweep.Contact.read]
  have key : refined (square source.X) (square source.Z) source.radius
      (Sweep.Contact.amount archive) = pack (close S T {n} (state S T {n})) := by
    unfold Seed.radius
    rw [link.1,link.2.1,link.2.2]
    exact finish rfl
  exact congrArg (Sweep.Contact.reading {label} archive) key"""
    yield header,module(ns,["RowIntervals","ContactCheckpoint"],body,["link","initial","terminal","original"])
    sections=[]
    for index,(lo,hi) in enumerate(zip(cuts,cuts[1:]),1):
        seg=f"pass{lo}to{hi}"
        partial=f"""theorem {seg} : block S T {lo} {state(v[lo])} {hi-lo} =
    {state(v[hi])} := by
  decide +kernel"""
        part=name+"Part"+str(50000+index)
        require(index<40000,index)
        yield part,module(ns,[header],partial,[seg])
        sections.append((part,seg,hi))
    passed=name+"Part99999"
    yield passed,module(ns,[header],"theorem result : probes proposed = true := by decide +kernel",["result"])
    lines=[f"open Cost{i}",f"theorem disk{i} : RowChecks.disk directions ({i} : Address) = true := by"]
    prev="initial"
    for idx,(_,seg,end) in enumerate(sections):
        lines.append(f"  have h{idx} := CQC.Cover.Vertical.Arithmetic.Contact.extend {prev} {seg}")
        prev=f"h{idx}"
    lines.extend([f"  have q := Eq.trans (congrArg (close S T {n}) {prev}) terminal",
                  "  exact Eq.trans original (Eq.trans (congrArg probes q) result)"])
    yield name,module(NS,[a for a,_,_ in sections]+[passed],"\n".join(lines),[f"disk{i}"])
