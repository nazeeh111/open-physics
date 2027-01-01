"""Split the actual W recurrence in a single-leaf tail matrix test.

The Python arithmetic only proposes checkpoint values. Each transition
has to be proved by kernel reduction, including the interval for the
tail. The final theorem refers to the original MatrixExecution.run.
"""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import jet_reference as j
from entry_jets import jet
from record_replay import require

NS="CQC.Cover.Boxes.Recorded.Concrete.Checked"


def state(p):
    a,b,c,(l,h)=p
    return f"({jet(a)}, {jet(b)}, {jet(c)}, ⟨{l},{h}⟩)"


def sequence(box,n,cuts,X=(0,j.UNIT),Z=(0,j.UNIT)):
    x=j.linear(*box[:2],j.coordinate(X,True))
    z=j.linear(*box[2:],j.coordinate(Z,False))
    s,t=j.raw(z,z),j.raw(x,x)
    r=(s+t).enclosure()[1]
    require(0<r<j.UNIT,"tail radius")
    a=b=j.ONE
    c=j.ZERO
    iv=(j.UNIT,j.UNIT)
    saved={0:(a,b,c,iv)}
    times=set(cuts)
    for i in range(n):
        delta=b-j.raw(a,j.fraction(79*(i+1),100))
        c=c+j.raw(delta,j.fraction(1,2*i+3))
        a=j.raw(a,t)
        b=j.raw(s+t,b)+a
        iv=j.times(iv,(r,r))
        if i+1 in times:
            saved[i+1]=(a,b,c,iv)
    require(set(saved)==times,"cut endpoints")
    result=c.attach(0,j.divide(iv,(j.UNIT-r,j.UNIT-r))[1])
    require(result.data==j.mixed(z,x,n).data,"series endpoint")
    return s,t,saved,result


def module(ns,imports,body,reports):
    head="".join(f"import CQC.{name}\n" for name in imports)
    return head+f"""
noncomputable section
namespace {ns}
open CQC.Cover.Grid CQC.Cover.Grid.Series.Checkpoint
set_option maxHeartbeats 1600000000
set_option maxRecDepth 131072

{body}

end {ns}
"""+''.join(f"#print axioms {ns}.{n}\n" for n in reports)


def row(i,entry,cuts):
    label,plan=entry[:2]
    require(label[1]=="T" and 992<=i<1272 and plan["leaves"]==1,"single tail record")
    n=plan["terms"][3]
    require(cuts==sorted(set(cuts)) and cuts[0]==0 and cuts[-1]==n and len(cuts)>2,"split")
    s,t,v,result=sequence(plan["box"],n,cuts)
    ns=NS+f".Series{i}"
    name=f"ProofMatrix{i:04d}"
    header=name+"Part50000"
    body=f"""noncomputable def datum := {label}.leaf I.zeroOne I.zeroOne
noncomputable def S : J := {jet(s)}
noncomputable def T : J := {jet(t)}
noncomputable def proposed : J := {jet(result)}

noncomputable def plan : Enclose.Steps 4 6 :=
  let w := Enclose.Words.Archive.input {i}
  let alt : Enclose.Steps 4 6 := ⟨0,0,0,0,fun _ _ => [],fun _ _ => []⟩
  Cuts.casesOn (motive := fun _ => Enclose.Steps 4 6)
    (Enclose.Words.cuts 4 6 w w.tree) id (fun _ _ => alt) (fun _ _ => alt)

theorem link : datum.z * datum.z = S ∧ datum.x * datum.x = T ∧ plan.nr = {n} := by
  decide +kernel

theorem initial : state S T 0 = {state(v[0])} := by decide +kernel

theorem terminal : close S T {state(v[n])} = proposed := by decide +kernel

noncomputable def plugged (e : Entry) (p : Enclose.Steps 4 6) (L : Leaf) (w : J) : Bool :=
  if Enclose.common e L then
    Output.testT (Output.prepareT (Output.columns L.p (Output.values e.kind.width L.p)) ⟨L.x⟩ ⟨L.z⟩
      (Output.curveD L.x p.nx) (Output.curveE L.x p.nx) ⟨w⟩
      ⟨Scaling.mixedValue e L⟩ (Stored.read (Output.atom (Scaling.free e L false)))
      (Stored.read (Output.atom (Scaling.free e L true)))) p.low p.high
  else false

theorem substitute (e : Entry) (p : Enclose.Steps 4 6) (L : Leaf)
    (s t : J) (n : ℕ) (h : L.z*L.z=s ∧ L.x*L.x=t ∧ p.nr=n) :
    Output.runT e p L = plugged e p L (Series.wJet s t n) := by
  unfold Output.runT Output.curveW plugged
  rw [h.1,h.2.1,h.2.2]

theorem original : MatrixExecution.run ({i} : Address) =
    plugged {label} plan datum (Series.wJet S T {n}) :=
  Eq.trans (single_tail {i} {label} plan datum rfl rfl rfl rfl)
    (substitute {label} plan datum S T {n} link)"""
    yield header,module(ns,["SingleTail","SeriesCheckpoint"],body,["link","initial","terminal","substitute","original"])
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
    yield passed,module(ns,[header],f"theorem matrix : plugged {label} plan datum proposed = true := by decide +kernel",["matrix"])
    lines=[f"open Series{i}",f"theorem matrix{i} : MatrixExecution.run ({i} : Address) = true := by"]
    prev="initial"
    for idx,(_,seg,end) in enumerate(sections):
        lines.append(f"  have h{idx} := CQC.Cover.Grid.Series.Checkpoint.extend {prev} {seg}")
        prev=f"h{idx}"
    lines.extend([f"  have q := Eq.trans (CQC.Cover.Grid.Series.Checkpoint.finish {prev}) terminal", f"  exact Eq.trans original (Eq.trans (congrArg (plugged {label} plan datum) q) matrix)"])
    yield name,module(NS,[a for a,_,_ in sections]+[passed],"\n".join(lines),[f"matrix{i}"])
