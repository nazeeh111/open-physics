"""Certificates of the W recurrence on every leaf of a cut tail plan.

The proposed intervals are rational normalizations of the original
rectangle coordinates. Lean checks each path by definitional equality.
The final step joins the same children inside a single original matrix.
"""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import cut_jets
from entry_jets import jet
import jet_reference as j
from series_matrix import module,state,sequence,NS
from record_replay import require


def emit(i,entry,ends):
    label,plan=entry[:2]
    require(992<=i<1272 and label[1]=="T" and 1<plan["leaves"]<=32,i)
    n=plan["terms"][3]
    require(ends[0]==0 and ends[-1]==n and ends==sorted(set(ends)) and 2<len(ends)<980,"split")
    root=f"ProofMatrix{i:04d}"
    w=f"(Enclose.Words.Archive.input {i})"
    node=f"(Fragments.matrix {label} {w})"
    unit=(0,j.UNIT)
    passed={}
    imports=[]
    for index,(bits,a,b,X,Z,_) in enumerate(cut_jets.leaves(plan["tree"],unit,unit)):
        require(bits and bits not in passed and len(bits)<43,(i,bits))
        term=cut_jets.path(bits)
        folder=f"Tail{i}Cell{index}"
        ns=NS+"."+folder
        base=200000+index*1000
        header=root+"Part"+str(base)
        s,t,steps,res=sequence(plan["box"],n,ends,X,Z)
        code=f"""noncomputable def datum := {label}.leaf {a} {b}
noncomputable def plan := TailPlan.select {w} {term}
noncomputable def S : J := {jet(s)}
noncomputable def T : J := {jet(t)}
noncomputable def proposed : J := {jet(res)}

theorem node : {node}.atPath {term} =
    Fragments.Test.single (Output.runT {label} plan datum) := by rfl

theorem link : datum.z*datum.z = S ∧ datum.x*datum.x = T ∧ plan.nr = {n} := by
  decide +kernel

theorem initial : state S T 0 = {state(steps[0])} := by decide +kernel

theorem terminal : close S T {state(steps[n])} = proposed := by decide +kernel"""
        yield header,module(ns,["TailPlan"],code,["node","link","initial","terminal"])
        need=[]
        lines=[f"theorem checked : {node}.checked {term} := by"]
        prev="initial"
        for j0,(lo,hi) in enumerate(zip(ends,ends[1:]),1):
            part=root+"Part"+str(base+j0)
            need.append(part)
            name=f"pass{lo}to{hi}"
            code=f"""theorem {name} : block S T {lo} {state(steps[lo])} {hi-lo} =
    {state(steps[hi])} := by decide +kernel"""
            yield part,module(ns,[header],code,[name])
            lines.append(f"  have h{j0} := CQC.Cover.Grid.Series.Checkpoint.extend {prev} {name}")
            prev=f"h{j0}"
        test=root+"Part"+str(base+998)
        code=f"theorem matrix : TailPlan.plugged {label} plan datum proposed = true := by decide +kernel"
        yield test,module(ns,[header],code,["matrix"])
        lines.extend([f"  have q := Eq.trans (CQC.Cover.Grid.Series.Checkpoint.finish {prev}) terminal",
                      "  exact TailPlan.at_node node link q matrix"])
        final=root+"Part"+str(base+999)
        yield final,module(ns,need+[test],"\n".join(lines),["checked"])
        passed[bits]=folder+".checked"
        imports.append(final)
    require(len(passed)==plan["leaves"],i)

    def join(t,bits):
        if len(t)==2:
            return passed[bits]
        return (f"(Fragments.Test.join {node} {cut_jets.path(bits)} "+
                join(t[1],bits+"0")+" "+join(t[2],bits+"1")+")")

    body=f"""theorem matrix{i} : MatrixExecution.run ({i} : Address) = true :=
  TailPlan.finish ({i} : Address) {label} rfl {join(plan["tree"],"")}"""
    yield root,module(NS,imports,body,[f"matrix{i}"])
