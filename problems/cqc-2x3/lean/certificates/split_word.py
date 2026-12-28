"""Expose both matrix tests in a one-leaf bounded or unrestricted entry.

The lower- and higher-order matrices can be checked independently. The
last theorem is obtained from both reductions. A second module identifies
the entry, the plan and all eighteen schedules in the original table.
"""
import re

import matrix_replay
import matrix_table
from record_replay import require


def split(label, src):
    """Return four modules in dependency order for the prescribed leaf."""
    k = label[0]
    require(re.fullmatch(r"[BU]\d\d_\d{4}", label), "bounded or unrestricted entry")
    name = label.replace("_", "At")
    scope = "CQC.Cover.Boxes.Enclose.Replay"+label
    require("namespace "+scope in src and ":= (.leaf plan0)" in src, "root leaf")
    require(src.count("def plan") == 1 and src.count("theorem complete") == 1, "single plan")
    setup, body = src.split("theorem complete")
    setup = setup.replace("import CQC.BoundCheck"+k, "import CQC.OutputCheck")
    setup = setup.replace("maxHeartbeats 16000000", "maxHeartbeats 120000000")
    require(body.count("  decide +kernel\n") == 1, "expected a single tree decision")
    if k == "B":
        condition = f"Scaling.allowB r{label} datum = true ∧ Enclose.valid datum.x ∧ Enclose.valid datum.z"
        extra, arg, op, d = "", "", "bounded", 9
    else:
        condition = f"Enclose.common r{label} datum ∧ Enclose.valid datum.z ∧ Enclose.joint datum.x datum.z"
        extra = f"""
    (Output.curveW datum.x datum.z plan0.nw) (Output.curveW datum.z datum.x plan0.nr)
    ⟨Scaling.mixedValue r{label} datum⟩"""
        arg, op, d = " ⟨datum.x⟩", "free", 8
    tag = "Blocks"+name
    out = {}
    out[tag] = setup + f"""def datum := r{label}.leaf I.zeroOne I.zeroOne

def system := Output.prepare{k} (fun i => ⟨datum.p i⟩) ⟨datum.x⟩ ⟨datum.z⟩
    (Output.curveD datum.x plan0.nx) (Output.curveE datum.x plan0.nx)
    (Output.curveD datum.z plan0.nz) (Output.curveE datum.z plan0.nz){extra}
    (fun i j => ⟨Scaling.{op} r{label} datum false i j⟩)
    (fun i j => ⟨Scaling.{op} r{label} datum true i j⟩)

def small : Table (Fin 5) := fun i j => (Output.left{k} system{arg} i j).jet
def large : Table (Fin {d}) := fun i j => (Output.right{k} system i j).jet

theorem combine (a : passes small plan0.low = true) (b : passes large plan0.high = true) :
    tree.verify (fun s u v => run{k} r{label} s (r{label}.leaf u v)) = true := by
  have h : {condition} := by decide +kernel
  change run{k} r{label} plan0 datum = true
  rw [Output.run{k}_eq, Output.run{k}, if_pos h]
  simp only [Output.columns_eq, Output.atom_eq, Output.test{k}, Output.ok,
    Stored.test_eq, Bool.and_eq_true]
  exact ⟨a,b⟩

#print axioms combine

end {scope}
"""
    for suffix, table, order in [("Low", "small", "low"), ("High", "large", "high")]:
        out[tag+suffix] = f"""import CQC.{tag}

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
noncomputable section
namespace {scope}
open CQC.Cover.Grid

theorem passed{suffix} : passes {table} plan0.{order} = true := by
  decide +kernel

#print axioms passed{suffix}

end {scope}
"""
    out["Matrix"+name] = f"""import CQC.{tag}Low
import CQC.{tag}High

noncomputable section
namespace {scope}
open CQC.Cover.Grid Recorded

""" + "theorem complete" + body.replace("  decide +kernel\n", "  exact combine passedLow passedHigh\n")
    return out


def address(lab, i, data):
    a, b, kind = {"B": (5, 9, "bounded"), "U": (5, 8, "unrestricted")}[lab[0]]
    low, high = map(matrix_table.word, data['tree'])
    terms = ",".join(map(str, data['terms']))
    mod = "Matrix"+lab.replace("_", "At")
    scope = "CQC.Cover.Boxes.Enclose.Words.At"+lab
    return f"""import CQC.VisitOrder
import CQC.MatrixTable
import CQC.WordPlan
import CQC.{mod}

/-! Verify the input word, the two decoded pivot tables and the actual
entry index before using the calculation on the named rectangle. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
noncomputable section
namespace {scope}
open CQC.Cover.Boxes.Recorded

def address : Fin 1753 := {i}
def lowWord : ℕ := {low}
def highWord : ℕ := {high}
def packed : Input := ⟨{terms},.leaf lowWord highWord⟩

theorem record_eq : Index.entry address = r{lab} := rfl

theorem input_eq : Archive.input address = packed := rfl

theorem low_eq : pivots {a} lowWord = Replay{lab}.plan0.low := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem high_eq : pivots {b} highWord = Replay{lab}.plan0.high := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem decode_eq : decode .{kind} packed = .{kind} Replay{lab}.tree := by
  simp only [decode,packed,cuts,low_eq,high_eq]
  rfl

theorem success : test (Index.entry address) (Archive.input address) = true := by
  rw [record_eq,input_eq,test,show r{lab}.kind = .{kind} from rfl,
      decode_eq,check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,Replay{lab}.complete⟩

end {scope}
#print axioms {scope}.record_eq
#print axioms {scope}.input_eq
#print axioms {scope}.low_eq
#print axioms {scope}.high_eq
#print axioms {scope}.decode_eq
#print axioms {scope}.success
"""


def twin(lab):
    ns = "CQC.Cover.Boxes.Recorded.Twin"+lab
    return f"""import CQC.Address{lab.replace('_','At')}
import CQC.AtDisk{lab}

namespace {ns}
open Enclose.Words.At{lab}

/-- Both equalities used in the expanded form of the finite test. -/
theorem success :
    Enclose.Words.test (Index.entry address) (Enclose.Words.Archive.input address) = true ∧
      (Sweep.Ordered.pair address).run (Index.entry address) = true :=
  ⟨Enclose.Words.At{lab}.success,Sweep.At{lab}.success⟩

end {ns}
#print axioms {ns}.success
"""


def modules(rows, index, label):
    require(type(index) is int and 0 <= index < len(rows) == 1753, "address")
    require(re.fullmatch(r"[BU]\d\d_\d{4}", label), "entry label")
    name, data = rows[index]
    require(name == "r"+label, "record at this address")
    require(data["leaves"] == 1 and len(data["tree"]) == 2, "requires a single matrix leaf")
    src = matrix_replay.render(name, data, data["terms"])
    out = split(label, src)
    out["Address"+label.replace("_", "At")] = address(label, index, data)
    out["Twin"+label] = twin(label)
    return out
