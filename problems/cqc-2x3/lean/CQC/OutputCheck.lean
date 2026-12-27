import CQC.OutputAssembly
import CQC.WordPlan

/-! An executable integer test with the same result as the uniform
matrix test. The transfer is proved for arbitrary entries, orders,
series lengths and subdivisions. Running the program and proving a
particular Boolean equality in the kernel are separate operations. -/
namespace CQC.Cover.Boxes.Output
open CQC.Cover.Grid Recorded

def values (n : ℕ) (p : ℕ → J) : Vector Scalar n :=
  Stored.tabulate (fun i => Scalar.mk (p i.val))

def columns {n : ℕ} (p : ℕ → J) (saved : Vector Scalar n) (i : ℕ) : Scalar :=
  if h : i < n then saved[i] else ⟨p i⟩

theorem columns_eq (n : ℕ) (p : ℕ → J) :
    columns p (values n p) = fun i => Scalar.mk (p i) := by
  funext i
  by_cases h : i < n <;> simp [columns,values,Stored.tabulate,h]

def atom (A : Table (Fin 7)) : Vector (Vector Scalar 7) 7 :=
  Stored.store fun i j => Scalar.mk (A i j)

theorem atom_eq (A : Table (Fin 7)) :
    Stored.read (atom A) = fun i j => Scalar.mk (A i j) :=
  Stored.store_eq _

def curveD (a : J) (n : ℕ) : Scalar := ⟨Series.dJet a n⟩
def curveE (a : J) (n : ℕ) : Scalar := ⟨Series.eJet a n⟩
def curveW (a b : J) (n : ℕ) : Scalar := ⟨Series.wJet (a*a) (b*b) n⟩

def runB (r : Entry) (s : Enclose.Steps 5 9) (L : Leaf) : Bool :=
  if Scaling.allowB r L = true ∧ Enclose.valid L.x ∧ Enclose.valid L.z then
    testB (prepareB (columns L.p (values r.kind.width L.p)) ⟨L.x⟩ ⟨L.z⟩
      (curveD L.x s.nx) (curveE L.x s.nx) (curveD L.z s.nz) (curveE L.z s.nz)
      (Stored.read (atom (Scaling.bounded r L false))) (Stored.read (atom (Scaling.bounded r L true)))) s.low s.high
  else false

def runT (r : Entry) (s : Enclose.Steps 4 6) (L : Leaf) : Bool :=
  if Enclose.common r L then
    testT (prepareT (columns L.p (values r.kind.width L.p)) ⟨L.x⟩ ⟨L.z⟩
      (curveD L.x s.nx) (curveE L.x s.nx) (curveW L.z L.x s.nr)
      ⟨Scaling.mixedValue r L⟩ (Stored.read (atom (Scaling.free r L false)))
      (Stored.read (atom (Scaling.free r L true)))) s.low s.high
  else false

def runU (r : Entry) (s : Enclose.Steps 5 8) (L : Leaf) : Bool :=
  if Enclose.common r L ∧ Enclose.valid L.z ∧ Enclose.joint L.x L.z then
    testU (prepareU (columns L.p (values r.kind.width L.p)) ⟨L.x⟩ ⟨L.z⟩
      (curveD L.x s.nx) (curveE L.x s.nx) (curveD L.z s.nz) (curveE L.z s.nz)
      (curveW L.x L.z s.nw) (curveW L.z L.x s.nr) ⟨Scaling.mixedValue r L⟩
      (Stored.read (atom (Scaling.free r L false))) (Stored.read (atom (Scaling.free r L true)))) ⟨L.x⟩ s.low s.high
  else false

theorem runB_eq (r : Entry) (s : Enclose.Steps 5 9) (L : Leaf) :
    Enclose.runB r s L = runB r s L := by
  by_cases h : Scaling.allowB r L = true ∧ Enclose.valid L.x ∧ Enclose.valid L.z
  · simp only [Enclose.runB,runB,dif_pos h,if_pos h,testB_eq,prepareB_eq,columns_eq,atom_eq]
    rfl
  simp only [Enclose.runB,runB,dif_neg h,if_neg h]

theorem runT_eq (r : Entry) (s : Enclose.Steps 4 6) (L : Leaf) :
    Enclose.runT r s L = runT r s L := by
  by_cases h : Enclose.common r L
  · simp only [Enclose.runT,runT,dif_pos h,if_pos h,testT_eq,prepareT_eq,columns_eq,atom_eq]
    rfl
  simp only [Enclose.runT,runT,dif_neg h,if_neg h]

theorem runU_eq (r : Entry) (s : Enclose.Steps 5 8) (L : Leaf) :
    Enclose.runU r s L = runU r s L := by
  by_cases h : Enclose.common r L ∧ Enclose.valid L.z ∧ Enclose.joint L.x L.z
  · simp only [Enclose.runU,runU,dif_pos h,if_pos h,testU_eq,prepareU_eq,columns_eq,atom_eq]
    rfl
  simp only [Enclose.runU,runU,dif_neg h,if_neg h]

def check (r : Entry) : Enclose.Recipe → Bool
  | .bounded tree => decide (r.kind = .bounded) &&
      tree.verify (fun p a b => runB r p (r.leaf a b))
  | .tail tree => decide (r.kind = .tail) &&
      tree.verify (fun p a b => runT r p (r.leaf a b))
  | .unrestricted tree => decide (r.kind = .unrestricted) &&
      tree.verify (fun p a b => runU r p (r.leaf a b))

theorem check_eq (r : Entry) (p : Enclose.Recipe) : check r p = Enclose.check r p := by
  cases p <;> simp only [Enclose.check,check,runB_eq,runT_eq,runU_eq]

def test (r : Entry) (w : Enclose.Words.Input) := check r (Enclose.Words.decode r.kind w)

theorem test_eq (r : Entry) (w : Enclose.Words.Input) :
    test r w = Enclose.Words.test r w := check_eq r _

theorem sound {r : Entry} {w : Enclose.Words.Input} (hc : corners r = true)
    (h : test r w = true) : r.Throughout Entry.Matrices :=
  Enclose.Words.sound (p := w) hc ((test_eq r w).symm.trans h)

end CQC.Cover.Boxes.Output
