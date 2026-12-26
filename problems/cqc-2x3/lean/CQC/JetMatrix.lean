import CQC.JetControl

/-! Interval Schur tests on the nine Bernstein controls. Only
the lower triangle is supplied. The other half is recovered using
the symmetry of the real matrix to be tested. -/
namespace CQC.Cover.Grid
open CQC.Cover.Elimination CQC.Cover.Bernstein Finset

variable {ι : Type} [LinearOrder ι]

abbrev Table (ι : Type) := ι → ι → J
abbrev Schedule (ι : Type) := Fin 3 → Fin 3 → List (Elimination.Pivot ι)

def mirror (P : Table ι) (i j : ι) : J := if j ≤ i then P i j else P j i

def controls (P : Table ι) (k l : Fin 3) : Enclosure ι :=
  fun i j => (mirror P i j).control k l

def Planar (P : Table ι) := ∀ i j, j ≤ i → (P i j).poly.planar = true

def Realizes (P : Table ι) (A : Form ι) (w : Point) :=
  ∀ i j, j ≤ i → (P i j).Has w (A i j)

theorem mirror_swap (P : Table ι) (i j : ι) : mirror P i j = mirror P j i := by
  rcases lt_trichotomy i j with h|h|h
  · simp [mirror,h.le,not_le.mpr h]
  · rw [h]
  simp [mirror,h.le,not_le.mpr h]

variable {P : Table ι} {A : Form ι} {w : Point}

theorem realizes_full (hs : Elimination.Symmetric A) (hp : Realizes P A w) (i j : ι) :
    (mirror P i j).Has w (A i j) := by
  rw [mirror]
  split
  · exact hp _ _ ‹_›
  next h => rw [hs i j]; exact hp _ _ (le_of_not_ge h)

theorem mirror_planar (hq : Planar P) (i j : ι) : (mirror P i j).poly.planar = true := by
  rw [mirror]
  split
  · exact hq _ _ ‹_›
  next h => exact hq _ _ (le_of_not_ge h)

noncomputable def controlValue (P : Table ι) (A : Form ι) (w : Point) (k l : Fin 3) : Form ι :=
  fun i j => (mirror P i j).actual w (A i j) k l

variable [Fintype ι]

def passes (P : Table ι) (s : Schedule ι) : Bool :=
  decide (∀ i j, j ≤ i → (P i j).poly.planar = true) &&
    decide (∀ k l, indices (s k l) = univ ∧ check (controls P k l) (s k l) = true)

theorem positive_form (hw : w.Inside) (hs : Elimination.Symmetric A) (h : Realizes P A w)
    {s : Schedule ι} (ht : passes P s = true) (v : ι → ℝ) :
    0 ≤ CQC.Rotation.quadratic A v := by
  rw [passes,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ht
  refine certify hw.1 hw.2.1 A (controlValue P A w) (controls P) s ?_ ?_ ?_
    (fun k l => (ht.2 k l).1) (fun k l => (ht.2 k l).2) v
  · intro i j
    exact J.actual_mix w (A i j) (mirror_planar ht.1 i j)
  · intro k l i j
    rw [controlValue,controlValue,mirror_swap P i j,hs i j]
  intro k l i j
  exact (realizes_full hs h i j).control k l

end CQC.Cover.Grid
