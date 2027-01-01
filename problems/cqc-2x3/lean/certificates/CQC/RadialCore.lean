import CQC.StripGeometry

/-!
A certificate for a disk of biases. Take coordinates in units of 10⁻⁸.
At a point in a row with left and lower endpoints l,b, the larger
bias is at least max(l,b). Only rows for which the corresponding
squared distance is small enough can meet the disk. We test the
*omitted* rows against that lower bound. All boundaries are closed.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial
open CQC.Cover.Geometry
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

noncomputable def lower (i : Address) : ℕ :=
  let t := (Index.entry i).region
  t.left ^ 2 + (max t.left t.low) ^ 2

noncomputable def test (s : List Address) (r : ℕ) : Bool :=
  (List.finRange 1753).all fun i => (Index.mask s).testBit i.val || decide (r < lower i)

def hit (s : List Address) (x z : ℝ) : Prop :=
  ∃ i ∈ s,
    x ∈ Set.Icc (Geometry.coord (Index.entry i).region.left) (Geometry.coord (Index.entry i).region.right) ∧
    z ∈ Set.Icc (Geometry.coord (Index.entry i).region.low) (Geometry.coord (Index.entry i).region.high)

variable {s : List Address} {r : ℕ} {x z : ℝ}

theorem eligible (pass : test s r = true) (i : Address) (hi : lower i ≤ r) : i ∈ s := by
  have h := List.all_eq_true.mp pass i (List.mem_finRange i)
  rw [Bool.or_eq_true, decide_eq_true_eq, Index.bit] at h
  exact h.resolve_right (not_lt.mpr hi)

theorem lower_bound {l b : ℕ} (hl : Geometry.coord l ≤ x) (hb : Geometry.coord b ≤ z) (ho : x ≤ z) :
    ((l^2 + (max l b)^2 : ℕ) : ℝ) ≤ 10000000000000000 * (x^2+z^2) := by
  have hm : Geometry.coord (max l b) ≤ z := by
    rcases le_total l b with h|h
    · rw [max_eq_right h]
      exact hb
    rw [max_eq_left h]
    exact hl.trans ho
  have a := pow_le_pow_left₀ (coord_nonnegative l) hl 2
  have d := pow_le_pow_left₀ (coord_nonnegative _) hm 2
  unfold Geometry.coord at a d
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
  linarith only [a,d]

theorem locate_disk (pass : test s r = true) (bound : r < 8510000000000000)
    (hx : 0 ≤ x) (ho : x ≤ z) (hz : 1/5 < z)
    (disk : 10000000000000000 * (x^2+z^2) ≤ (r : ℝ)) : hit s x z := by
  have c : (r : ℝ) < 8510000000000000 := by exact_mod_cast bound
  have a : x^2+z^2 < 851/1000 := by linarith only [c,disk]
  have e : z ≤ 1999/2000 := by
    by_contra! h
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1999/2000) h.le 2
    linarith only [h',a,sq_nonneg x]
  rcases locate hx ho hz e with ⟨i,hi,hj⟩ | h
  · have low : (lower i : ℝ) ≤ (r : ℝ) := (lower_bound hi.1 hj.1 ho).trans disk
    exact ⟨i,eligible pass i (by exact_mod_cast low),hi,hj⟩
  exact False.elim ((not_le.mpr a) h.2)

end CQC.Cover.Boxes.Recorded.Concrete.Radial
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.eligible
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.lower_bound
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.locate_disk
