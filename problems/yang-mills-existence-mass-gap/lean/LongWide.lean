import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Scalar steps in the uncapped-period extension of the transport theorem.
The operator comparison and the geometry of the intervals are in the paper. -/
namespace LongWide

/-- A cap chosen at beta/64 is below the smallest permitted terminal grid. -/
theorem cap (w q β : ℝ) (hw : 0 < w) (hq : 0 < q)
    (hp : 64*w ≤ β) (hs : β*w ≤ 4*q^2) : 4*w ≤ q := by
  by_contra! h
  have hc := mul_lt_mul_of_pos_right h hq
  have hd := mul_lt_mul_of_pos_left h hw
  have he := mul_le_mul_of_nonneg_right hp hw.le
  linarith only [hc,hd,he,hs]

/-- The bound on a dyadic transport omitted from the cap. -/
theorem tail (w β N : ℝ) (hw : 0 < w) (hb : 0 < β)
    (hn : 0 ≤ N) (hf : β ≤ 128*w) : 32*N/w ≤ 4096*N/β := by
  apply (div_le_div_iff₀ hw hb).mpr
  linarith only [mul_le_mul_of_nonneg_left hf hn]

/-- No assumption of independence, disjointness or dyadic alignment
is needed for the count of bad short intervals. -/
theorem cover (W w m b t : ℝ) (hw : 0 < w)
    (hm : m*w ≤ 2*W) (ht : W/8 ≤ t)
    (hb : t ≤ m*w/32+2*b*w) : m/64 ≤ b := by
  apply le_of_mul_le_mul_right _ hw
  linarith only [hm,ht,hb]

/-- Averaging contractions has a prefactor independent of the length. -/
theorem average (m D f : ℝ) (hm : 0 < m) (h : f ≤ m*D) :
    64/m*f ≤ 64*D := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  linarith only [h]

#print axioms cap
#print axioms tail
#print axioms cover
#print axioms average
end LongWide
