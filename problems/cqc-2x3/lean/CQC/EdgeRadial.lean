import CQC.HiddenDisk
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Integral moments and local differentiation on the entire half-line below one, including zero. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

theorem compact_int {g : UnitParam → ℝ} (hg : Continuous g) : Integrable g law :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A local uniform bound suffices for all differentiations in this section. -/
theorem average_deriv {F G : ℝ → UnitParam → ℝ} {x b : ℝ}
    (h : ∀ᶠ y in 𝓝 x, Continuous (F y) ∧ Continuous (G y) ∧
      ∀ q : UnitParam, ‖G y q‖ ≤ b ∧ HasDerivAt (fun z => F z q) (G y q) y) :
    HasDerivAt (fun z => ∫ q, F z q ∂law) (∫ q, G x q ∂law) x := by
  obtain ⟨e,he,l⟩ := Metric.mem_nhds_iff.mp h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => b) he
    (h.mono (fun _ g => g.1.aestronglyMeasurable))
    (compact_int h.self_of_nhds.1) h.self_of_nhds.2.1.aestronglyMeasurable
    (Eventually.of_forall fun q y hy => ((l hy).2.2 q).1) (integrable_const b)
    (Eventually.of_forall fun q y hy => ((l hy).2.2 q).2)).2

def value (m j : ℕ) (s : ℝ) (q : UnitParam) :=
  q.val^(m+2*j)/(1-s*q.val^2)^(j+1)

def moment (m j : ℕ) (s : ℝ) := ∫ q, value m j s q ∂law

theorem small_sq (q : UnitParam) : q.val^2 ≤ 1 :=
  pow_le_one₀ q.property.1 q.property.2

theorem den_bound {s r : ℝ} (hs : s ≤ r) (hr : 0 ≤ r) (q : UnitParam) :
    1-r ≤ 1-s*q.val^2 :=
  sub_le_sub_left ((mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans
    (mul_le_of_le_one_right hr (small_sq q))) _

theorem den_positive {s : ℝ} (hs : s < 1) (q : UnitParam) : 0 < 1-s*q.val^2 :=
  (sub_pos.mpr (max_lt hs zero_lt_one)).trans_le
    (den_bound (le_max_left _ _) (le_max_right _ _) q)

theorem value_cont (m j : ℕ) {s : ℝ} (hs : s < 1) : Continuous (value m j s) :=
  (continuous_subtype_val.pow _).div (by fun_prop) (fun q =>
    (pow_pos (den_positive hs q) _).ne')

theorem value_nonneg (m j : ℕ) {s : ℝ} (hs : s < 1) (q : UnitParam) :
    0 ≤ value m j s q :=
  div_nonneg (pow_nonneg q.property.1 _) (pow_pos (den_positive hs q) _).le

theorem value_upper (m j : ℕ) {s r : ℝ} (hs : s ≤ r) (hr : 0 ≤ r) (hr' : r < 1)
    (q : UnitParam) : value m j s q ≤ q.val^(m+2*j)/(1-r)^(j+1) :=
  div_le_div_of_nonneg_left (pow_nonneg q.property.1 _) (pow_pos (sub_pos.mpr hr') _)
    (pow_le_pow_left₀ (sub_pos.mpr hr').le (den_bound hs hr q) _)

theorem value_deriv (m j : ℕ) {s : ℝ} (hs : s < 1) (q : UnitParam) :
    HasDerivAt (fun z => value m j z q) (((j:ℝ)+1)*value m (j+1) s q) s := by
  have h := den_positive hs q
  have e := (hasDerivAt_const s (q.val^(m+2*j))).div
    ((((hasDerivAt_id' s).mul_const (q.val^2)).const_sub 1).pow (j+1)) (pow_pos h _).ne'
  apply e.congr_deriv
  unfold value
  rw [show m+2*(j+1) = (m+2*j)+2 by omega,pow_add,Nat.add_sub_cancel]
  push_cast
  rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  simp only [pow_succ]
  ring

end CQC.Cover.Edge
