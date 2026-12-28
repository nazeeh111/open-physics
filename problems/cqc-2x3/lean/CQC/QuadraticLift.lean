import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit radius for solving a quadratic measurement equation.
The target group can be the space of two real tables of equal mass.
A right inverse is required only for the derivative at the chosen ray. -/
noncomputable section
namespace CQC.Lift
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Local data in the identity M(v+h) = M(v) + D(h) + M(h). -/
structure Chart (M : E → F) (v : E) (K : ℝ) where
  D : E → F
  T : F → E
  zero : M 0 = 0
  zeroT : T 0 = 0
  split : ∀ h, M (v + h) = M v + D h + M h
  right : ∀ y, D (T y) = y
  bound : ∀ y z, ‖T y - T z‖ ≤ K * ‖y - z‖
  quad : ∀ x y, ‖M x - M y‖ ≤ 3/2 * (‖x‖ + ‖y‖) * ‖x-y‖

namespace Chart
variable {M : E → F} {v : E} {K : ℝ} (a : Chart M v K)

def step (w : F) (h : E) := a.T (w - M v - M h)

include a in
theorem remainder (x : E) : ‖M x‖ ≤ 3/2 * ‖x‖^2 := by
  have h := a.quad x 0
  rw [a.zero, sub_zero, norm_zero, add_zero, sub_zero] at h
  simpa only [sq, mul_assoc] using h

theorem preserved {w : F} {r δ : ℝ} (hk : 0 ≤ K)
    (hw : ‖w - M v‖ ≤ δ) (hr : K * (δ + 3/2 * r^2) ≤ r) :
    Set.MapsTo (a.step w) (Metric.closedBall 0 r) (Metric.closedBall 0 r) := by
  intro h hh
  simp only [Metric.mem_closedBall, dist_zero_right] at hh ⊢
  have h₁ := a.bound (w - M v - M h) 0
  rw [a.zeroT, sub_zero, sub_zero] at h₁
  apply le_trans h₁
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hk) hr
  refine (norm_sub_le _ _).trans (add_le_add hw ?_)
  exact (a.remainder h).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hh 2) (by norm_num))

theorem shrink {r : ℝ} (w : F) (hk : 0 ≤ K) {x y : E}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖a.step w x - a.step w y‖ ≤ 3*K*r * ‖x-y‖ := by
  refine (a.bound _ _).trans ?_
  rw [sub_sub_sub_cancel_left, norm_sub_rev (M y)]
  refine (mul_le_mul_of_nonneg_left (a.quad x y) hk).trans ?_
  calc
    _ ≤ K * (3/2 * (r+r) * ‖x-y‖) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num)) (norm_nonneg _)) hk
    _ = _ := by ring

theorem solve [CompleteSpace E] {w : F} {r δ : ℝ} (hk : 0 ≤ K) (h₀ : 0 ≤ r)
    (hw : ‖w - M v‖ ≤ δ) (hr : K * (δ + 3/2 * r^2) ≤ r) (hc : 3*K*r < 1) :
    ∃ h : E, ‖h‖ ≤ r ∧ M (v+h) = w ∧ a.step w h = h := by
  let s : Set E := Metric.closedBall 0 r
  have hs : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hz : (0 : E) ∈ s := Metric.mem_closedBall_self h₀
  have maps := a.preserved hk hw hr
  let k : ℝ≥0 := ⟨3*K*r, by positivity⟩
  have hfix : ContractingWith k (maps.restrict (a.step w) s s) := by
    refine ⟨show (3*K*r : ℝ) < 1 from hc, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (a.step w x.val) (a.step w y.val) ≤ (3*K*r) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    exact a.shrink w hk
      (by simpa only [s, Metric.mem_closedBall, dist_zero_right] using x.property)
      (by simpa only [s, Metric.mem_closedBall, dist_zero_right] using y.property)
  obtain ⟨h, hm, hh, _⟩ :=
    ContractingWith.exists_fixedPoint' hs maps hfix hz (edist_ne_top _ _)
  have eq : a.D h = w - M v - M h := by
    calc
      _ = a.D (a.step w h) := congrArg a.D hh.eq.symm
      _ = _ := a.right _
  refine ⟨h, ?_, ?_, hh.eq⟩
  · simpa only [s, Metric.mem_closedBall, dist_zero_right] using hm
  · rw [a.split, eq, add_assoc, sub_add_cancel, add_sub_cancel]

theorem six [CompleteSpace E] (b : Chart M v (7/2)) {w : F}
    (hw : ‖w - M v‖ ≤ 77/200000) :
    ∃ h : E, ‖h‖ ≤ 1/500 ∧ M (v+h) = w ∧ b.step w h = h :=
  b.solve (by norm_num) (by norm_num) hw (by norm_num) (by norm_num)

theorem three [CompleteSpace E] (b : Chart M v (5/4)) {w : F}
    (hw : ‖w - M v‖ ≤ 1/16) :
    ∃ h : E, ‖h‖ ≤ 1/10 ∧ M (v+h) = w ∧ b.step w h = h :=
  b.solve (by norm_num) (by norm_num) hw (by norm_num) (by norm_num)

end Chart
end CQC.Lift
#print axioms CQC.Lift.Chart.remainder
#print axioms CQC.Lift.Chart.preserved
#print axioms CQC.Lift.Chart.shrink
#print axioms CQC.Lift.Chart.solve
#print axioms CQC.Lift.Chart.six
#print axioms CQC.Lift.Chart.three
