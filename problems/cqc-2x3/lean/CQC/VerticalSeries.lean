import CQC.VerticalMean
import Mathlib.Analysis.SpecificLimits.Normed

/-! Integrating nonnegative geometric series. The entire sum is
an integrable majorant, so this proof does not exchange derivatives
and infinite sums. -/
noncomputable section
namespace CQC.Cover.Vertical
open MeasureTheory Set Finset CQC.MomentLift CQC.Small

theorem average_series {F : ℕ → UnitParam → ℝ} {f : UnitParam → ℝ}
    (hF : ∀ n, Continuous (F n)) (hp : ∀ n t, 0 ≤ F n t) (hf : Integrable f law)
    (he : ∀ t, HasSum (fun n => F n t) (f t)) :
    HasSum (fun n => ∫ t, F n t ∂law) (∫ t, f t ∂law) := by
  apply hasSum_integral_of_dominated_convergence F
  · exact fun n => (hF n).aestronglyMeasurable
  · exact fun n => Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hp n t)]
  · exact Filter.Eventually.of_forall fun t => (he t).summable
  · simpa only [fun t => (he t).tsum_eq] using hf
  exact Filter.Eventually.of_forall he

set_option maxHeartbeats 600000 in
theorem moment_series {f : ℝ → ℝ} {a : ℝ} (hf : Mean f a)
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (he : ∀ r ∈ Icc (0:ℝ) 1, HasSum (fun n => r^(n+1)*q n) (f r)) :
    HasSum (fun n => q n/(2*(n:ℝ)+3)) a := by
  have series (t : UnitParam) :
      HasSum (fun n : ℕ => (t.val^2)^(n+1)*q n) (f (t.val^2)) :=
    he (t.val^2) (unit_square t)
  have hc (n : ℕ) : Continuous (fun t : UnitParam => (t.val^2)^(n+1)*q n) :=
    ((continuous_subtype_val.pow 2).pow (n+1)).mul continuous_const
  have hp (n : ℕ) (t : UnitParam) : 0 ≤ (t.val^2)^(n+1)*q n :=
    mul_nonneg (pow_nonneg (sq_nonneg t.val) (n+1)) (hq n)
  have h := average_series (F := fun n t => (t.val^2)^(n+1)*q n)
    (f := fun t => f (t.val^2)) hc hp hf.1 series
  rw [hf.2] at h
  have eq (n : ℕ) : (∫ t : UnitParam, (t.val^2)^(n+1)*q n ∂law) = q n/(2*(n:ℝ)+3) := by
    rw [integral_mul_const,(mean_power (n+1)).2,Nat.cast_add,Nat.cast_one]
    ring
  simp only [eq] at h
  exact h

def convolution (n : ℕ) (a b : ℝ) :=
  ∑ i ∈ range (n+1), a^i*b^(n-i)

theorem geometric_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a < 1)
    (hb' : b < 1) :
    HasSum (fun n => convolution n a b) ((1-a)⁻¹*(1-b)⁻¹) := by
  have f := hasSum_geometric_of_lt_one ha ha'
  have g := hasSum_geometric_of_lt_one hb hb'
  have h : Summable (fun p : ℕ × ℕ => a^p.1*b^p.2) :=
    (f.summable.mul_of_nonneg g.summable (fun _ => by positivity) (fun _ => by positivity))
  rw [← f.tsum_eq,← g.tsum_eq,f.summable.tsum_mul_tsum_eq_tsum_sum_range g.summable h]
  exact (summable_sum_mul_range_of_summable_mul h).hasSum

theorem convolution_scale (r a b : ℝ) (n : ℕ) :
    convolution n (r*a) (r*b) = r^n*convolution n a b := by
  rw [convolution,convolution,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : i+(n-i) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,he]

theorem convolution_self (a : ℝ) (n : ℕ) :
    convolution n a a = (n+1:ℝ)*a^n := by
  have e (i : ℕ) (hi : i ∈ range (n+1)) : a^i*a^(n-i)=a^n := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [convolution,sum_congr rfl e,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem geom_R {a b r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a < 1) (hb' : b < 1) :
    HasSum (fun n => r^n*convolution n a b) (R r a*R r b) := by
  have h := geometric_pair (mul_nonneg hr.1 ha) (mul_nonneg hr.1 hb)
    ((mul_le_of_le_one_left ha hr.2).trans_lt ha') ((mul_le_of_le_one_left hb hr.2).trans_lt hb')
  simpa only [convolution_scale,R,one_div] using h

end CQC.Cover.Vertical
