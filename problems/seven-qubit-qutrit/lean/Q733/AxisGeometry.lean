import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Euclidean estimates for the real and imaginary parts of the
identity and single-site Pauli matrix. -/
namespace Q733.AxisGeometry
open Finset
noncomputable section
set_option maxHeartbeats 750000

theorem wedge (x y z u v w : ℝ) :
    (y*w-z*v)^2 + (z*u-x*w)^2 + (x*v-y*u)^2 =
      (x^2+y^2+z^2)*(u^2+v^2+w^2)-(x*u+y*v+z*w)^2 := by ring

theorem plane_loss {ι : Type*} (S : Finset ι) (p q b : ι → ℝ) :
    2 * ∑ i ∈ S, (p i*q i-(b i)^2) ≤
      ∑ i ∈ S, ((p i)^2+(q i)^2+2*(b i)^2) := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (p i-q i),sq_nonneg (b i)]

theorem triple (x y z u v w r s t : ℝ) :
    (r*(y*w-z*v)+s*(z*u-x*w)+t*(x*v-y*u))^2 ≤
      (r^2+s^2+t^2)*((x^2+y^2+z^2)*(u^2+v^2+w^2)-(x*u+y*v+z*w)^2) := by
  rw [← wedge]
  linarith only [sq_nonneg (s*(x*v-y*u)-t*(z*u-x*w)),sq_nonneg (t*(y*w-z*v)-r*(x*v-y*u)),
    sq_nonneg (r*(z*u-x*w)-s*(y*w-z*v))]

theorem sum_estimate {ι : Type*} (S : Finset ι) (u a g : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hg : ∀ i ∈ S, 0 ≤ g i)
    (hu : ∀ i ∈ S, (u i)^2 ≤ a i * g i) :
    (∑ i ∈ S, u i)^2 ≤ (∑ i ∈ S, a i)*(∑ i ∈ S, g i) := by
  have ht : |∑ i ∈ S, u i| ≤ ∑ i ∈ S, Real.sqrt (a i)*Real.sqrt (g i) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [← Real.sqrt_mul (ha i hi), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hu i hi)
  have ht2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at ht2
  have h := sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (g i))
  have ea := sum_congr (s₁ := S) (s₂ := S) rfl (fun i hi => Real.sq_sqrt (ha i hi))
  have eg := sum_congr (s₁ := S) (s₂ := S) rfl (fun i hi => Real.sq_sqrt (hg i hi))
  rw [ea,eg] at h
  exact ht2.trans h

theorem off_diagonal {ι : Type*} [DecidableEq ι] (S : Finset ι) (p : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, if j = i then 0 else p i * p j) =
    (∑ i ∈ S, p i)^2 - ∑ i ∈ S, (p i)^2 := by
  have h (i : ι) (hi : i ∈ S) :
      (∑ j ∈ S, if j = i then 0 else p i * p j) =
        p i * (∑ j ∈ S, p j) - (p i)^2 := by
    have q : (∑ j ∈ S, if j = i then (p i)^2 else 0) = (p i)^2 := by simp [hi]
    conv_rhs => rhs; rw [← q]
    rw [Finset.mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases e : j = i <;> simp [e,pow_two]
  rw [sum_congr rfl h, sum_sub_distrib, ← Finset.sum_mul, pow_two]

end
end Q733.AxisGeometry
