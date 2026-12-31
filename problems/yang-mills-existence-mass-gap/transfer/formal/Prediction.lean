import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite square-root predictors for nested time intervals.
A time-slice value and its antipode form the visible column. A row
specifies the additional boundary data. The two tables are the joint
laws formed by the inner and outer predictions with identical row and
antipode weights. Mixing on translated differences is a hypothesis.
-/
namespace YangMills.Prediction
noncomputable section
open Finset Real

lemma one (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (√p - √q)^2 ≤ p * (log p - log q) + q - p := by
  have ha := Real.sqrt_pos.mpr hp
  have hb := Real.sqrt_pos.mpr hq
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne',Real.log_sqrt hp.le,Real.log_sqrt hq.le] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub p _ 1, mul_one,show p * (√q / √p) = √p * √q by
    calc
      p * (√q / √p) = (√p * √p) * (√q / √p) := by rw [Real.mul_self_sqrt hp.le]
      _ = √p * √q := by rw [mul_assoc, mul_div_cancel₀ _ ha.ne']] at h'
  linarith only [h',Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]

variable {I J : Type*} [Fintype I] [Fintype J]
abbrev Law (J I : Type*) := J → I → ℝ
def kl (p q : Law J I) :=
  ∑ j, ∑ i, p j i * (log (p j i) - log (q j i))
def cost (p q : Law J I) :=
  ∑ j, ∑ i, (√(p j i) - √(q j i))^2

theorem entropy (p q : Law J I) (hp : ∀ j i, 0 < p j i)
    (hq : ∀ j i, 0 < q j i) (mass : (∑ j, ∑ i, p j i) = ∑ j, ∑ i, q j i) :
    cost p q ≤ kl p q := by
  have h := sum_le_sum (s:=univ) (fun j _ =>
    sum_le_sum (s:=univ) (fun i _ => one (p j i) (q j i) (hp j i) (hq j i)))
  simp only [sum_add_distrib,sum_sub_distrib] at h
  unfold cost kl
  linarith only [h,mass]

def dif (τ : Equiv.Perm I) (p : Law J I) (j : J) (i : I) :=
  √(p j i) - √(p j (τ i))
def norm2 (x : Law J I) := ∑ j, ∑ i, x j i ^ 2
def pair (x y : Law J I) := ∑ j, ∑ i, x j i * y j i

/-- The entropy penalty is paid only once, independently of either cardinality. -/
theorem translate (τ : Equiv.Perm I) (p q : Law J I) :
    norm2 (dif τ p) + norm2 (dif τ q) -
      2 * pair (dif τ p) (dif τ q) ≤ 4 * cost p q := by
  unfold norm2 pair cost dif
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  let w (i : I) := (√(p j i) - √(q j i))^2
  have hs : (∑ i, w (τ i)) = ∑ i, w i := Equiv.sum_comp τ w
  apply le_trans (b:=∑ i, (2*w i + 2*w (τ i)))
  · apply sum_le_sum
    intro i _
    dsimp [w]
    linarith only [sq_nonneg ((√(p j i)-√(q j i)) + (√(p j (τ i))-√(q j (τ i))))]
  · rw [sum_add_distrib,← mul_sum,← mul_sum,hs,← mul_sum]
    change 2*(∑ i, w i) + 2*(∑ i, w i) ≤ 4*(∑ i, w i)
    linarith

lemma shrink (u v : J → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∑ j, u j ^ 2 = a^2) (hv : ∑ j, v j ^ 2 = b^2) :
    (a-b)^2 ≤ ∑ j, (u j-v j)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [hu,hv,← mul_pow] at h
  have h' : ∑ j, u j * v j ≤ a*b := by
    nlinarith only [h, mul_nonneg ha hb]
  simp_rw [sub_sq, mul_assoc (2 : ℝ),sum_add_distrib,sum_sub_distrib,← mul_sum,hu,hv]
  linarith only [h']

/-- The marginal of q has square root k. Comparing it with its translate
gives an affinity, the normalized shifted thermal trace in the application. -/
theorem marginal (τ : Equiv.Perm I) (q : Law J I) (k : I → ℝ)
    (hq : ∀ j i, 0 < q j i) (hk : ∀ i, 0 ≤ k i)
    (law : ∀ i, ∑ j, q j i = k i ^ 2) (unit : ∑ i, k i ^ 2 = 1) :
    2*(1 - ∑ i, k i*k (τ i)) ≤ norm2 (dif τ q) := by
  have hs : (∑ i, k (τ i)^2) = 1 := (Equiv.sum_comp τ (fun i => k i ^ 2)).trans unit
  apply le_trans (b:=∑ i, (k i-k (τ i))^2)
  · simp_rw [sub_sq, mul_assoc (2 : ℝ),sum_add_distrib,sum_sub_distrib,← mul_sum,unit,hs]
    exact le_of_eq (by ring)
  unfold norm2 dif
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i => (√(q j i)-√(q j (τ i)))^2)]
  apply sum_le_sum
  intro i _
  have h2 (t : I) : ∑ j, (√(q j t))^2 = k t ^ 2 := by
    rw [← law t]
    apply sum_congr rfl
    exact fun j _ => Real.sq_sqrt (hq j t).le
  exact shrink (fun j => √(q j i)) (fun j => √(q j (τ i))) _ _ (hk i) (hk (τ i))
    (h2 i) (h2 (τ i))

/-- A bound on the change in prediction and a correlation strictly below
one give an explicit upper bound on the lost affinity. -/
theorem shifted (τ : Equiv.Perm I) (p q : Law J I) (k : I → ℝ) (err : ℝ)
    (hp : ∀ j i, 0 < p j i) (hq : ∀ j i, 0 < q j i)
    (mass : (∑ j, ∑ i, p j i) = ∑ j, ∑ i, q j i)
    (hk : ∀ i, 0 ≤ k i) (law : ∀ i, ∑ j, q j i = k i ^ 2)
    (unit : ∑ i, k i ^ 2 = 1)
    (mix : pair (dif τ p) (dif τ q) ≤ (norm2 (dif τ p)+norm2 (dif τ q))/4 + err) :
    1 - ∑ i, k i*k (τ i) ≤ 4 * kl p q + 2*err := by
  have ha : 0 ≤ norm2 (dif τ p) := by
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  linarith only [ha, mix, entropy p q hp hq mass,translate τ p q,
    marginal τ q k hq hk law unit]

end
end YangMills.Prediction

#print axioms YangMills.Prediction.entropy
#print axioms YangMills.Prediction.translate
#print axioms YangMills.Prediction.marginal
#print axioms YangMills.Prediction.shifted
