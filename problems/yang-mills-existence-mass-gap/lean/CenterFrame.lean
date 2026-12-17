import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite comparisons for low energy multiplicities from periodic Wilson correlations.
The analytic, gauge-theoretic and compactness arguments are outside this file. -/

namespace CenterFrame

/-- The ratio is at most one, so the new density is the original ratio. -/
theorem light_density (r : ℝ) (h : 0 ≤ r) (h' : r ≤ 1) :
    r^2 ≤ r ∧ (1:ℝ) ≤ 1+r := by
  constructor <;> nlinarith

/-- On the high-ratio set the fourth-root choice gives equality. -/
theorem heavy_density (a r : ℝ) (ha : a^4 * r = 1) :
    (a^2*r)^2 = r := by
  calc
    _ = (a^4*r)*r := by ring
    _ = r := by rw [ha, one_mul]

/-- Within the pure-power family the two independent requirements pin 1/4. -/
theorem forced_power (t : ℝ) (hi : 4*t ≤ 1) (hg : 2-4*t ≤ 1) :
    t = 1/4 := by linarith

/-- Finite Cauchy on two marginal inverse weights, without independence. -/
theorem inverse_product {I : Type*} (s : Finset I) (p u v : I → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hu : (∑ i ∈ s, p i * u i ^ 4) ≤ 2)
    (hv : (∑ i ∈ s, p i * v i ^ 4) ≤ 2) :
    (∑ i ∈ s, p i * (u i * v i)^2) ≤ 2 := by
  have h : 2 * (∑ i ∈ s, p i * (u i * v i)^2) ≤
        ∑ i ∈ s, (p i * u i ^ 4 + p i * v i ^ 4) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    nlinarith [mul_nonneg (hp i hi) (sq_nonneg (u i^2-v i^2))]
  rw [Finset.sum_add_distrib] at h
  linarith

/-- The signed density d relative to p, written as atom values.
For complex values one first takes the absolute value. -/
theorem signed_cost {I : Type*} (s : Finset I) (p d u v : I → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hd : (∑ i ∈ s, p i * d i ^ 2) ≤ 1)
    (hu : (∑ i ∈ s, p i * u i ^ 4) ≤ 2)
    (hv : (∑ i ∈ s, p i * v i ^ 4) ≤ 2) :
    (∑ i ∈ s, p i * d i * (u i*v i)) ^ 2 ≤ 2 := by
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r := fun i => p i * d i * (u i*v i))
    (f := fun i => p i * d i ^ 2)
    (g := fun i => p i * (u i*v i) ^ 2)
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (fun _ _ => by ring)
  have hg := inverse_product s p u v hp hu hv
  have hg₀ : 0 ≤ ∑ i ∈ s, p i * (u i * v i)^2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
  exact hh.trans (by simpa using mul_le_mul hd hg hg₀ (zero_le_one : (0:ℝ) ≤ 1))

/-- Weighted second overlap with the square root of two cleared by squaring. -/
theorem weighted_overlap {I : Type*} (s : Finset I) (p d u v W : I → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hd₀ : ∀ i ∈ s, 0 ≤ d i)
    (hpos : ∀ i ∈ s, 0 < u i * v i)
    (hd : (∑ i ∈ s, p i * d i ^ 2) ≤ 1)
    (hu : (∑ i ∈ s, p i * u i ^ 4) ≤ 2)
    (hv : (∑ i ∈ s, p i * v i ^ 4) ≤ 2) :
    (∑ i ∈ s, p i * d i * W i) ^ 4 ≤
      2 * (∑ i ∈ s, p i * d i * W i ^ 2 / (u i*v i)) ^ 2 := by
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r := fun i => p i * d i * W i)
    (f := fun i => p i * d i * (u i*v i))
    (g := fun i => p i * d i * W i ^ 2 / (u i*v i))
    (fun i hi => mul_nonneg (mul_nonneg (hp i hi) (hd₀ i hi)) (hpos i hi).le)
    (fun i hi => div_nonneg
      (mul_nonneg (mul_nonneg (hp i hi) (hd₀ i hi)) (sq_nonneg _)) (hpos i hi).le)
    (fun i hi => by
      rw [← mul_div_assoc, eq_div_iff (hpos i hi).ne']
      ring)
  have ht := signed_cost s p d u v hp hd hu hv
  have hx := pow_le_pow_left₀ (sq_nonneg _) hh 2
  rw [← pow_mul, mul_pow] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))

/-- Two finite Cauchy inequalities bound the trace cost on a set where
the marginal density exceeds H. No independence of g and Y is used. -/
theorem gram_truncation {I : Type*} (s : Finset I) (p g Y : I → ℝ)
    (H : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hh : 0 ≤ H) (hs : ∀ i ∈ s, H ≤ g i)
    (hg : (∑ i ∈ s, p i * g i ^ 2) ≤ 1) :
    H^2 * (∑ i ∈ s, p i * g i * Y i) ^ 4 ≤
      ∑ i ∈ s, p i * Y i ^ 4 := by
  have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r := fun i => p i * g i * Y i)
    (f := fun i => p i * g i ^ 2)
    (g := fun i => p i * Y i ^ 2)
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (fun _ _ => by ring)
  have hy : 0 ≤ ∑ i ∈ s, p i * Y i^2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
  have h2 := h1.trans (mul_le_of_le_one_left hy hg)
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  rw [← pow_mul] at h3
  have hpos4 (i : I) : 0 ≤ Y i ^ 4 := by nlinarith [sq_nonneg (Y i ^ 2)]
  have h4 := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r := fun i => p i * Y i ^ 2) (f := p)
    (g := fun i => p i * Y i ^ 4)
    hp (fun i hi => mul_nonneg (hp i hi) (hpos4 i)) (fun _ _ => by ring)
  have hmass : H^2 * ∑ i ∈ s, p i ≤ 1 := by
    rw [Finset.mul_sum]
    apply le_trans _ hg
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh (hs i hi) 2) (hp i hi)
  have hY₄ : 0 ≤ ∑ i ∈ s, p i * Y i^4 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi) (hpos4 i))
  apply le_trans (mul_le_mul_of_nonneg_left (h3.trans h4) (sq_nonneg H))
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hY₄ hmass

/-- Evaluation at the identity costs at most the number of distinct sums. -/
theorem evaluation {I : Type*} (s : Finset I) (f : I → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, f i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

/-- The group identity contributes before any frequency deletion. -/
theorem group_identity {I : Type*} (s : Finset I) (f : I → ℝ) (e : I)
    (he : e ∈ s) (hp : ∀ i ∈ s, 0 ≤ f i) :
    f e ≤ ∑ i ∈ s, f i := Finset.single_le_sum hp he

/-- Every monomial of a binomial difference of order 2s-1 has at
least s factors from one of the two diameters. -/
theorem diameter_order (s j : ℕ) :
    s ≤ j ∨ s ≤ 2*s-1-j := by omega

/-- If there is no singleton and a component has more than two
labels, the graph loses a full free coordinate. -/
theorem projected_components {I : Type*} (s : Finset I) (m : I → ℕ)
    (k : ℕ) (hm : ∀ i ∈ s, 2 ≤ m i)
    (ht : (∑ i ∈ s, m i) = 4*k) (i : I) (hi : i ∈ s)
    (hl : 2 < m i) :
    s.card < 2*k := by
  have h : (∑ _ ∈ s, 2) < ∑ j ∈ s, m j :=
    Finset.sum_lt_sum hm ⟨i, hi, hl⟩
  rw [Finset.sum_const, smul_eq_mul, ht] at h
  nlinarith

/-- Single-list projection supplies the additional three-volume loss. -/
theorem projection_power (x : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    x^6 * x^(6*k-3) = x^(6*k+3) := by
  rw [← pow_add]
  congr 1
  omega

/-- After discarding the high and exceptional terms, the heat
overlap forces the corresponding lower bound on the rank. -/
theorem volume_rank (rank volume cost margin excess trace : ℝ)
    (hv : 0 < volume) (hc : 0 < cost)
    (hm : 0 < margin) (he : 2*excess ≤ margin)
    (ht : margin ≤ trace)
    (h : (trace-excess)^2 * volume ≤ cost^2 * rank) :
    (margin^2/(4*cost^2))*volume ≤ rank := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by nlinarith [pow_pos hc 2] : 0 < 4*cost^2)]
  have ha : margin^2 ≤ 4*(trace-excess)^2 := by
    nlinarith [mul_nonneg
      (show 0 ≤ 2*(trace-excess)-margin by linarith)
      (show 0 ≤ 2*(trace-excess)+margin by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right ha hv.le]

/-- Strict choice of an intermediate energy in the conditional gap proof. -/
theorem energy_choice (B g m k : ℝ) (hk : 0 < k)
    (h : m < (g-B)/(2*k)) :
    ∃ b : ℝ, m < b ∧ B + 2*k*b < g := by
  obtain ⟨b, h₁, h₂⟩ := exists_between h
  have h₃ := (lt_div_iff₀ (by linarith : 0 < 2*k)).mp h₂
  exact ⟨b, h₁, by nlinarith⟩

end CenterFrame

#print axioms CenterFrame.light_density
#print axioms CenterFrame.heavy_density
#print axioms CenterFrame.forced_power
#print axioms CenterFrame.inverse_product
#print axioms CenterFrame.signed_cost
#print axioms CenterFrame.weighted_overlap
#print axioms CenterFrame.gram_truncation
#print axioms CenterFrame.evaluation
#print axioms CenterFrame.group_identity
#print axioms CenterFrame.diameter_order
#print axioms CenterFrame.projected_components
#print axioms CenterFrame.projection_power
#print axioms CenterFrame.volume_rank
#print axioms CenterFrame.energy_choice
