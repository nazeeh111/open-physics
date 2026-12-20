import Q733.FourCopies

/-! The fourth moment of the overlap improves the norm estimate in the
six-site parity argument. The index type for averages is arbitrary.
The hypotheses encode positivity and real linearity of expectation. -/
namespace Q733.FourCopies
noncomputable section
open Finset

theorem overlap_power {t : ℝ} (lower : 0 ≤ t) (upper : t ≤ 1/3) :
    t^4 ≤ (1/27)*t := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lower upper 3) lower
  norm_num [← pow_succ] at h
  linarith only [h]

theorem twirl_bound {Ω : Type*} (E : (Ω → ℝ) → ℝ)
    (mono : ∀ f g, (∀ i, f i ≤ g i) → E f ≤ E g)
    (scale : ∀ (d : ℝ) f, E (fun i => d * f i) = d * E f)
    (t : Ω → ℝ) (lower : ∀ i, 0 ≤ t i) (upper : ∀ i, t i ≤ 1/3)
    (mean : E t = 1/128) : E (fun i => (t i)^4) ≤ 1/3456 := by
  have h := mono (fun i => (t i)^4) (fun i => (1/27) * t i)
    (fun i => overlap_power (lower i) (upper i))
  rw [scale, mean] at h
  linarith only [h]

variable {ι : Type*}

theorem twirl_exclusion (S : Finset ι) (x n a t : ι → ℝ) (L : ℝ)
    (pos : ∀ i ∈ S, 0 < n i) (hL : 0 < L)
    (trace : ∑ i ∈ S, t i * x i = 1)
    (norm : ∑ i ∈ S, n i * (x i)^2 ≤ 1/3456)
    (forms : 0 ≤ ∑ i ∈ S, a i * x i)
    (err : ∑ i ∈ S, (a i + L * t i)^2 / n i < 3456 * L^2) : False := by
  let d : ℝ := 3456 / 81
  have hd : 0 < d := by norm_num [d]
  refine exclusion S x (fun i => d * n i) a t L
    (fun i h => mul_pos hd (pos i h)) hL trace ?_ forms ?_
  swap
  · have h : ∑ i ∈ S, (a i + L * t i)^2 / (d * n i) =
        (∑ i ∈ S, (a i + L * t i)^2 / n i) / d := by
      rw [div_eq_mul_inv _ d, sum_mul]
      exact sum_congr rfl (fun i _ => by rw [div_mul_eq_div_div_swap, div_eq_mul_inv _ d])
    rw [h, div_lt_iff₀ hd]
    dsimp [d]
    linarith only [err]
  · simp only [mul_assoc, ← mul_sum]
    have h := mul_le_mul_of_nonneg_left norm hd.le
    dsimp [d] at h ⊢
    linarith only [h]

theorem row_exclusion (S : Finset ι) (x n a t : ι → ℝ) (L : ℝ)
    (pos : ∀ i ∈ S, 0 < n i) (hL : 0 < L)
    (trace : ∑ i ∈ S, t i * x i = 1)
    (norm : ∑ i ∈ S, n i * (x i)^2 ≤ 1/27)
    (forms : 0 ≤ ∑ i ∈ S, a i * x i)
    (err : ∑ i ∈ S, (a i + L * t i)^2 / n i < 27 * L^2) : False := by
  let d : ℝ := 27 / 81
  have hd : 0 < d := by norm_num [d]
  refine exclusion S x (fun i => d * n i) a t L
    (fun i h => mul_pos hd (pos i h)) hL trace ?_ forms ?_
  swap
  · have h : ∑ i ∈ S, (a i + L * t i)^2 / (d * n i) =
        (∑ i ∈ S, (a i + L * t i)^2 / n i) / d := by
      rw [div_eq_mul_inv _ d, sum_mul]
      exact sum_congr rfl (fun i _ => by rw [div_mul_eq_div_div_swap, div_eq_mul_inv _ d])
    rw [h, div_lt_iff₀ hd]
    dsimp [d]
    linarith only [err]
  · simp only [mul_assoc, ← mul_sum]
    have h := mul_le_mul_of_nonneg_left norm hd.le
    dsimp [d] at h ⊢
    linarith only [h]

end
end Q733.FourCopies
