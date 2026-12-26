import CQC.CoverUniformPlane

/-! Reflection, interchange of axes, and summation over the measured columns. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

/-- Affine support with a remainder that treats the two axes symmetrically. -/
def Strong (x z : ℝ) : Prop := ∃ p q : ℝ, ∀ u v : ℝ, u^2+v^2 ≤ 1 →
  surface x z + p*(u-x) + q*(v-z) +
    2/100000000000000 * crossed x z (u-x) (v-z) ≤ surface u v

variable {x z a b : ℝ}

theorem Strong.rev (h : Strong x z) : Strong z x := by
  obtain ⟨p,q,e⟩ := h
  refine ⟨q,p,fun u v d => ?_⟩
  have he := e v u (by rwa [add_comm])
  rw [surface_swap x,surface_swap v] at he
  unfold crossed at he ⊢
  linarith only [he]

theorem Strong.reflect (h : Strong x z) : Strong (-x) z := by
  obtain ⟨p,q,e⟩ := h
  refine ⟨-p,q,fun u v d => ?_⟩
  have he := e (-u) v (by rwa [neg_sq])
  have g (s t : ℝ) : surface (-s) t = surface s t := by
    rw [surface,surface,neg_sq,g_swap]
  rw [g] at he ⊢
  unfold crossed at he ⊢
  linarith only [he]

theorem Strong.of_abs (h : Strong |x| |z|) : Strong x z := by
  have step {s t : ℝ} (h : Strong |s| t) : Strong s t := by
    rcases le_total 0 s with a|a
    · rwa [abs_of_nonneg a] at h
    rw [abs_of_nonpos a] at h
    simpa using h.reflect
  exact (step (step h).rev).rev

theorem strong_of_sorted (h : Margin.margin a b)
    (hx : a ≤ min |x| |z|) (hz : b ≤ max |x| |z|) (hd : x^2+z^2 < 1) :
    Strong x z := by
  apply Strong.of_abs
  have g {s t : ℝ} (ha : a ≤ s) (hb : b ≤ t) (he : s^2+t^2 < 1) : Strong s t :=
    ⟨slope (s^2+t^2) s,slope (s^2+t^2) t,quantitative_support h ha hb he⟩
  rcases le_total |x| |z| with t|t
  · rw [min_eq_left t] at hx
    rw [max_eq_right t] at hz
    exact g hx hz (by rwa [sq_abs,sq_abs])
  rw [min_eq_right t] at hx
  rw [max_eq_left t] at hz
  exact (g hx hz (by rwa [sq_abs,sq_abs,add_comm])).rev

open Finset
variable {ι : Type*} [Fintype ι] {p u v : ι → ℝ}

theorem strong_sum (h : Strong x z) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hu : ∑ i, p i * u i = x) (hv : ∑ i, p i * v i = z)
    (hd : ∀ i, u i ^ 2 + v i ^ 2 ≤ 1) :
    2/100000000000000 * (z^2 * ((∑ i, p i * u i ^ 2) - x^2)) ≤
      (∑ i, p i * surface (u i) (v i)) - surface x z := by
  obtain ⟨a,b,g⟩ := h
  have f (i : ι) :
      p i * surface x z + a * (p i * u i - p i*x) + b * (p i * v i - p i*z) +
      (2/100000000000000 * z^2) *
        (p i * u i^2 - 2*x*(p i * u i) + p i*x^2) ≤ p i * surface (u i) (v i) := by
    have ht := mul_le_mul_of_nonneg_left (g _ _ (hd i)) (hp i)
    unfold crossed at ht
    linarith only [ht,mul_nonneg (hp i) (mul_nonneg (sq_nonneg x) (sq_nonneg (v i-z)))]
  have he := sum_le_sum (s := univ) (fun i _ => f i)
  simp only [sum_add_distrib,← mul_sum, sum_sub_distrib,← sum_mul,hm,hu,hv] at he
  linarith only [he]

end CQC.Cover.Support
