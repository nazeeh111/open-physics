import CQC.Born
import CQC.Measurement

/-! A quantitative uncertainty bound for the two compressed measurements.
Every pair of binary projective bases with squared overlaps bounded by
2/3 has one readout with both probabilities at least 9/100. -/

noncomputable section
namespace CQC.Cap
open Finset
open scoped InnerProductSpace ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem two_rays {q r b : E} (hq : ‖q‖=1) (hr : ‖r‖=1) (hb : ‖b‖=1)
    (h : ‖⟪q,r⟫_ℂ‖^2 ≤ 2/3) :
    ‖⟪q,b⟫_ℂ‖^2+‖⟪r,b⟫_ℂ‖^2 ≤ 91/50 := by
  let u := ⟪q,b⟫_ℂ
  let v := ⟪r,b⟫_ℂ
  let w := u • q + v • r
  have hx : ‖⟪q,r⟫_ℂ‖ ≤ 41/50 := by nlinarith
  have h1 : ⟪w,b⟫_ℂ = ((‖u‖^2+‖v‖^2 : ℝ) : ℂ) := by
    simp only [w,inner_add_left,inner_smul_left,Complex.ofReal_add,Complex.ofReal_pow]
    change conj u * u + conj v * v = _
    rw [Complex.conj_mul',Complex.conj_mul']
  have h2 : ‖u‖^2+‖v‖^2 ≤ ‖w‖ := by
    have hn : ‖⟪w,b⟫_ℂ‖ ≤ ‖w‖ * ‖b‖ := norm_inner_le_norm w b
    rw [hb,mul_one,h1,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hn
    exact hn
  have h3 : (⟪u • q,v • r⟫_ℂ).re ≤ ‖u‖*‖v‖*(41/50) := by
    refine le_trans (Complex.re_le_norm _) ?_
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have h4 : ‖w‖^2 ≤ (91/50)*(‖u‖^2+‖v‖^2) := by
    unfold w
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, hq, hr, mul_one, mul_one]
    change ‖u‖^2 + 2 * (⟪u • q,v • r⟫_ℂ).re + ‖v‖^2 ≤ _
    nlinarith [sq_nonneg (‖u‖-‖v‖)]
  change ‖u‖^2+‖v‖^2 ≤ 91/50
  nlinarith [pow_le_pow_left₀ (by positivity) h2 2]

def weight {I : Type*} [Fintype I] (Q : OrthonormalBasis (Fin 2) ℂ E)
    (V : OrthonormalBasis I ℂ E) (p : I → ℝ) (i : Fin 2) : ℝ :=
  ∑ j, p j * ‖⟪Q i,V j⟫_ℂ‖^2

theorem cap_basis {I : Type*} [Fintype I] (Q R : OrthonormalBasis (Fin 2) ℂ E)
    (V : OrthonormalBasis I ℂ E) {p : I → ℝ} (hp : ∀ j, 0 ≤ p j)
    (ht : ∑ j, p j = 1) (hm : ∀ i k, ‖⟪Q i,R k⟫_ℂ‖^2 ≤ 2/3) :
    (∀ i, 9/100 ≤ weight Q V p i) ∨ (∀ i, 9/100 ≤ weight R V p i) := by
  have hpair (i k : Fin 2) : weight Q V p i + weight R V p k ≤ 91/50 := by
    unfold weight
    rw [← sum_add_distrib]
    have h : (∑ j, p j * (91/50)) = 91/50 := by rw [← sum_mul, ht, one_mul]
    refine le_trans (sum_le_sum ?_) h.le
    intro j _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (two_rays (Q.orthonormal.1 i) (R.orthonormal.1 k) (V.orthonormal.1 j) (hm i k)) (hp j)
  have hsum (M : OrthonormalBasis (Fin 2) ℂ E) :
      weight M V p 0 + weight M V p 1 = 1 := by
    rw [← Fin.sum_univ_two (weight M V p)]
    unfold weight
    rw [sum_comm]
    simp only [← mul_sum, M.sum_sq_norm_inner, V.orthonormal.1, one_pow, mul_one, ht]
  by_contra! h
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
  have hq := hsum Q
  have hr := hsum R
  fin_cases i <;> fin_cases j <;> norm_num at hi hj <;>
    linarith only [hi,hj,hq,hr,hpair 0 0,hpair 0 1,hpair 1 0,hpair 1 1]

theorem conditional_cap {I : Type*} [Fintype I] {p f : I → ℝ}
    (hp : ∀ i, 9/100 ≤ p i) (hf : ∀ i, f i ≤ 1)
    (ht : ∑ i, p i = 1) (hr : 180/181 ≤ ∑ i, p i * f i) :
    ∀ i, 93/100 < f i := by
  intro i
  have hn (j : I) : 0 ≤ p j * (1-f j) := mul_nonneg (by linarith [hp j]) (by linarith [hf j])
  have h := single_le_sum (s := univ) (f := fun j => p j*(1-f j)) (fun j _ => hn j) (mem_univ i)
  simp only [mul_sub, mul_one, sum_sub_distrib, ht] at h
  nlinarith [mul_le_mul_of_nonneg_right (hp i) (sub_nonneg.mpr (hf i))]

end CQC.Cap
