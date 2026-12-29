import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Ground-sector transfer and the parity-sensitive product bound for a matching charger. -/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate
open Matrix Finset

namespace InitialPower

section Skew

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Contractivity on real vectors, in squared Euclidean norm. -/
def Contractive (U : Matrix ι ι ℝ) : Prop :=
  ∀ a : ι → ℝ, (∑ i, (U *ᵥ a) i ^ 2) ≤ ∑ i, a i ^ 2

/-- Subtracting the component parallel to a kernel vector preserves the image.
This gives the missing unit in odd dimension without using singular values. -/
private theorem column_bound (U : Matrix ι ι ℝ) (hu : Contractive U)
    (z : ι → ℝ) (hz : U *ᵥ z = 0) (hs : 0 < ∑ j, z j ^ 2) (i : ι) :
    (∑ j, U j i ^ 2) ≤ 1 - z i ^ 2 / (∑ j, z j ^ 2) := by
  let c := z i / (∑ j, z j ^ 2)
  have h := hu (Pi.single i 1 - c • z)
  rw [mulVec_sub, mulVec_smul, hz, smul_zero, sub_zero, mulVec_single_one] at h
  refine h.trans_eq ?_
  calc
    _ = ∑ j, ((if j = i then (1 - 2 * c * z j) else 0) + c ^ 2 * z j ^ 2) := by
      apply sum_congr rfl
      intro j _
      simp only [Pi.sub_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), ← mul_sum]
      dsimp [c]
      field_simp [hs.ne']
      ring

/-- The squared Frobenius norm of a real skew contraction is bounded by
twice the integer part of half the dimension. -/
theorem skew_bound (U : Matrix ι ι ℝ) (hsk : Uᵀ = -U) (hu : Contractive U) :
    (∑ i, ∑ j, U i j ^ 2) ≤ (2 : ℝ) * (↑(Fintype.card ι / 2) : ℝ) := by
  rw [sum_comm]
  rcases Nat.even_or_odd (Fintype.card ι) with he | ho
  · have ht : 2 * (Fintype.card ι / 2) = Fintype.card ι := by
      obtain ⟨k, hk⟩ := he
      omega
    have hr : (2 : ℝ) * (↑(Fintype.card ι / 2) : ℝ) = ↑(Fintype.card ι) := by
      exact_mod_cast ht
    rw [hr]
    calc
      _ ≤ ∑ _ : ι, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        have h := hu (Pi.single i 1)
        rw [mulVec_single_one] at h
        simpa [Pi.single_apply, ite_pow] using h
      _ = _ := by simp
  · have ht : 2 * (Fintype.card ι / 2) + 1 = Fintype.card ι := by
      obtain ⟨k, hk⟩ := ho
      omega
    have hr : (2 : ℝ) * (↑(Fintype.card ι / 2) : ℝ) + 1 = ↑(Fintype.card ι) := by
      exact_mod_cast ht
    have hd := U.det_transpose
    rw [hsk, det_neg, ho.neg_one_pow] at hd
    have hd0 : U.det = 0 := by linarith
    obtain ⟨z, hn, hz⟩ := exists_mulVec_eq_zero_iff.mpr hd0
    have hs : 0 < ∑ j, z j ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
        by_contra! h
        exact hn (funext h)
      exact sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
    calc
      _ ≤ ∑ i, (1 - z i ^ 2 / (∑ j, z j ^ 2)) := sum_le_sum fun i _ =>
        column_bound U hu z hz hs i
      _ = _ := by
        rw [sum_sub_distrib, ← sum_div, div_self hs.ne', sum_const, card_univ, nsmul_eq_mul]
        linarith

end Skew

section Gram

variable {ι E F J : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- The real parts of the Gram matrix form the identity. -/
def RealON (x : ι → E) : Prop :=
  ∀ i j, (⟪x i, x j⟫_ℂ).re = if i = j then 1 else 0

/-- The imaginary part of the Gram matrix. The two factors use the same sign. -/
def gram (x : ι → E) : Matrix ι ι ℝ := Matrix.of fun i j => (⟪x i, x j⟫_ℂ).im

omit [Fintype ι] [DecidableEq ι] in
theorem gram_skew (x : ι → E) : (gram x)ᵀ = -gram x := by
  ext i j
  change (⟪x j, x i⟫_ℂ).im = -(⟪x i, x j⟫_ℂ).im
  rw [← inner_conj_symm, Complex.conj_im]

private def combine (x : ι → E) (a : ι → ℝ) := ∑ i, (a i : ℂ) • x i

private theorem norm_combine (x : ι → E) (hx : RealON x) (a : ι → ℝ) :
    ‖combine x a‖ ^ 2 = ∑ i, a i ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (⟪combine x a, combine x a⟫_ℂ).re = _
  unfold RealON at hx
  unfold combine
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hx]
  simp [mul_ite, sq]

theorem gram_contractive (x : ι → E) (hx : RealON x) : Contractive (gram x) := by
  intro a
  let b := gram x *ᵥ a
  have hi : (⟪combine x b, combine x a⟫_ℂ).im = ∑ i, b i ^ 2 := by
    unfold combine
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    apply sum_congr rfl
    intro i _
    calc
      _ = ∑ j, b i * ((⟪x i, x j⟫_ℂ).im * a j) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← mul_sum, sq]; rfl
  have hb := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) (combine x b) (combine x a)))
  rw [hi, ← norm_combine x hx b] at hb
  have hh : ‖combine x b‖ ≤ ‖combine x a‖ := by
    by_cases hz : ‖combine x b‖ = 0
    · rw [hz]
      exact norm_nonneg _
    · rw [sq] at hb
      exact le_of_mul_le_mul_left hb (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  change (∑ i, b i ^ 2) ≤ _
  rw [← norm_combine x hx b, ← norm_combine x hx a]
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

/-- The product bound for pure tensor vectors. Only their defining inner
product identity is required, so the tensor representation can be chosen freely. -/
theorem product_bound (x : ι → E) (y : ι → F) (z : ι → J) (hx : RealON x) (hy : RealON y)
    (hz : ∀ i j, ⟪z i, z j⟫_ℂ = ⟪x i, x j⟫_ℂ * ⟪y i, y j⟫_ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ (Fintype.card ι : ℝ) + 2 * (↑(Fintype.card ι / 2) : ℝ) := by
  have h₁ := skew_bound _ (gram_skew x) (gram_contractive x hx)
  have h₂ := skew_bound _ (gram_skew y) (gram_contractive y hy)
  have hn : 0 ≤ ∑ i, ∑ j, (gram x i j + gram y i j) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (⟪∑ i, z i, ∑ i, z i⟫_ℂ).re ≤ _
  unfold RealON at hx hy
  rw [sum_inner]
  simp only [inner_sum, Complex.re_sum, hz, Complex.mul_re, hx, hy]
  have hmain :
      (∑ i, ∑ j, ((if i = j then (1 : ℝ) else 0) * (if i = j then 1 else 0) -
        gram x i j * gram y i j)) = (Fintype.card ι : ℝ) - ∑ i, ∑ j, gram x i j * gram y i j := by
    simp [sum_sub_distrib, ite_mul]
  change (∑ i, ∑ j, ((if i = j then (1 : ℝ) else 0) * (if i = j then 1 else 0) -
    gram x i j * gram y i j)) ≤ _
  rw [hmain]
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum] at hn
  linarith

end Gram

section Operators

variable {ι E F J : Type*} [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- Hermitian involutions with pairwise anticommutation. -/
structure Clifford (A : ι → E →ₗ[ℂ] E) : Prop where
  hermitian : ∀ i u v, ⟪A i u, v⟫_ℂ = ⟪u, A i v⟫_ℂ
  square : ∀ i u, A i (A i u) = u
  anti : ∀ i j, i ≠ j → ∀ u, A i (A j u) = -A j (A i u)

theorem Clifford.realON {A : ι → E →ₗ[ℂ] E} (hA : Clifford A) (u : E) (hu : ‖u‖ = 1) :
    RealON (fun i => A i u) := by
  intro i j
  by_cases hi : i = j
  · subst j
    rw [if_pos rfl, hA.hermitian, hA.square, inner_self_eq_norm_sq_to_K]
    simp [hu]
  · rw [if_neg hi]
    have h : ⟪A i u, A j u⟫_ℂ = -conj ⟪A i u, A j u⟫_ℂ := by
      rw [inner_conj_symm, hA.hermitian, hA.anti i j hi, inner_neg_right,
        ← hA.hermitian]
    have hr := congrArg Complex.re h
    rw [Complex.neg_re, Complex.conj_re] at hr
    linarith

/-- Mathew's positive energy, with twice the number of matching edges as
the number of stars. -/
def energy (m : ℝ) : ℝ := Real.sqrt (2 * m)

/-- The upper spectral component for a Hamiltonian squaring to twice m. -/
def upper (m : ℝ) (H : J →ₗ[ℂ] J) (v : J) : J :=
  ((↑(2 * energy m) : ℂ)⁻¹) • (H v + (energy m : ℂ) • v)

theorem upper_eigen {m : ℝ} (hm : 0 ≤ m) (H : J →ₗ[ℂ] J)
    (hH : ∀ v, H (H v) = (↑(2 * m) : ℂ) • v) (v : J) :
    H (upper m H v) = (energy m : ℂ) • upper m H v := by
  have he : energy m ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hce : (energy m : ℂ) * (energy m : ℂ) = ↑(2 * m) := by
    rw [← Complex.ofReal_mul, ← sq, he]
  unfold upper
  rw [map_smul, map_add, map_smul, hH, smul_comm (energy m : ℂ), smul_add (energy m : ℂ),
    smul_smul (energy m : ℂ) (energy m : ℂ), hce, add_comm]

theorem upper_fixed {m : ℝ} (hm : 0 < m) (H : J →ₗ[ℂ] J) (v : J)
    (hv : H v = (energy m : ℂ) • v) : upper m H v = v := by
  have he : 0 < energy m := Real.sqrt_pos_of_pos (by positivity)
  have hne : (↑(2 * energy m) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  unfold upper
  rw [hv, ← add_smul, ← Complex.ofReal_add, ← two_mul, inv_smul_smul₀ hne]

/-- A pointwise commutator identity at the initial vector suffices for the
normalized transfer formula. No choice of spectral basis is needed. -/
theorem ground_transfer {m : ℝ} (hm : 0 < m) (H C : J →ₗ[ℂ] J) (g l : J)
    (hg : H g = -(energy m : ℂ) • g)
    (hcomm : Complex.I • (H (C g) - C (H g)) = (↑(2 * Real.sqrt 2) : ℂ) • l) :
    ‖upper m H (C g)‖ ^ 2 / m = ‖l‖ ^ 2 / m ^ 2 := by
  have he : 0 < energy m := Real.sqrt_pos_of_pos (by positivity)
  have hes : energy m ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  rw [hg, map_smul, neg_smul, sub_neg_eq_add] at hcomm
  have hn := congrArg norm hcomm
  rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Complex.norm_of_nonneg
    (by positivity : 0 ≤ 2 * Real.sqrt 2)] at hn
  unfold upper
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * energy m), hn,
    mul_pow, inv_pow, mul_pow, hes, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  ring

end Operators

section Product

variable {ι E F J : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- A product input across the two factors. The map t represents pure tensors.
The commutator hypothesis only needs to hold at this input. -/
theorem product_transfer
    (B : ι → E →ₗ[ℂ] E) (G : ι → F →ₗ[ℂ] F) (hB : Clifford B) (hG : Clifford G)
    (t : E → F → J)
    (ht : ∀ u v x y, ⟪t u v, t x y⟫_ℂ = ⟪u, x⟫_ℂ * ⟪v, y⟫_ℂ)
    (H C : J →ₗ[ℂ] J)
    (x : E) (y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hg : H (t x y) = -(energy (Fintype.card ι) : ℂ) • (t x y))
    (hcomm : Complex.I • (H (C (t x y)) - C (H (t x y))) =
      (↑(2 * Real.sqrt 2) : ℂ) • ∑ i, t (B i x) (G i y)) :
    ‖upper (Fintype.card ι) H (C (t x y))‖ ^ 2 / (Fintype.card ι : ℝ) ≤
      ((Fintype.card ι : ℝ) + 2 * (↑(Fintype.card ι / 2) : ℝ)) / (Fintype.card ι : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [ground_transfer hp H C _ _ hg hcomm]
  exact div_le_div_of_nonneg_right
    (product_bound _ _ _ (hB.realON x hx) (hG.realON y hy) (fun i j => ht _ _ _ _))
      (sq_nonneg _)

end Product

end InitialPower
