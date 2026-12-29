import InitialPower

/-! Mathew's matching relations, with the action of each Hamiltonian on pure tensors. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Finset
namespace InitialPower

variable {ι E F J : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- R consists of normalized star pairs. Each Y commutes with the other
matching Paulis and flips its own star pair. -/
structure Matching (R Y : ι → E →ₗ[ℂ] E) : Prop where
  stars : Clifford R
  hermitian : ∀ i u v, ⟪Y i u, v⟫_ℂ = ⟪u, Y i v⟫_ℂ
  square : ∀ i u, Y i (Y i u) = u
  commute : ∀ i j u, Y i (Y j u) = Y j (Y i u)
  off : ∀ i j, i ≠ j → ∀ u, R i (Y j u) = Y j (R i u)
  flip : ∀ i u, R i (Y i u) = -Y i (R i u)

/-- The local involution Bᵢ = i RᵢYᵢ. -/
def localTerm (R Y : ι → E →ₗ[ℂ] E) (i : ι) : E →ₗ[ℂ] E :=
  Complex.I • (R i).comp (Y i)

theorem Matching.clifford {R Y : ι → E →ₗ[ℂ] E} (h : Matching R Y) :
    Clifford (localTerm R Y) where
  hermitian i u v := by
    simp only [localTerm, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [inner_smul_left, inner_smul_right, Complex.conj_I, h.stars.hermitian, h.hermitian,
      h.flip i v, inner_neg_right, mul_neg, neg_mul]
  square i u := by
    simp only [localTerm, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
    rw [h.flip i u, map_neg, h.square, map_neg, h.stars.square, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_neg]
  anti i j hij u := by
    simp only [localTerm, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
    rw [← h.off j i (Ne.symm hij), ← h.off i j hij, h.stars.anti i j hij,
      h.commute i j, smul_neg, smul_neg]

variable [Fintype ι]

/-- A finite sum of vector entries with an antisymmetric off-diagonal. -/
theorem sum_diagonal (d : ι → ι → J) (v : J)
    (h₁ : ∀ i, d i i = v) (h₂ : ∀ i j, i ≠ j → d i j = -d j i) :
    (∑ i, ∑ j, d i j) = (Fintype.card ι : ℂ) • v := by
  classical
  have hr (i : ι) : (∑ j, (d i j + d j i)) = (2 : ℂ) • v := by
    rw [sum_eq_single i]
    · rw [h₁, two_smul]
    · intro j _ hji
      rw [h₂ j i hji, add_neg_cancel]
    · simp
  have hp : (2 : ℂ) • (∑ i, ∑ j, d i j) = (2 : ℂ) • (Fintype.card ι : ℂ) • v := by
    conv_lhs =>
      rw [two_smul]
      arg 2
      rw [sum_comm]
    simp only [← sum_add_distrib, hr, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [smul_comm]
  exact smul_right_injective J (by norm_num : (2 : ℂ) ≠ 0) hp

/-- Pure tensor actions. No basis or dimensions are fixed. -/
structure Actions (R Y : ι → E →ₗ[ℂ] E) (G : ι → F →ₗ[ℂ] F)
    (t : E →ₗ[ℂ] F →ₗ[ℂ] J) (H C : J →ₗ[ℂ] J) : Prop where
  product : ∀ u v x y, ⟪t u v, t x y⟫_ℂ = ⟪u, x⟫_ℂ * ⟪v, y⟫_ℂ
  battery : ∀ x y, H (t x y) = (↑(Real.sqrt 2) : ℂ) • ∑ i, t (R i x) y
  charger : ∀ x y, C (t x y) = ∑ i, t (Y i x) (G i y)

variable {R Y : ι → E →ₗ[ℂ] E} {G : ι → F →ₗ[ℂ] F}
  {t : E →ₗ[ℂ] F →ₗ[ℂ] J} {H C : J →ₗ[ℂ] J}

theorem Actions.battery_square (a : Actions R Y G t H C) (h : Matching R Y) (x : E) (y : F) :
    H (H (t x y)) = (↑(2 * (Fintype.card ι : ℝ)) : ℂ) • t x y := by
  have hd := sum_diagonal (fun i j => t (R j (R i x)) y) (t x y)
    (fun i => by dsimp; rw [h.stars.square])
    (fun i j hij => by dsimp; rw [h.stars.anti j i (Ne.symm hij), map_neg, LinearMap.neg_apply])
  rw [a.battery, map_smul, map_sum]
  simp only [a.battery, ← smul_sum]
  rw [hd, smul_smul, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast]

theorem Actions.charger_square (a : Actions R Y G t H C) (h : Matching R Y) (hG : Clifford G)
    (x : E) (y : F) :
    C (C (t x y)) = (Fintype.card ι : ℂ) • t x y := by
  rw [a.charger, map_sum]
  simp only [a.charger]
  apply sum_diagonal
  · intro i
    rw [h.square, hG.square]
  · intro i j hij
    rw [h.commute j i, hG.anti j i (Ne.symm hij), map_neg]

theorem Actions.commutator (a : Actions R Y G t H C) (h : Matching R Y) (x : E) (y : F) :
    Complex.I • (H (C (t x y)) - C (H (t x y))) =
      (↑(2 * Real.sqrt 2) : ℂ) • ∑ i, t (localTerm R Y i x) (G i y) := by
  classical
  have hd (i : ι) :
      (∑ j, (t (R i (Y j x)) (G j y) - t (Y j (R i x)) (G j y))) =
        (2 : ℂ) • t (R i (Y i x)) (G i y) := by
    rw [sum_eq_single i]
    · have hi : Y i (R i x) = -R i (Y i x) := by rw [h.flip, neg_neg]
      rw [hi, map_neg, LinearMap.neg_apply, sub_neg_eq_add, two_smul]
    · intro j _ hji
      rw [h.off i j (Ne.symm hji), sub_self]
    · simp
  rw [a.charger, map_sum, a.battery x y, map_smul, map_sum]
  simp only [a.battery, a.charger, ← smul_sum]
  rw [← smul_sub, sum_comm]
  simp only [← sum_sub_distrib, hd, ← smul_sum, localTerm, LinearMap.smul_apply,
    LinearMap.comp_apply, map_smul]
  rw [smul_comm Complex.I, smul_comm Complex.I, smul_smul, ← Complex.ofReal_ofNat 2,
    ← Complex.ofReal_mul, mul_comm]

variable [DecidableEq ι] [Nonempty ι]

/-- The matching bound with no input commutator hypothesis. -/
theorem matching_product_bound (h : Matching R Y) (hG : Clifford G) (a : Actions R Y G t H C)
    (x : E) (y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hg : H (t x y) = -(energy (Fintype.card ι) : ℂ) • (t x y)) :
    ‖upper (Fintype.card ι) H (C (t x y))‖ ^ 2 / (Fintype.card ι : ℝ) ≤
      ((Fintype.card ι : ℝ) + 2 * (↑(Fintype.card ι / 2) : ℝ)) / (Fintype.card ι : ℝ) ^ 2 :=
  product_transfer _ _ h.clifford hG (fun u v => t u v) a.product H C x y hx hy hg
    (a.commutator h x y)

end InitialPower
