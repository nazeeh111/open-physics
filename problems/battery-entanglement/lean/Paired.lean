import Matching

/-! A sharpness criterion. Pair the first and last labels, then proceed inwards. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Finset
namespace InitialPower

variable {m : ℕ} {E F J : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- Opposite phase choices on disjoint pairs. For odd m the middle
label imposes no relation. -/
def Paired (x : Fin m → E) (y : Fin m → F) : Prop :=
  ∀ i, i ≠ i.rev → ∃ s : ℂ, (s = Complex.I ∨ s = -Complex.I) ∧
    x i = s • x i.rev ∧ y i = conj s • y i.rev

private theorem fixed_iff (i : Fin m) : i = i.rev ↔ 2 * i.val + 1 = m := by
  rw [Fin.ext_iff]
  change i.val = m - (i.val + 1) ↔ _
  omega

private theorem paired_count :
    (∑ i : Fin m, (if i = i.rev then (0 : ℝ) else 1)) = 2 * (↑(m / 2) : ℝ) := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨k, hk⟩ := he
    have hi (i : Fin m) : i ≠ i.rev := by rw [Ne, fixed_iff]; omega
    simp only [if_neg (hi _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast (show m = 2 * (m / 2) by omega)
  · obtain ⟨k, hk⟩ := ho
    let c : Fin m := ⟨k, by omega⟩
    have hi (i : Fin m) :
        (if i = i.rev then (0 : ℝ) else 1) = 1 - (if i = c then 1 else 0) := by
      have he : i = i.rev ↔ i = c := by
        rw [fixed_iff, Fin.ext_iff]
        change _ ↔ i.val = k
        omega
      simp only [he]
      split <;> simp
    simp only [hi, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have ht : (m : ℝ) = 2 * (↑(m / 2) : ℝ) + 1 := by
      exact_mod_cast (show m = 2 * (m / 2) + 1 by omega)
    linarith

private theorem realON_diag {x : Fin m → E} (hx : RealON x) (i : Fin m) :
    ⟪x i, x i⟫_ℂ = 1 := by
  apply Complex.ext
  · simpa using hx i i
  · rw [inner_self_eq_norm_sq_to_K]
    simp [sq, Complex.mul_im]

private theorem paired_off {x : Fin m → E} {y : Fin m → F}
    (hx : RealON x) (hp : Paired x y)
    (i j : Fin m) (hi : i ≠ i.rev) (hij : i ≠ j) (hr : i.rev ≠ j) :
    ⟪x i, x j⟫_ℂ = 0 := by
  obtain ⟨s, hs, ht, _⟩ := hp i hi
  have h := hx i j
  have k := hx i.rev j
  rw [if_neg hij, ht, inner_smul_left] at h
  rw [if_neg hr] at k
  rw [ht, inner_smul_left]
  suffices hz : ⟪x i.rev, x j⟫_ℂ = 0 by rw [hz, mul_zero]
  apply Complex.ext
  · exact k
  · rcases hs with rfl | rfl <;> simpa using h

/-- The paired vectors give the exact unnormalized product numerator.
In particular all unpaired correlations vanish as a consequence of the phases. -/
theorem paired_norm (x : Fin m → E) (y : Fin m → F) (z : Fin m → J)
    (hx : RealON x) (hy : RealON y) (hp : Paired x y)
    (hz : ∀ i j, ⟪z i, z j⟫_ℂ = ⟪x i, x j⟫_ℂ * ⟪y i, y j⟫_ℂ) :
    ‖∑ i, z i‖ ^ 2 = (m : ℝ) + 2 * (↑(m / 2) : ℝ) := by
  have hd (i j : Fin m) : (⟪z i, z j⟫_ℂ).re =
      (if i = j then (1 : ℝ) else 0) + (if i.rev = j then (if i = i.rev then 0 else 1) else 0) := by
    rw [hz]
    by_cases hij : i = j
    · subst j
      rw [realON_diag hx, realON_diag hy]
      by_cases hi : i = i.rev
      · rw [if_pos hi, if_pos hi.symm]
        simp
      · simp [Ne.symm hi]
    rw [if_neg hij]
    by_cases hr : i.rev = j
    · subst j
      obtain ⟨s, hs, hx', hy'⟩ := hp i hij
      rw [hx', hy', inner_smul_left, inner_smul_left, realON_diag hx, realON_diag hy]
      rcases hs with rfl | rfl <;> simp [hij]
    rw [if_neg hr]
    have he : ⟪x i, x j⟫_ℂ = 0 := by
      by_cases hi : i = i.rev
      · have hj : j ≠ j.rev := by
          rw [Ne, fixed_iff]
          rw [fixed_iff] at hi
          omega
        have hj' : j.rev ≠ i := by
          intro he
          apply hij
          calc
            i = i.rev := hi
            _ = j.rev.rev := by rw [he]
            _ = j := Fin.rev_rev _
        rw [← inner_conj_symm, paired_off hx hp j i hj (Ne.symm hij) hj', map_zero]
      · exact paired_off hx hp i j hi hij hr
    rw [he, zero_mul, Complex.zero_re, add_zero]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (⟪∑ i, z i, ∑ i, z i⟫_ℂ).re = _
  rw [sum_inner]
  simp only [inner_sum, Complex.re_sum, hd, sum_add_distrib, sum_ite_eq, mem_univ, if_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, paired_count]

/-- Opposite pair phases saturate the transfer bound. -/
theorem paired_transfer [NeZero m]
    {R Y : Fin m → E →ₗ[ℂ] E} {G : Fin m → F →ₗ[ℂ] F}
    {t : E →ₗ[ℂ] F →ₗ[ℂ] J} {H C : J →ₗ[ℂ] J}
    (h : Matching R Y) (hG : Clifford G) (a : Actions R Y G t H C)
    (x : E) (y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hg : H (t x y) = -(energy m : ℂ) • t x y)
    (hp : Paired (fun i => localTerm R Y i x) (fun i => G i y)) :
    ‖upper m H (C (t x y))‖ ^ 2 / (m : ℝ) =
      ((m : ℝ) + 2 * (↑(m / 2) : ℝ)) / (m : ℝ) ^ 2 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [ground_transfer hm H C _ _ hg (a.commutator h x y),
    paired_norm _ _ _ (h.clifford.realON x hx) (hG.realON y hy) hp (fun i j => a.product _ _ _ _)]

end InitialPower
