import Matching

/-! Existence and pair invariance of the local ground sector. -/

noncomputable section
open scoped ComplexConjugate
open Finset
namespace InitialPower

variable {m : ℕ} {E F J : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

def localH (R : Fin m → E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (↑(Real.sqrt 2) : ℂ) • ∑ k, R k

def ground (R : Fin m → E →ₗ[ℂ] E) : Submodule ℂ E :=
  LinearMap.ker (localH R + (energy m : ℂ) • LinearMap.id)

variable {R Y : Fin m → E →ₗ[ℂ] E}

theorem ground_iff (x : E) :
    x ∈ ground R ↔ localH R x = -(energy m : ℂ) • x := by
  rw [ground, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, neg_smul, eq_neg_iff_add_eq_zero]

theorem localH_square (h : Clifford R) (x : E) :
    localH R (localH R x) = (energy m : ℂ) ^ 2 • x := by
  have hd := sum_diagonal (fun i j => R j (R i x)) x
    (fun i => h.square i x) (fun i j hij => h.anti j i hij.symm x)
  have he : energy m ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt (by positivity)
  simp only [localH, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, ← smul_sum]
  rw [hd, Fintype.card_fin, smul_smul, ← Complex.ofReal_mul, ← sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), smul_smul, ← Complex.ofReal_pow, he,
    Complex.ofReal_mul, Complex.ofReal_natCast]

theorem Matching.local_anti (h : Matching R Y) (i : Fin m) (x : E) :
    localH R (localTerm R Y i x) = -localTerm R Y i (localH R x) := by
  have hh (k : Fin m) : R k (localTerm R Y i x) = -localTerm R Y i (R k x) := by
    simp only [localTerm, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
    by_cases hk : k = i
    · subst k
      rw [h.stars.square, h.flip i (R i x), h.stars.square, smul_neg, neg_neg]
    · rw [h.stars.anti k i hk, h.off k i hk, smul_neg]
  simp only [localH, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, hh,
    sum_neg_distrib, smul_neg]

theorem Matching.ground_pairs (h : Matching R Y) (i j : Fin m) (x : E) (hx : x ∈ ground R) :
    localTerm R Y i (localTerm R Y j x) ∈ ground R := by
  rw [ground_iff] at hx ⊢
  rw [h.local_anti, h.local_anti, hx, map_smul, map_neg, map_smul, neg_neg]

theorem Matching.ground_exists [NeZero m] [Nontrivial E] (h : Matching R Y) :
    ∃ x ∈ ground R, x ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  by_cases hz : (energy m : ℂ) • u - localH R u = 0
  · have hp := (sub_eq_zero.mp hz).symm
    refine ⟨localTerm R Y 0 u, ?_, ?_⟩
    · rw [ground_iff, h.local_anti, hp, map_smul, neg_smul]
    · intro hh
      apply hu
      rw [← h.clifford.square 0 u, hh, map_zero]
  · refine ⟨_, ?_, hz⟩
    rw [ground_iff, map_sub, map_smul, localH_square h.stars, neg_smul, smul_sub, smul_smul,
      sq, neg_sub]

theorem Actions.lift_ground {G : Fin m → F →ₗ[ℂ] F}
    {t : E →ₗ[ℂ] F →ₗ[ℂ] J} {H C : J →ₗ[ℂ] J} (a : Actions R Y G t H C)
    (x : E) (hx : x ∈ ground R) (y : F) :
    H (t x y) = -(energy m : ℂ) • t x y := by
  have hh : H (t x y) = t (localH R x) y := by
    rw [a.battery]
    simp only [localH, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  rw [hh, (ground_iff x).mp hx, map_smul, LinearMap.smul_apply]

end InitialPower
