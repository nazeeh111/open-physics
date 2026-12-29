import Paired
import Ground
import Selection

/-! Exact product optimum in the normalized matching model. -/

noncomputable section
open scoped ComplexConjugate
open Finset
namespace InitialPower

variable {m : ℕ} {E F J : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

private theorem unit_scale (x : E) (hx : x ≠ 0) : ‖(‖x‖ : ℂ)⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem both_directions {b : Fin m → E} {g : Fin m → F}
    (hp : ∀ i, i < i.rev → ∃ s : ℂ, (s = Complex.I ∨ s = -Complex.I) ∧
      b i = s • b i.rev ∧ g i = conj s • g i.rev) : Paired b g := by
  intro i hi
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact hp i hlt
  · obtain ⟨s, hs, hb, hg⟩ := hp i.rev (by rw [Fin.rev_rev]; exact hgt)
    rw [Fin.rev_rev] at hb hg
    refine ⟨conj s, ?_, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> simp
    · rw [hb, smul_smul]
      rcases hs with rfl | rfl <;> simp
    · rw [hg, smul_smul]
      rcases hs with rfl | rfl <;> simp

variable [NeZero m] [Nontrivial E] [Nontrivial F]
  {R Y : Fin m → E →ₗ[ℂ] E} {G : Fin m → F →ₗ[ℂ] F}
  {t : E →ₗ[ℂ] F →ₗ[ℂ] J} {H C : J →ₗ[ℂ] J}

/-- Construct unit vectors with opposite pair phases, leaving a possible
central unpaired index unconstrained. -/
theorem paired_ground_exists (h : Matching R Y) (hG : Clifford G) :
    ∃ x ∈ ground R, ‖x‖ = 1 ∧ ∃ y, ‖y‖ = 1 ∧
      Paired (fun i => localTerm R Y i x) (fun i => G i y) := by
  obtain ⟨x₀, hx₀, hn₀⟩ := h.ground_exists
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : F)
  let S : Finset (Fin m) := univ.filter (fun i => i < i.rev)
  obtain ⟨x, hx, hn, y, hy, hp⟩ := select_pairs h.clifford hG (ground R) h.ground_pairs
    x₀ hx₀ hn₀ y₀ hy₀ S (fun i hi => (mem_filter.mp hi).2)
  refine ⟨_, (ground R).smul_mem (‖x‖ : ℂ)⁻¹ hx, unit_scale x hn, _, unit_scale y hy, ?_⟩
  apply both_directions
  intro i hi
  obtain ⟨s, hs, h1, h2⟩ := hp i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  refine ⟨s, hs, ?_, ?_⟩
  · rw [map_smul, map_smul, h1, smul_comm]
  · rw [map_smul, map_smul, h2, smul_comm]

/-- Sharp product transfer fraction for every positive number of labels.
Both the upper bound and its attainment are part of IsGreatest. -/
theorem matching_product_max (h : Matching R Y) (hG : Clifford G) (a : Actions R Y G t H C) :
    IsGreatest {w : ℝ | ∃ x : E, ∃ y : F, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      H (t x y) = -(energy m : ℂ) • t x y ∧
      ‖upper m H (C (t x y))‖ ^ 2 / (m : ℝ) = w}
      (((m : ℝ) + 2 * (↑(m / 2) : ℝ)) / (m : ℝ) ^ 2) := by
  constructor
  · obtain ⟨x, hx, hn, y, hy, hp⟩ := paired_ground_exists h hG
    have hg := a.lift_ground x hx y
    exact ⟨x, y, hn, hy, hg, paired_transfer h hG a x y hn hy hg hp⟩
  · rintro w ⟨x, y, hx, hy, hg, rfl⟩
    have hg' : H (t x y) = -(energy (Fintype.card (Fin m)) : ℂ) • t x y := by simpa using hg
    simpa using matching_product_bound h hG a x y hx hy hg'

end InitialPower
