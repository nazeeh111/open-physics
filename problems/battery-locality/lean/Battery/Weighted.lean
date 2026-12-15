import Battery.Rounding

/-! # From the weighted scalar theorem to operator norms -/

noncomputable section
open Finset
open scoped Classical

namespace Battery.Fractional

variable {J ι E : Type*} [DecidableEq ι] [DecidableEq J] [Fintype J] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply the scalar result to one linear functional supporting the full vector sum. -/
theorem weighted (U : J → Finset ι) {k : ℝ} (hk : 1 ≤ k) (hu : ∀ j, ((U j).card : ℝ) ≤ k)
    (X : J → E) {B : ℝ} (hmatch : ∀ M : Finset J, (M : Set J).PairwiseDisjoint U →
      ‖∑ j ∈ M, X j‖ ≤ B)
    (S : Finset J) (hne : ∀ j ∈ S, (U j).Nonempty)
    (w : J → ℝ) (hw : ∀ j ∈ S, 0 ≤ w j)
    {g : ℝ} (hg : 0 < g) (hs : ∀ a, (∑ j ∈ S with a ∈ U j, w j) ≤ g) :
    ‖∑ j ∈ S, w j • X j‖ ≤ factor k * g * B := by
  let x := fun j => if j ∈ S then w j / g else 0
  have hx : x ∈ feasible U S := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      change 0 ≤ x j
      unfold x
      split
      · exact div_nonneg (hw _ ‹_›) hg.le
      · exact le_rfl
    · intro j
      change x j ≤ 1
      by_cases h : j ∈ S
      · obtain ⟨a, ha⟩ := hne j h
        rw [show x j = w j / g from if_pos h, div_le_iff₀ hg, one_mul]
        refine le_trans ?_ (hs a)
        exact single_le_sum (fun l hl => hw l (mem_filter.mp hl).1) (mem_filter.mpr ⟨h, ha⟩)
      · rw [show x j = 0 from if_neg h]
        exact zero_le_one
    · intro a
      have he : load U S a x = (∑ j ∈ S with a ∈ U j, w j) / g := by
        rw [load, div_eq_mul_inv, sum_mul]
        exact sum_congr rfl fun j h => by rw [← div_eq_mul_inv, show x j = w j / g from
          if_pos (mem_filter.mp h).1]
      rw [he, div_le_iff₀ hg, one_mul]
      exact hs a
  obtain ⟨L, hL, hnorm⟩ := exists_dual_vector'' ℝ (∑ j ∈ S, w j • X j)
  let a := fun j => L (X j)
  obtain ⟨M, _, hM, hr⟩ := round U hk hu S hne a x hx
  have hm : (∑ j ∈ M, a j) ≤ B := by
    unfold a
    rw [← map_sum]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
      ((L.le_of_opNorm_le hL _).trans (by simpa using hmatch M hM)))
  have heq : ‖∑ j ∈ S, w j • X j‖ = g * payoff S a x := by
    change L (∑ j ∈ S, w j • X j) = ‖∑ j ∈ S, w j • X j‖ at hnorm
    rw [← hnorm, map_sum, payoff, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [map_smul, smul_eq_mul, show x j = w j / g from if_pos hj,
      ← mul_assoc, mul_div_cancel₀ _ hg.ne']
  rw [heq]
  exact (mul_le_mul_of_nonneg_left
    (hr.trans (mul_le_mul_of_nonneg_left hm (factor_nonneg hk))) hg.le).trans_eq (by ring)

end Battery.Fractional
