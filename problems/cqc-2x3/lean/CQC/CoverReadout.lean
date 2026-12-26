import CQC.CoverCoordinates
import CQC.RecoveryEnsemble
import CQC.Pinch

/-! Exact information loss for reading a pinched reference in any basis.
At equality, any choice of the likelihood on null outcomes gives the
same left and right multiplication identities. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- N is obtained from M by dephasing in some eigenbasis of N. -/
def Pinched (M N : Mat ι) := ∃ V : Frame ι, Resolves N V (observed V M)

def likelihood (Q : Frame ι) (w : ι → ℝ) := inFrame Q (diagR w)

theorem likelihood_resolves (Q : Frame ι) (w : ι → ℝ) :
    Resolves (likelihood Q w) Q w := coordinates_inFrame _ _

theorem inFrame_psd (U : Frame ι) {M : Mat ι} (hm : M.PosSemidef) :
    (inFrame U M).PosSemidef := hm.mul_mul_conjTranspose_same _

theorem pinched_psd {M N : Mat ι} (hm : M.PosSemidef) (h : Pinched M N) :
    N.PosSemidef := by
  obtain ⟨V,hv⟩ := h
  rw [← inFrame_coordinates V N, show coordinates V N = _ from hv]
  exact inFrame_psd V (posSemidef_diagonal_iff.mpr fun i =>
    Complex.le_def.mpr ⟨observed_nonneg V hm i, rfl⟩)

theorem diagonal_ratio {Q : Frame ι} {M N : Mat ι} {w : ι → ℝ}
    (hw : ∀ i j, coordinates Q M i j = (w i : ℂ) * coordinates Q N i j ∧
      coordinates Q M i j = (w j : ℂ) * coordinates Q N i j) :
    M = likelihood Q w * N ∧ M = N * likelihood Q w := by
  have h : coordinates Q (likelihood Q w) = diagR w := likelihood_resolves _ _
  constructor
  · apply coordinates_injective Q
    rw [coordinates_mul, h]
    ext i j : 1
    rw [diagR, diagonal_mul]
    exact (hw i j).1
  · apply coordinates_injective Q
    rw [coordinates_mul, h]
    ext i j : 1
    rw [diagR, mul_diagonal, mul_comm]
    exact (hw i j).2

variable [Nonempty ι]

theorem vacant_row {N : Mat ι} {Q : Frame ι} (hn : N.PosSemidef)
    {i : ι} (hi : observed Q N i = 0) (j : ι) :
    coordinates Q N i j = 0 ∧ coordinates Q N j i = 0 := by
  obtain ⟨V,l,hv,hl⟩ := state_spectrum hn
  rw [← born_observed hv] at hi
  have h (k : ι) : l k = 0 ∨ ⟪frameONB Q i,frameONB V k⟫_ℂ = 0 := by
    have h0 := (sum_eq_zero_iff_of_nonneg (s := (univ : Finset ι))
      (fun r _ => mul_nonneg (hl r) (sq_nonneg ‖⟪frameONB Q i,frameONB V r⟫_ℂ‖))).mp hi k
      (mem_univ _)
    simpa only [mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] using h0
  rw [← spectral_entry hv, ← spectral_entry hv]
  constructor
  · apply sum_eq_zero
    intro k _
    rcases h k with h0|h0 <;> simp [h0]
  · apply sum_eq_zero
    intro k _
    rw [← inner_conj_symm (frameONB V k) (frameONB Q i)]
    rcases h k with h0|h0 <;> simp [h0]

theorem extend_ratio {M N : Mat ι} {Q : Frame ι} {w : ι → ℝ}
    (hn : N.PosSemidef) (hw : ∀ i, observed Q M i = w i * observed Q N i)
    (hr : ∀ i j, coordinates Q M i j =
        ((observed Q M i / observed Q N i : ℝ) : ℂ) * coordinates Q N i j ∧
      coordinates Q M i j =
        ((observed Q M j / observed Q N j : ℝ) : ℂ) * coordinates Q N i j) :
    M = likelihood Q w * N ∧ M = N * likelihood Q w := by
  apply diagonal_ratio
  intro i j
  constructor
  · rw [(hr i j).1]
    by_cases h : observed Q N i = 0
    · rw [(vacant_row hn h j).1, mul_zero, mul_zero]
    rw [hw, mul_div_cancel_right₀ _ h]
  · rw [(hr i j).2]
    by_cases h : observed Q N j = 0
    · rw [(vacant_row hn h i).2, mul_zero, mul_zero]
    rw [hw, mul_div_cancel_right₀ _ h]

theorem pinched_information {M N : Mat ι} (hm : M.PosSemidef) (h : Pinched M N)
    (Q : Frame ι) :
    classicalD (observed Q M) (observed Q N) / Real.log 2 ≤ vonNeumann N - vonNeumann M ∧
    (vonNeumann N - vonNeumann M ≤ classicalD (observed Q M) (observed Q N) / Real.log 2 →
      ∀ w : ι → ℝ, (∀ i, observed Q M i = w i * observed Q N i) →
        M = likelihood Q w * N ∧ M = N * likelihood Q w) := by
  have hn := pinched_psd hm h
  obtain ⟨V,hv⟩ := h
  obtain ⟨U,l,hu,hl⟩ := state_spectrum hm
  have hp := observed_nonneg V hm
  have hs : Supported (frameONB U) (frameONB V) l (observed V M) := by
    rw [← born_observed hu]
    exact Pinch.supports _ _ hl
  have hy : quantumD (frameONB U) (frameONB V) l (observed V M) / Real.log 2 =
      vonNeumann N - vonNeumann M := by
    rw [entropy_eq hn.isHermitian hv, entropy_eq hm.isHermitian hu, bits, bits,
      ← sub_div, ← born_observed hu, relative_pinching]
  have logpos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [← hy, ← born_observed hu Q, ← born_observed hv Q]
  constructor
  · exact div_le_div_of_nonneg_right
      (measurement_dpi _ (frameONB U).orthonormal _ hl hp hs) logpos.le
  intro hz w hw
  have e := Recovery.measurement_equality (frameONB Q) (frameONB U) (frameONB V)
    hl hp hs ((div_le_div_iff_of_pos_right logpos).mp hz)
  rw [born_observed hu, born_observed hv] at hw
  apply extend_ratio hn hw
  intro i j
  have hh := e i j
  rw [born_observed hu, born_observed hv] at hh
  rw [← spectral_entry hu, ← spectral_entry hv]
  exact hh

end CQC.Cover.Physical
