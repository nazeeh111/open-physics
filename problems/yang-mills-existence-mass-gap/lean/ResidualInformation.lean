import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite implications used in the exterior information comparison.
The probability model, existence of transfer operators and convergence
of conditional entropies are assumptions of the paper, not Lean axioms.
The first lemma also supplies the finite spectral-array Cauchy inequality
underlying the signed row estimate for local comparison.
-/

namespace ResidualInformation

/-- Consecutive nonnegative spectral moments of two different operators.
The overlap weights may contain zeros. The time exponents are in steps. -/
theorem row_moments {ι : Type} (S : Finset ι) (w α τ : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (ha : ∀ i ∈ S, 0 ≤ α i)
    (ht : ∀ i ∈ S, 0 ≤ τ i) (k r d : ℕ) :
    (∑ i ∈ S, w i * α i^(k+1) * τ i^(r+d))^2 ≤
      (∑ i ∈ S, w i * α i^k * τ i^(r+d+d)) *
      ∑ i ∈ S, w i * α i^(k+2) * τ i^r := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul S ?_ ?_ ?_
  · intro i hi
    exact mul_nonneg (mul_nonneg (hw i hi) (pow_nonneg (ha i hi) _))
      (pow_nonneg (ht i hi) _)
  · intro i hi
    exact mul_nonneg (mul_nonneg (hw i hi) (pow_nonneg (ha i hi) _))
      (pow_nonneg (ht i hi) _)
  · intro i _
    simp only [pow_add]
    ring

/-- A nonnegative affinity sum bounded by the product of square root
marginals. This is the finite-dimensional ground-eigenvalue step. -/
theorem affinity (numerator Z top : ℝ)
    (h : |numerator| ≤ top) (hz : 0 < Z) :
    numerator^2 / Z ≤ top^2 / Z := by
  have h1 := abs_le.mp h
  have h2 : 0 ≤ top+numerator := by linarith only [h1.1]
  have h3 : numerator^2 ≤ top^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1.2) h2]
  exact div_le_div_of_nonneg_right h3 hz.le

/-- The finite tile lower bound uses entropy per volume in both directions. -/
theorem tile (h e U E v : ℝ) (hv : 0 < v) (hU : h ≤ U/v) (hE : E/v ≤ e) :
    v*(h-e) ≤ U-E := by
  nlinarith only [(le_div_iff₀ hv).mp hU, (div_le_iff₀ hv).mp hE]

/-- Resolution equality from the cofinal comparisons with vanishing errors. -/
theorem resolution (X Y : ℕ → ℝ) (S T : ℝ)
    (sx : ∀ i, X i ≤ S) (ty : ∀ i, Y i ≤ T)
    (smin : ∀ b, (∀ i, X i ≤ b) → S ≤ b)
    (tmin : ∀ b, (∀ i, Y i ≤ b) → T ≤ b)
    (forward : ∀ j, ∃ i, Y j ≤ X i)
    (back : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ j, X i ≤ Y j + ε) :
    S = T := by
  apply le_antisymm
  · apply smin
    intro i
    by_contra h
    have hh := lt_of_not_ge h
    obtain ⟨j,hj⟩ := back i ((X i-T)/2) (by linarith)
    linarith only [hj, ty j, hh]
  · apply tmin
    intro j
    obtain ⟨i,hi⟩ := forward j
    exact hi.trans (sx i)

/-- Combining row tests with the logarithmic moment inequality. -/
theorem row_entropy (f logRefs logMoment short long K : ℝ) (m : ℕ)
    (hvar : f/2 ≤ K + logMoment)
    (hm : logMoment ≤ m*short/2 - long + logRefs/2) :
    f-logRefs ≤ 2*K + m*short - 2*long := by
  linarith only [hvar, hm]

/-- The exact finite bound for all complete rows before taking any limits.
Here a is the number of complete tile intervals along an axis and L is
the tile side. The log trace per spatial volume is φ. -/
theorem full_rows (a L P T m δ cost loss φ : ℝ)
    (ht : 0 < T) (hp : 0 < P) (hm : 0 < m)
    (hz : (a*L/T)*(a*L)^3*δ ≤
      2*(cost+P^4*loss) + m*P^3*φ) :
    (a*L/(m*T))*(a*L/P)^3*δ ≤ φ + (2*P/m)*(cost/P^4+loss) := by
  have eqL : (a*L/(m*T))*(a*L/P)^3*δ * (m*P^3) =
      (a*L/T)*(a*L)^3*δ := by
    field_simp
    ring
  have eqR : (φ + (2*P/m)*(cost/P^4+loss))*(m*P^3) =
      2*(cost+P^4*loss) + m*P^3*φ := by
    field_simp
    ring
  exact le_of_mul_le_mul_right (by rw [eqL, eqR]; exact hz) (by positivity)

end ResidualInformation

#print axioms ResidualInformation.row_moments
#print axioms ResidualInformation.affinity
#print axioms ResidualInformation.tile
#print axioms ResidualInformation.resolution
#print axioms ResidualInformation.row_entropy
#print axioms ResidualInformation.full_rows
