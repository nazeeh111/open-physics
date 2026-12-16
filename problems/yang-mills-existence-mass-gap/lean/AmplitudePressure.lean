import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite analytic steps from "A cubic lower bound for the Wilson thermal
trace in a mixture of vacuum phases". These proofs operate on the underlying
real Hilbert space, nonnegative scalar bounds and finite subsets of bins.
Phase matching, closure domains and the thermal preparation inequality
belong to the separate mathematical arguments.
-/

noncomputable section
namespace AmplitudePressure
open Finset
open scoped RealInnerProductSpace

/-- The aggregate tail budget uses one unit vector spread over orthogonal
spectral intervals. Neither bound depends on the cardinality of the bins. -/
theorem aggregate {ι : Type*} (s : Finset ι) (a b x : ι → ℝ) (M : ℝ)
    (hm : 0 ≤ M) (ha : ∑ i ∈ s, a i ^ 2 ≤ M^2)
    (hb : ∑ i ∈ s, b i ^ 2 ≤ 1)
    (hx : ∀ i ∈ s, x i ≤ a i * b i) :
    ∑ i ∈ s, x i ≤ M := by
  refine (sum_le_sum hx).trans ?_
  have hc := sum_mul_sq_le_sq_mul_sq s a b
  have hu : (∑ i ∈ s, a i * b i)^2 ≤ M^2 := by
    calc
      _ ≤ _ := hc
      _ ≤ M^2 * 1 := mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg M)
      _ = M^2 := mul_one _
  nlinarith

/-- The squared norm of one signed sum is at least the sum of squares.
This deterministic choice replaces averaging independent signs. -/
theorem sign_choice {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (f : ι → E) :
    ∃ z : ι → ℝ, (∀ i, |z i| = 1) ∧
       ∑ i ∈ s, ‖f i‖^2 ≤ ‖∑ i ∈ s, z i • f i‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz, hu⟩ := ih
    let v := ∑ j ∈ s, z j • f j
    have hs : ∃ c : ℝ, |c| = 1 ∧ ‖f i‖^2 + ‖v‖^2 ≤ ‖c • f i + v‖^2 := by
      rcases le_total 0 ⟪f i,v⟫ with hp | hn
      · refine ⟨1, abs_one, ?_⟩
        rw [one_smul, norm_add_sq_real]
        linarith
      · refine ⟨-1, by simp, ?_⟩
        rw [neg_one_smul, norm_add_sq_real, norm_neg, inner_neg_left]
        linarith
    obtain ⟨c, hc, hcv⟩ := hs
    let w : ι → ℝ := fun j => if j = i then c else z j
    refine ⟨w, fun j => ?_, ?_⟩
    · unfold w
      split
      · exact hc
      · exact hz j
    have hw : ∑ j ∈ s, w j • f j = v := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [w,hji]
    rw [sum_insert hi, sum_insert hi, hw, show w i = c by simp [w]]
    exact le_trans (add_le_add_left hu _) hcv

/-- Conversion of the filtered sum into total band weight. -/
theorem band_weight {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (γ M : ℝ) (hγ : 0 ≤ γ) (hM : 0 < M)
    (lower : γ/2 ≤ ∑ i ∈ s, a i * b i)
    (upper : ∑ i ∈ s, a i ^ 2 ≤ M^2) :
    γ^2/(4*M^2) ≤ ∑ i ∈ s, b i^2 := by
  apply (div_le_iff₀ (by positivity : 0 < 4*M^2)).mpr
  have h := (pow_le_pow_left₀ (show 0 ≤ γ/2 by positivity) lower 2).trans
      (sum_mul_sq_le_sq_mul_sq s a b)
  have hb : 0 ≤ ∑ i ∈ s, b i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht := h.trans (mul_le_mul_of_nonneg_right upper hb)
  linarith only [ht]

/-- The density loss from the baseline slope three. -/
theorem irregular_length {n C U A B L : ℝ} (hn : 3 < n)
    (decay : 3*U + (n-3)*L ≤ A-B)
    (floor : -C-6*U ≤ B) (initial : A ≤ C) :
    L ≤ (2*C+3*U)/(n-3) := by
  apply (le_div_iff₀ (sub_pos.mpr hn)).mpr
  linarith

#print axioms aggregate
#print axioms sign_choice
#print axioms band_weight
#print axioms irregular_length

end AmplitudePressure
