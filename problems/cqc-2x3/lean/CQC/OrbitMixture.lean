import CQC.PlaneLaw

/-! Weighted sums of actual density matrices. The input states and the
probability law can have zeros. -/
noncomputable section
namespace CQC.Orbit
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2200000

theorem weighted_psd {M : Mat (Fin 2)} (hm : M.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (a • M).PosSemidef := by
  refine ⟨?_, fun v => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_smul, hm.isHermitian.eq]
    simp
  · rw [smul_mulVec_assoc,dotProduct_smul,Complex.real_smul]
    have h : 0 ≤ (a:ℂ) := by
      simp only [Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
        Complex.ofReal_im, and_true]
      exact ha
    exact mul_nonneg h (hm.2 v)

variable {J : Type*} [Fintype J] {p : J → ℝ} {T : J → Mat (Fin 2)}

def barycenter (p : J → ℝ) (T : J → Mat (Fin 2)) := ∑ j, p j • T j

theorem barycenter_psd (hp : ∀ j, 0 ≤ p j) (hs : ∀ j, (T j).PosSemidef) :
    (barycenter p T).PosSemidef := by
  classical
  unfold barycenter
  induction (univ : Finset J) using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact Matrix.PosSemidef.zero
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact (weighted_psd (hs j) (hp j)).add ih

theorem barycenter_trace (ht : ∑ j, p j = 1) (hs : ∀ j, trace (T j) = 1) :
    trace (barycenter p T) = 1 := by
  simp only [barycenter,Matrix.trace_sum,trace_smul,hs,Complex.real_smul,mul_one,
    ← Complex.ofReal_sum,ht,Complex.ofReal_one]

end CQC.Orbit
#print axioms CQC.Orbit.weighted_psd
#print axioms CQC.Orbit.barycenter_psd
#print axioms CQC.Orbit.barycenter_trace
