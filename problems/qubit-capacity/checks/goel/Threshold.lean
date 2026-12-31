import AllDepolarizing
import Clone
import TensorAD

/-!
Exact operational threshold for one physical depolarizer paired with
one half-amplitude-damping channel, in the nonnegative Bloch range.
The question about two zero capacities is kept logically separate.
-/
open DepolarizingCriterion
open scoped ENNReal
noncomputable section

namespace QubitCapacity.Threshold
open Joint

theorem zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ht : t ≤ 2/3) :
    quantumCapacity ((depolChannel t h0 h1).tensor A) = 0 :=
  quantumCapacity_eq_zero_of_isAntidegradable _
    (tensor_ad (depol_ad h0 h1 ht) damping_ad)

theorem sign (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 3/4) :
    0 < quantumCapacity ((depolChannel (1-4*q/3)
      (by linarith) (by linarith)).tensor A) ↔ q < 1/4 := by
  refine ⟨fun h => ?_, fun h => Packed.positive q h0 h⟩
  by_contra! bad
  rw [zero _ _ (by linarith)] at h
  exact lt_irrefl _ h

theorem operational (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 3/4) :
    Codes ((depolChannel (1-4*q/3) (by linarith) (by linarith)).tensor A) ↔ q < 1/4 :=
  (codes_iff_positive _).trans (sign q h0 h1)

theorem ad_iff (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 3/4) :
    (depolChannel (1-4*q/3) (by linarith) (by linarith)).IsAntidegradable ↔
      1/4 ≤ q := by
  refine ⟨fun h => ?_, fun h => depol_ad _ _ (by linarith)⟩
  by_contra! hq
  have p := (sign q h0 h1).mpr hq
  rw [quantumCapacity_eq_zero_of_isAntidegradable _ (tensor_ad h damping_ad)] at p
  exact lt_irrefl _ p

def Activates {a b c d : ℕ} (S : QuantumChannel a b) (T : QuantumChannel c d) : Prop :=
  quantumCapacity S = 0 ∧ quantumCapacity T = 0 ∧ 0 < quantumCapacity (S.tensor T)

theorem exact_reduction (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 3/4) :
    Activates (depolChannel (1-4*q/3) (by linarith) (by linarith)) A ↔
    AllPowers (depolChannel (1-4*q/3) (by linarith) (by linarith)) ∧ q < 1/4 := by
  unfold Activates
  rw [damping_zero, zero_iff_allPowers, sign q h0 h1, and_iff_right rfl]

theorem target :
    Activates (depolChannel (1-4*(4873/20000)/3) (by norm_num) (by norm_num)) A ↔
    AllPowers (depolChannel (1-4*(4873/20000)/3) (by norm_num) (by norm_num)) := by
  rw [exact_reduction (4873/20000) (by norm_num) (by norm_num), and_iff_left (by norm_num)]

end QubitCapacity.Threshold
#print axioms QubitCapacity.Threshold.zero
#print axioms QubitCapacity.Threshold.sign
#print axioms QubitCapacity.Threshold.operational
#print axioms QubitCapacity.Threshold.ad_iff
#print axioms QubitCapacity.Threshold.exact_reduction
#print axioms QubitCapacity.Threshold.target
