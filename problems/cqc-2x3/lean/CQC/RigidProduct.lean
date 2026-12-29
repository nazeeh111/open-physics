import CQC.RigidReadout

/-! A binary observation carries at most one bit, including with
empty rows or columns. Away from the small square, the crossed
variance estimate consequently bounds the product of the measured
informations, even at singular states. -/
noncomputable section
namespace CQC.Cover.Rigidity
open Finset CQC.Entropy CQC.Cover.Boundary CQC.Cover.Physical
open CQC.Cover.Physical.Bloch CQC.Cover.Relative
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1500000

theorem tangent_half {u : ℝ} (hu : 0 ≤ u) :
    -(u*Real.log u) ≤ 1/2-u+u*Real.log 2 := by
  rcases hu.eq_or_lt with e|e
  · rw [← e]
    norm_num
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 2*u by positivity)
  rw [Real.log_mul (by norm_num) e.ne', ← one_div] at h
  have hf := mul_le_mul_of_nonneg_left h hu
  rw [mul_sub,mul_one,← mul_div_assoc, mul_one,
    show u/(2*u) = 1/2 by field_simp; exact mul_comm _ _] at hf
  linarith only [hf]

theorem entry_top {u t : ℝ} (hu : 0 ≤ u) (ht : u ≤ t) (a : ℝ) :
    entry u a t ≤ -(u*Real.log a) := by
  rcases hu.eq_or_lt with e|e
  · simp [← e,entry]
  unfold entry
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_log e ht) hu]

theorem one_bit {p : Table} (hp : ∀ i j, 0 ≤ p i j) (hn : ∑ i, ∑ j, p i j = 1) :
    mutualBits p ≤ 1 := by
  have ht (i : Fin 2) : 0 ≤ firstMarg p i := sum_nonneg fun j _ => hp i j
  have e : firstMarg p 0 + firstMarg p 1 = 1 := by
    rw [Fin.sum_univ_two] at hn
    exact hn
  rw [mutualBits,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),one_mul,table_identity]
  refine (sum_le_sum fun j _ => add_le_add
    (entry_top (hp 0 j) (le_add_of_nonneg_right (hp 1 j)) (firstMarg p 0))
    (entry_top (hp 1 j) (le_add_of_nonneg_left (hp 0 j)) (firstMarg p 1))).trans ?_
  rw [sum_add_distrib,sum_neg_distrib,sum_neg_distrib,← sum_mul,← sum_mul]
  change -(firstMarg p 0 * Real.log (firstMarg p 0)) +
    -(firstMarg p 1 * Real.log (firstMarg p 1)) ≤ Real.log 2
  linarith only [tangent_half (ht 0),tangent_half (ht 1),e,
    congrArg (fun u => u*Real.log 2) e]

theorem measured_bits (Q : Setting) {M : Mat AB} (hs : State M) :
    0 ≤ mutualBits (bornTable Q M) ∧ mutualBits (bornTable Q M) ≤ 1 := by
  have h := born_nonnegative Q hs.1
  have hm : ∑ i, ∑ j, bornTable Q M i j = 1 := by rw [born_total, hs.2, Complex.one_re]
  exact ⟨(Gibbs.independent_table h hm).1, one_bit h hm⟩

theorem outer_in_order {Q R : Setting} (hp : paired Q R)
    {M : Mat AB} (hs : State M) (ho : |mean (bornTable Q M)| ≤ |mean (bornTable R M)|)
    (hz : 1/5 ≤ |mean (bornTable R M)|) {k : ℝ} (hk : 0 ≤ k)
    (ha : k * reserve Q R M ≤ Real.log 2 * defect Q R M) :
    k/50 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤ defect Q R M := by
  have h1 := (measured_bits Q hs).1
  have h2 := (measured_bits R hs).2
  have h := mul_le_of_le_one_right h1 h2
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ k/50)).trans
    (rigid_outer_bits hp hs ho hz hk ha)

theorem outer_product {Q R : Setting} (hp : paired Q R)
    {M : Mat AB} (hs : State M) (hz : 1/5 ≤ largeMean Q R M)
    {k : ℝ} (hk : 0 ≤ k) (ha : k * reserve Q R M ≤ Real.log 2 * defect Q R M) :
    k/50 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤ defect Q R M := by
  unfold largeMean at hz
  rcases le_total |mean (bornTable Q M)| |mean (bornTable R M)| with he|he
  · rw [max_eq_right he] at hz
    exact outer_in_order hp hs he hz hk ha
  rw [max_eq_left he] at hz
  have hp' : paired R Q := ⟨unbiased_reverse hp.1, unbiased_reverse hp.2⟩
  have r : reserve R Q M = reserve Q R M := by rw [reserve,reserve,add_comm]
  have g : defect R Q M = defect Q R M := by rw [defect,defect,add_comm]
  rw [← r,← g] at ha
  rw [← g, mul_comm (mutualBits (bornTable Q M))]
  exact outer_in_order hp' hs he hz hk ha

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.tangent_half
#print axioms CQC.Cover.Rigidity.entry_top
#print axioms CQC.Cover.Rigidity.one_bit
#print axioms CQC.Cover.Rigidity.measured_bits
#print axioms CQC.Cover.Rigidity.outer_in_order
#print axioms CQC.Cover.Rigidity.outer_product
