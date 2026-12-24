import CQC.CoverRecord

/-! The record and product cases in Theorem 1.1 give equality without
any regional hypotheses. For necessity, only the biased case is deduced
here and uses the explicitly stated estimates of the paper. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker

theorem recovered_by_record {Q : Setting} {M : Mat AB} (hs : State M)
    {E : Mat B} {e : B → ℝ} (he : Resolves E Q.second e)
    (hc : Commute (redB M) E) (hm : M = record Q.first (redB M) E) :
    mutualBits (bornTable Q M) = quantum M := by
  obtain ⟨V,t,d,ht,hd,hde⟩ := simultaneous (redB_psd hs.1).isHermitian he hc
  have hj : Resolves M (basisPair ⟨Q.first,V⟩) (Function.uncurry (recordTable t d)) := by
    change star _ * M * _ = _
    conv_lhs => rw [hm]
    exact record_resolves ⟨Q.first,V⟩ ht hd
  let p (j : B) := ((star (Q.second : Mat B) * redB M * (Q.second : Mat B)) j j).re
  have hq : bornTable Q M = recordTable p e := by
    conv_lhs => rw [hm]
    exact record_born Q he
  have hy : ∑ j, p j * entropy (law (e j)) = ∑ k, t k * entropy (law (d k)) :=
    match_record_entropy ht hde
  rw [quantum, entropy_eq (redA_psd hs.1).isHermitian (resolves_first hs hm),
    entropy_eq (redB_psd hs.1).isHermitian ht, entropy_eq hs.1.isHermitian hj]
  rw [mutualBits, information, hq, trace_of_record, record_entropy, hy]
  simp only [bits,total_record]
  ring

/-- E is diagonal with real entries in the measured basis. Their range
is included to match the Hermitian contraction convention. -/
def HasRecord (Q : Setting) (M : Mat AB) : Prop :=
  ∃ (E : Mat B) (e : B → ℝ), Resolves E Q.second e ∧ (∀ j, |e j| ≤ 1) ∧
    Commute (redB M) E ∧ M = record Q.first (redB M) E

theorem record_zero {Q R : Setting} {M : Mat AB} (hs : State M)
    (hp : unbiased Q.first R.first) (hr : HasRecord Q M) : defect Q R M = 0 := by
  obtain ⟨E, e, he, _, hc, hm⟩ := hr
  rw [defect, recovered_by_record hs he hc hm, erased_record hs hp hm, add_zero, sub_self]

theorem sufficient_equality {Q R : Setting} {M : Mat AB} (hs : State M)
    (hp : paired Q R)
    (he : M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :
    defect Q R M = 0 := by
  rcases he with h|h|h
  · exact product_zero hs h Q R
  · exact record_zero hs hp.1 h
  · rw [defect, add_comm]
    exact record_zero hs (unbiased_reverse hp.1) h

theorem full_biased_equality (h : Application.Inputs)
    {Q R : Setting} {M : Mat AB} (hs : State M) (hp : paired Q R)
    (hb : 0 < smallMean Q R M) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M :=
  ⟨fun he => .inl ((biased_equality h hp hs hb).mp he),sufficient_equality hs hp⟩

end CQC.Cover.Physical
