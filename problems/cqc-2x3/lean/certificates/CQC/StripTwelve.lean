import CQC.StripEleven
import CQC.Strip1276Row
import CQC.StripRelease

/-! An additional closed band and a two-table estimate with coefficient
one part in ten billion. There is no hypothesis about the other rows. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def firstTwelve : Finset Address := insert 1276 firstEleven

theorem twelve_count : (Finset.univ \ firstTwelve).card = 1741 := by
  have k : firstTwelve.card = 12 := by decide +kernel
  rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,k]
  change Fintype.card (Fin 1753) - 12 = 1741
  rw [Fintype.card_fin]

theorem outside_twelve :
    passed = true ↔ ∀ i : Address, i ∉ firstTwelve → row i = true := by
  refine ⟨fun h i _ => all_rows.mp h i,fun h => outside_eleven.mpr ?_⟩
  intro i hi
  by_cases k : i = 1276
  · rw [k]
    exact checked1276
  exact h i (by simp only [firstTwelve,Finset.mem_insert,not_or]; exact ⟨k,hi⟩)

def twelve (x z : ℝ) : Prop := eleven x z ∨ (x ≤ 1/25 ∧ z ∈ Set.Icc (1/4) (23/80))

theorem on_twelve {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : twelve (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  rcases h with old | ⟨hx,hz⟩
  · exact on_eleven hp hs old
  rcases le_total (largeMean Q R M) (11/40) with a|a
  · exact on_eleven hp hs (.inr ⟨hx,hz.1,a⟩)
  exact at1276 hp hs ⟨by linarith only [(mean_order Q R M).1],by linarith only [hx]⟩
    ⟨by linarith only [a],hz.2⟩

end CQC.Cover.Boxes.Recorded.Concrete

namespace CQC.Cover.Rigidity
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded CQC.Entropy
open scoped Matrix ComplexOrder

theorem twelve_lower {x z : ℝ} (h : Concrete.twelve x z) : 1/5 ≤ z := by
  rcases h with old | ⟨_,a⟩
  · exact eleven_lower old
  linarith only [a.1]

theorem twelve_bits {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : Concrete.twelve (smallMean Q R M) (largeMean Q R M)) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1:ℝ)/10000000000 = 1/400000000 * (1/25) by norm_num]
  exact product_at hs (by norm_num) (Concrete.on_twelve hp hs h).1
    (outer_weight (Bloch.mean_bound hp.1 hs) (twelve_lower h))

end CQC.Cover.Rigidity

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem twelve_rectangles
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (region : Concrete.twelve (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
      (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Concrete.on_twelve (paired_frames ha hb) ⟨hm,ht⟩ region).2.1

theorem twelve_product
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (region : Concrete.twelve (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
      (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Rigidity.twelve_bits (paired_frames ha hb) ⟨hm,ht⟩ region)

/-- Restrict the single remaining finite hypothesis to the complement
of the twelve checked addresses. No state or basis enters this test. -/
theorem exact_after_twelve
    (h : ∀ i : Concrete.Address, i ∉ Concrete.firstTwelve → Concrete.row i = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      Readout.factor * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Readout.exact_from_table (Concrete.outside_twelve.mpr h)
    (paired_frames ha hb) ⟨hm,ht⟩)

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.twelve_count
#print axioms CQC.Cover.Boxes.Recorded.Concrete.outside_twelve
#print axioms CQC.Cover.Boxes.Recorded.Concrete.on_twelve
#print axioms CQC.Cover.Rigidity.twelve_lower
#print axioms CQC.Cover.Rigidity.twelve_bits
#print axioms CQC.Cover.Support.twelve_rectangles
#print axioms CQC.Cover.Support.twelve_product
#print axioms CQC.Cover.Support.exact_after_twelve
