import CQC.StripTen
import CQC.Strip1275Row
import CQC.StripWeights

/-! An additional closed band and a two-table estimate with coefficient
one part in ten billion. There is no hypothesis about the other rows. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def firstEleven : Finset Address := insert 1275 firstTen

theorem eleven_count : (Finset.univ \ firstEleven).card = 1742 := by
  have k : firstEleven.card = 11 := by decide +kernel
  rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,k]
  change Fintype.card (Fin 1753) - 11 = 1742
  rw [Fintype.card_fin]

theorem outside_eleven :
    passed = true ↔ ∀ i : Address, i ∉ firstEleven → row i = true := by
  refine ⟨fun h i _ => all_rows.mp h i,fun h => outside_ten.mpr ?_⟩
  intro i hi
  by_cases k : i = 1275
  · rw [k]
    exact checked1275
  exact h i (by simp only [firstEleven,Finset.mem_insert,not_or]; exact ⟨k,hi⟩)

def eleven (x z : ℝ) : Prop := ten x z ∨ (x ≤ 1/25 ∧ z ∈ Set.Icc (1/4) (11/40))

theorem on_eleven {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : eleven (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  rcases h with old | ⟨hx,hz⟩
  · exact on_ten hp hs old
  rcases le_total (largeMean Q R M) (21/80) with a|a
  · exact on_ten hp hs (.inr ⟨by linarith only [hx],hz.1,a⟩)
  exact at1275 hp hs ⟨by linarith only [(mean_order Q R M).1],by linarith only [hx]⟩
    ⟨a,by linarith only [hz.2]⟩

end CQC.Cover.Boxes.Recorded.Concrete

namespace CQC.Cover.Rigidity
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded CQC.Entropy
open scoped Matrix ComplexOrder

theorem eleven_lower {x z : ℝ} (h : Concrete.eleven x z) : 1/5 ≤ z := by
  rcases h with (h|⟨_,a⟩)|⟨_,b⟩
  · exact seven_lower h
  · linarith only [a.1]
  linarith only [b.1]

theorem eleven_bits {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : Concrete.eleven (smallMean Q R M) (largeMean Q R M)) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1:ℝ)/10000000000 = 1/400000000 * (1/25) by norm_num]
  exact product_at hs (by norm_num) (Concrete.on_eleven hp hs h).1
    (outer_weight (Bloch.mean_bound hp.1 hs) (eleven_lower h))

end CQC.Cover.Rigidity

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem eleven_rectangles
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (region : Concrete.eleven (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
      (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Concrete.on_eleven (paired_frames ha hb) ⟨hm,ht⟩ region).2.1

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.eleven_count
#print axioms CQC.Cover.Boxes.Recorded.Concrete.outside_eleven
#print axioms CQC.Cover.Boxes.Recorded.Concrete.on_eleven
#print axioms CQC.Cover.Rigidity.eleven_lower
#print axioms CQC.Cover.Rigidity.eleven_bits
#print axioms CQC.Cover.Support.eleven_rectangles
