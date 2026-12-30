import CQC.Strip1289Row
import CQC.Strip1291Row
import CQC.Strip1306Row
import CQC.RigidRegions

/-! The original seven rectangles and the whole closed strip up to x = 3/25.
All these rows include zero probabilities and states of every rank.
The residual test appears only in the global equivalence. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def firstTen : Finset Address := {72,1023,1272,1273,1282,1289,1291,1297,1298,1306}

theorem ten_count : (Finset.univ \ firstTen).card = 1743 := by
  have k : firstTen.card = 10 := by decide +kernel
  rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,k]
  change Fintype.card (Fin 1753) - 10 = 1743
  rw [Fintype.card_fin]

theorem outside_ten :
    passed = true ↔ ∀ i : Address, i ∉ firstTen → row i = true := by
  refine ⟨fun h i _ => all_rows.mp h i,fun h => outside_seven.mpr ?_⟩
  intro i a b c d e f g
  by_cases k : i = 1289
  · rw [k]
    exact checked1289
  by_cases j : i = 1291
  · rw [j]
    exact checked1291
  by_cases l : i = 1306
  · rw [l]
    exact checked1306
  exact h i (by simp [firstTen,a,b,c,d,e,f,g,k,j,l])

def ten (x z : ℝ) : Prop := seven x z ∨ (x ≤ 3/25 ∧ z ∈ Set.Icc (1/4) (21/80))

theorem on_ten {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : ten (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  rcases h with old | ⟨hx,hz⟩
  · exact on_seven hp hs old
  rcases le_total (smallMean Q R M) (1/50) with u|u
  · exact classified hp hs (Or.inr (Or.inr ⟨u,hz⟩))
  rcases le_total (smallMean Q R M) (4/100) with v|v
  · exact at1289 hp hs ⟨by linarith only [u],v⟩ hz
  rcases le_total (smallMean Q R M) (8/100) with t|t
  · exact at1291 hp hs ⟨v,t⟩ hz
  exact at1306 hp hs ⟨t,by linarith only [hx]⟩ hz

end CQC.Cover.Boxes.Recorded.Concrete

namespace CQC.Cover.Rigidity
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded CQC.Entropy
open scoped Matrix ComplexOrder

theorem ten_bits {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : Concrete.ten (smallMean Q R M) (largeMean Q R M)) :
    1/20000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  have hz : 1/5 ≤ largeMean Q R M := by
    rcases h with old | ⟨_,v⟩
    · exact seven_lower old
    linarith only [v.1]
  rw [show (1/20000000000:ℝ) = 1/400000000/50 by norm_num]
  exact outer_product hp hs hz (by norm_num) (Concrete.on_ten hp hs h).1

end CQC.Cover.Rigidity

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem ten_rectangles
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (region : Concrete.ten (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
      (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Concrete.on_ten (paired_frames ha hb) ⟨hm,ht⟩ region).2.1

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.ten_count
#print axioms CQC.Cover.Boxes.Recorded.Concrete.outside_ten
#print axioms CQC.Cover.Boxes.Recorded.Concrete.on_ten
#print axioms CQC.Cover.Rigidity.ten_bits
#print axioms CQC.Cover.Support.ten_rectangles
