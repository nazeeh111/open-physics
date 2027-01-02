import CQC.CurrentRows
import CQC.RadialClosure

/-!
The arithmetic and purity assertions use the same address list.
The limiting radius is for this cover and the analytic triangle only.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.CurrentRows
open Radial CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 1100000000

theorem outstanding : (ids.toFinsetᶜ : Finset Address).card = 704 := by
  rw [Finset.card_compl, Fintype.card_fin, List.toFinset_card_of_nodup distinct, size]

theorem disk : Radial.test ids 3441999999999999 = true := by decide +kernel

theorem count : (Edge.keep ids 3441999999999999).length = 697 := by decide +kernel

theorem coverage : CoversDisk ids 3442000000000000 := by
  have cov := Edge.closed_test disk (by decide +kernel)
  have eq : ((3441999999999999 : ℕ) : ℝ)+1 = 3442000000000000 := by norm_num
  rw [eq] at cov
  exact cov

theorem limit : lower 475 = 3442000000000000 ∧ (475 : Address) ∉ ids := by decide +kernel

noncomputable def sole (j : Address) : Bool :=
  let q := (Index.entry j).region
  decide ((q.left ≤ left 475 ∧ left 475 < q.right ∧
    q.low ≤ bottom 475 ∧ bottom 475 < q.high) → (475 : Address) = j)

theorem checked_corner : (List.finRange 1753).all sole = true := by decide +kernel

theorem exposed : PrivateCorner 475 := by
  refine ⟨by decide +kernel, ?_⟩
  intro j a b c d
  have e := List.all_eq_true.mp checked_corner j (List.mem_finRange j)
  unfold sole at e
  exact (of_decide_eq_true e) ⟨a,b,c,d⟩

theorem sharp (r : ℝ) : CoversDisk ids r ↔ r ≤ 3442000000000000 := by
  constructor
  · intro cover
    by_contra! hr
    apply limit.2
    apply indispensable exposed cover
    unfold Needed
    rw [limit.1]
    simpa only [Nat.cast_ofNat] using hr
  · intro h x z hx hz hr
    exact coverage x z hx hz (hr.trans h)

variable {Q R : Setting} {M : Mat AB}

theorem classification (hp : paired Q R) (hs : State M)
    (h : Radial.region ids (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  Radial.classification checked hp hs h

theorem all_bases (hp : paired Q R) (hs : State M)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 13442000000000000/20000000000000000) :
    Radial.region ids (smallMean Q R M) (largeMean Q R M) := by
  apply Edge.state coverage hp hs
  linarith only [hq]

end CQC.Cover.Boxes.Recorded.Concrete.CurrentRows

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

theorem current_product
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 13442000000000000/20000000000000000) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm := by
  have hp := paired_frames ha hb
  exact measured_product hm (Concrete.Radial.product Concrete.CurrentRows.checked hp ⟨hm,ht⟩
    (Concrete.CurrentRows.all_bases hp ⟨hm,ht⟩ hq))

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.CurrentRows.outstanding
#print axioms CQC.Cover.Boxes.Recorded.Concrete.CurrentRows.disk
#print axioms CQC.Cover.Boxes.Recorded.Concrete.CurrentRows.count
#print axioms CQC.Cover.Boxes.Recorded.Concrete.CurrentRows.coverage
#print axioms CQC.Cover.Boxes.Recorded.Concrete.CurrentRows.limit
#print axioms CQC.Cover.Boxes.Recorded.Concrete.CurrentRows.checked_corner
#print axioms CQC.Cover.Boxes.Recorded.Concrete.CurrentRows.exposed
#print axioms CQC.Cover.Boxes.Recorded.Concrete.CurrentRows.sharp
#print axioms CQC.Cover.Boxes.Recorded.Concrete.CurrentRows.classification
#print axioms CQC.Cover.Boxes.Recorded.Concrete.CurrentRows.all_bases
#print axioms CQC.Cover.Support.current_product
