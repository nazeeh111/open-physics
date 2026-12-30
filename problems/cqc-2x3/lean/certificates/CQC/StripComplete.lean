import CQC.StripGeometry
import CQC.StripSharper
import CQC.RigidClose

/-! The product estimate on the inner disk and on the full domain.
The full-domain statements use exactly the original table hypothesis.
In particular, the high-radius supporting-plane case uses no row. -/
noncomputable section
namespace CQC.Cover.Rigidity
open CQC.Entropy CQC.Cover.Physical CQC.Cover.Application
open CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3000000

variable {Q R : Setting} {M : Mat AB}

def strong (Q R : Setting) (M : Mat AB) : Prop :=
  1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤ defect Q R M

theorem strong_outer (hp : paired Q R) (hs : State M)
    (hz : 1/5 ≤ largeMean Q R M)
    (h : 1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M) :
    strong Q R M := by
  have t := product_at hs (by norm_num) h (outer_weight (Bloch.mean_bound hp.1 hs) hz)
  unfold strong
  rw [show (1:ℝ)/10000000000 = 1/400000000 * (1/25) by norm_num]
  exact t

theorem strong_row (hp : paired Q R) (hs : State M)
    {i : Concrete.Address} (h : Concrete.row i = true) (hi : (Index.entry i).Covers Q R M) :
    strong Q R M := by
  rcases le_total (largeMean Q R M) (1/5) with a|a
  · exact square_complete hp hs a
  exact strong_outer hp hs a (classified_at_row i h hp hs hi).1

theorem strong_cap (hp : paired Q R) (hs : State M) (hz : 1999/2000 ≤ largeMean Q R M) :
    strong Q R M := by
  refine strong_outer hp hs (by linarith only [hz]) ?_
  exact (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/400000000 ≤ 1/500)
    (reserve_nonnegative Q R hs)).trans (closed_cap hp hs hz)

/-- Find a single relevant row, or give an estimate without any row. -/
theorem product_cases (hp : paired Q R) (hs : State M) :
    strong Q R M ∨
    (∃ i : Concrete.Address, (Index.entry i).Covers Q R M) ∨
    (Plane.Above (smallMean Q R M) (largeMean Q R M) ∧
      851/1000 ≤ smallMean Q R M ^ 2 + largeMean Q R M ^ 2) := by
  rcases le_or_gt (largeMean Q R M) (1/5) with a|a
  · exact .inl (square_complete hp hs a)
  rcases le_total (1999/2000) (largeMean Q R M) with b|b
  · exact .inl (strong_cap hp hs b)
  exact .inr (Concrete.locate (mean_order Q R M).1 (mean_order Q R M).2 a b)

theorem inner_from_table (h : Concrete.passed = true) (hp : paired Q R) (hs : State M)
    (hd : smallMean Q R M ^ 2 + largeMean Q R M ^ 2 < 851/1000) :
    strong Q R M := by
  rcases product_cases hp hs with g|⟨i,k⟩|⟨_,t⟩
  · exact g
  · exact strong_row hp hs (Concrete.all_rows.mp h i) k
  exact False.elim ((not_le.mpr hd) t)

theorem strong.weaken (h : strong Q R M) (hs : State M) :
    91/2500000000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M :=
  (mul_le_mul_of_nonneg_right (by norm_num : (91:ℝ)/2500000000000000 ≤ 1/10000000000)
    (mul_nonneg (measured_bits Q hs).1 (measured_bits R hs).1)).trans h

theorem improved_from_table (h : Concrete.passed = true) (hp : paired Q R) (hs : State M) :
    91/2500000000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rcases product_cases hp hs with g|⟨i,k⟩|⟨ha,t⟩
  · exact g.weaken hs
  · exact (strong_row hp hs (Concrete.all_rows.mp h i) k).weaken hs
  exact high_product hp.1 hs ha t

end CQC.Cover.Rigidity

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem inner_from_table (h : Concrete.passed = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hd : smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ^ 2 + largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ^ 2 < 851/1000) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Rigidity.inner_from_table h (paired_frames ha hb) ⟨hm,ht⟩ hd)

theorem improved_from_table (h : Concrete.passed = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      91/2500000000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Rigidity.improved_from_table h (paired_frames ha hb) ⟨hm,ht⟩)

end CQC.Cover.Support
#print axioms CQC.Cover.Rigidity.strong_outer
#print axioms CQC.Cover.Rigidity.strong_row
#print axioms CQC.Cover.Rigidity.strong_cap
#print axioms CQC.Cover.Rigidity.product_cases
#print axioms CQC.Cover.Rigidity.inner_from_table
#print axioms CQC.Cover.Rigidity.strong.weaken
#print axioms CQC.Cover.Rigidity.improved_from_table
#print axioms CQC.Cover.Support.inner_from_table
#print axioms CQC.Cover.Support.improved_from_table
