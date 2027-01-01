import CQC.StripGeometry
import CQC.ClosedSmallProved
import CQC.RigidRegions

/-! Two of the recorded rectangles lie entirely in the supporting-plane
region. This proof bypasses both numerical tests there. It gives a shorter
sufficient hypothesis for the physical theorem, leaving the original
Boolean computation unchanged. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Reduced
open CQC.Cover.Physical CQC.Cover.Application CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000

def Required (i : Address) := i ≠ 927 ∧ i ≠ 1263

theorem count :
    (({927,1263} : Finset Address)ᶜ).card = 1751 := by
  rw [Finset.card_compl, Fintype.card_fin]
  decide +kernel

theorem first : Margin.margin (Geometry.coord 52495049) (Geometry.coord 76666666) :=
  Margin.sound (x := 52495049) (z := 76666666)
    (c := ⟨1000,⟨929166687329087632,1,2,4⟩⟩) (by decide +kernel)

theorem second : Margin.margin (Geometry.coord 14010562) (Geometry.coord 97110556) :=
  Margin.sound (x := 14010562) (z := 97110556)
    (c := ⟨1000,⟨981160307477861438,0,6,6⟩⟩) (by decide +kernel)

theorem bypass {i : Address} {x z : ℝ}
    (a : Geometry.coord (Index.entry i).region.left ≤ x)
    (b : Geometry.coord (Index.entry i).region.low ≤ z) :
    Required i ∨ Plane.Above x z := by
  by_cases h : i = 927
  · subst i
    change Geometry.coord 52495049 ≤ x at a
    change Geometry.coord 76666666 ≤ z at b
    exact .inr ⟨_,_,first,a,b⟩
  by_cases k : i = 1263
  · subst i
    change Geometry.coord 14010562 ≤ x at a
    change Geometry.coord 97110556 ≤ z at b
    exact .inr ⟨_,_,second,a,b⟩
  exact .inl ⟨h,k⟩

variable {Q R : Setting} {M : Mat AB}

def Conclusion (Q R : Setting) (M : Mat AB) : Prop :=
  1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
  mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
  (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M)

theorem from_plane (hp : paired Q R) (hs : State M)
    (ha : Plane.Above (smallMean Q R M) (largeMean Q R M)) :
    Conclusion Q R M :=
  ⟨Plane.quantitative hp.1 hs ha, Plane.inequality hp.1 hs ha,
    fun e => .inl ((Plane.equality hp.1 hs ha).mp e), sufficient_equality hs hp⟩

/-- This version also accepts direct proofs of the entry conditions. -/
theorem from_entries (h : ∀ i : Address, Required i → (Index.entry i).Verified)
    (hp : paired Q R) (hs : State M) : Conclusion Q R M := by
  have weaken {c : ℝ} (hc : 1/100000000000000 ≤ c)
      (hb : c * reserve Q R M ≤ Real.log 2 * defect Q R M) :
      1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M :=
    (mul_le_mul_of_nonneg_right hc (reserve_nonnegative Q R hs)).trans hb
  rcases le_or_gt (largeMean Q R M) (1/5) with s|s
  · exact ⟨weaken (by norm_num) (small_quantitative hp hs s),
      small_information hp hs s,small_equality hp hs s⟩
  rcases le_total (1999/2000) (largeMean Q R M) with t|t
  · exact ⟨weaken (by norm_num) (Rigidity.closed_cap hp hs t),
      cap_information hp hs t,cap_equality hp hs t⟩
  have ord := mean_order Q R M
  rcases locate ord.1 ord.2 s t with ⟨i,u,v⟩ | m
  · rcases bypass (i := i) u.1 v.1 with j | ha
    · exact ⟨weaken (by norm_num)
        (Entry.quantitative_closed verified_atoms (h i j) hp hs ⟨u,v⟩),
        Entry.classified verified_atoms (h i j) hp hs ⟨u,v⟩⟩
    exact from_plane hp hs ha
  exact from_plane hp hs m.1

theorem from_rows (h : ∀ i : Address, Required i → row i = true)
    (hp : paired Q R) (hs : State M) : Conclusion Q R M :=
  from_entries (fun i hi => verified i (h i hi)) hp hs

theorem remaining {s : List Address} (checked : ∀ i ∈ s, row i = true)
    (todo : ∀ i : Address, i ∉ s → Required i → row i = true)
    (hp : paired Q R) (hs : State M) : Conclusion Q R M := by
  apply from_rows _ hp hs
  intro i hi
  by_cases j : i ∈ s
  · exact checked i j
  exact todo i j hi

end CQC.Cover.Boxes.Recorded.Concrete.Reduced

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem from_reduced
    (h : ∀ i : Concrete.Address, Concrete.Reduced.Required i → Concrete.row i = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Concrete.Reduced.from_rows h (paired_frames ha hb) ⟨hm,ht⟩).2.1

end CQC.Cover.Support

#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reduced.count
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reduced.first
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reduced.second
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reduced.bypass
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reduced.from_plane
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reduced.from_entries
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reduced.from_rows
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reduced.remaining
#print axioms CQC.Cover.Support.from_reduced
