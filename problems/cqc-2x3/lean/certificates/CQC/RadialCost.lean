import CQC.PrivateCorners
import CQC.RadialClosure

/-! Optimal subfamilies of the fixed closed rectangle cover.
This geometry involves no assumption on numerical entropy tests.
Each address is counted once even if visited more than once. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 600000000

/-- Full criterion, including radii too large for the entire table. -/
theorem full {s : List Address} {R : ℝ} :
    CoversDisk s R ↔ R ≤ 8512016523546276 ∧ ∀ i, Needed R i → i ∈ s :=
  Edge.criterion exposed

noncomputable def required (K : ℕ) : List Address :=
  (List.finRange 1753).filter fun i => decide (lower i < K)

theorem member {K : ℕ} {i : Address} :
    i ∈ required K ↔ lower i < K := by
  rw [required,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange i,h⟩⟩

theorem distinct (K : ℕ) : (required K).Nodup :=
  (List.nodup_finRange 1753).filter _

theorem least {s : List Address} {K : ℕ} :
    CoversDisk s K ↔ K ≤ 8512016523546276 ∧ required K ⊆ s := by
  rw [full]
  constructor
  · intro h
    refine ⟨by exact_mod_cast h.1, ?_⟩
    intro i hi
    exact h.2 i (show (lower i : ℝ) < (K : ℝ) by exact_mod_cast (member.mp hi))
  intro h
  refine ⟨by exact_mod_cast h.1, fun i hi => h.2 (member.mpr ?_)⟩
  change (lower i : ℝ) < (K : ℝ) at hi
  exact_mod_cast hi

theorem cost {K n : ℕ} :
    (∃ s : List Address, s.toFinset.card ≤ n ∧ CoversDisk s K) ↔
      K ≤ 8512016523546276 ∧ (required K).length ≤ n := by
  constructor
  · rintro ⟨s,c,h⟩
    obtain ⟨b,u⟩ := least.mp h
    have sub : (required K).toFinset ⊆ s.toFinset := by
      intro i hi
      exact List.mem_toFinset.mpr (u (List.mem_toFinset.mp hi))
    exact ⟨b, (List.toFinset_card_of_nodup (distinct K)).symm.le.trans
      ((Finset.card_le_card sub).trans c)⟩
  intro h
  exact ⟨required K,(List.toFinset_card_of_nodup (distinct K)).le.trans h.2,
    least.mpr ⟨h.1,fun {_} hi => hi⟩⟩

/-- Both interval endpoints are included, even when a new row starts
exactly on the boundary at an ordered lower corner. -/
theorem counts :
    (required 400000000000000).length = 0 ∧
    (required 1250000000000000).length = 99 ∧
    (required 1252250000000000).length = 99 ∧
    (required 1252595545974728).length = 100 ∧
    (required 1280000000000000).length = 103 ∧
    (required 1280592136428050).length = 103 ∧
    (required 1282564733503297).length = 104 ∧
    (required 1282564733503298).length = 105 ∧
    (required 8512016523546276).length = 1465 := by decide +kernel

theorem critical :
    lower 1342 = 1252250000000000 ∧ lower 50 = 1252595545974728 ∧
    lower 32 = 1280592136428050 ∧ lower 47 = 1282564733503297 := by decide +kernel

/-- No choice of 104 addresses, including choices outside the 599,
extends the disk past this exact value. -/
theorem budget (R : ℝ) :
    (∃ s : List Address, s.toFinset.card ≤ 104 ∧ CoversDisk s R) ↔
      R ≤ 1282564733503297 := by
  obtain ⟨_,_,_,_,_,_,size,more,_⟩ := counts
  constructor
  · rintro ⟨s,c,h⟩
    by_contra! lt
    have sub : required 1282564733503298 ⊆ s := by
      intro i hi
      have il : lower i ≤ 1282564733503297 := Nat.le_of_lt_succ (member.mp hi)
      have q : (lower i : ℝ) ≤ 1282564733503297 := by exact_mod_cast il
      exact (full.mp h).2 i (q.trans_lt lt)
    have h' : CoversDisk s (↑(1282564733503298 : ℕ)) :=
      least.mpr ⟨by decide +kernel, sub⟩
    have bad := (cost.mp ⟨s,c,h'⟩).2
    rw [more] at bad
    exact (by decide : ¬ (105 ≤ (104 : ℕ))) bad
  intro le
  refine ⟨required 1282564733503297, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (distinct _),size]
  refine full.mpr ⟨le.trans (by norm_num), ?_⟩
  intro i hi
  apply member.mpr
  have p : (lower i : ℝ) < 1282564733503297 := lt_of_lt_of_le hi le
  exact_mod_cast p

end CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.full
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.member
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.distinct
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.least
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.cost
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.counts
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.critical
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.budget
