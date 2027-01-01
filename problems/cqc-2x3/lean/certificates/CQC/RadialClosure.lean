import CQC.RadialLimit

/-! Include the first omitted radius. Restrict the row proof input
to the needed indices before applying the all-rank implication. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

/-- Keep just the addresses that can meet the strict interior. -/
noncomputable def keep (s : List Address) (k : ℕ) : List Address :=
  s.filter (fun i => decide (lower i ≤ k))

theorem keep_mem {s : List Address} {k : ℕ} (pass : test s k = true) (i : Address) :
    i ∈ keep s k ↔ lower i ≤ k := by
  rw [keep,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun p => p.2, fun p => ⟨eligible pass i p,p⟩⟩

theorem keep_covers {s : List Address} {k : ℕ}
    (pass : test s k = true) (bound : k < 8512016523546276) :
    CoversDisk (keep s k) ((k : ℝ)+1) := by
  apply disk_of_needed (necessary (closed_test pass bound))
  intro i h
  apply (keep_mem pass i).mpr
  have q : lower i < k+1 := by
    change (lower i : ℝ) < (k:ℝ)+1 at h
    exact_mod_cast h
  exact Nat.le_of_lt_succ q

theorem keep_least {s u : List Address} {k : ℕ}
    (private_all : ∀ i, PrivateCorner i)
    (pass : test s k = true) (cov : CoversDisk u ((k : ℝ)+1)) :
    keep s k ⊆ u := by
  intro i hi
  apply indispensable (private_all i) cov
  have p := (keep_mem pass i).mp hi
  change (lower i : ℝ) < (k:ℝ)+1
  exact_mod_cast Nat.lt_succ_of_le p

theorem retained {s : List Address} {k : ℕ}
    (checked : ∀ i ∈ s, row i = true) : ∀ i ∈ keep s k, row i = true :=
  fun i hi => checked i (List.mem_filter.mp hi).1

end CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

/-- A threshold theorem that consumes only the interior row decisions. -/
theorem exact_purity {s : List Concrete.Address} {r : ℕ}
    (checked : ∀ i ∈ Concrete.Radial.Edge.keep s r, Concrete.row i = true)
    (pass : Concrete.Radial.test s r = true) (bound : r < 8512016523546276)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 1/2 + ((r : ℝ)+1)/20000000000000000) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm := by
  have hp := paired_frames ha hb
  exact measured_product hm (Concrete.Radial.product checked hp ⟨hm,ht⟩
    (Concrete.Radial.Edge.state (Concrete.Radial.Edge.keep_covers pass bound) hp ⟨hm,ht⟩ hq))

theorem first_omission {s : List Concrete.Address} {r : ℕ}
    (checked : ∀ i ∈ s, Concrete.row i = true)
    (pass : Concrete.Radial.test s r = true) (bound : r < 8512016523546276)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 1/2 + ((r : ℝ)+1)/20000000000000000) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  exact_purity (QA := QA) (RA := RA) (QB := QB) (RB := RB)
    (Concrete.Radial.Edge.retained checked) pass bound ha hb hm ht hq

end CQC.Cover.Support

#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.keep_mem
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.keep_covers
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.keep_least
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.retained
#print axioms CQC.Cover.Support.exact_purity
#print axioms CQC.Cover.Support.first_omission
