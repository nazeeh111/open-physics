import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
The deterministic buffer argument for strict descent with equal penalties.
A state is the finite set of violated checks. A move toggles its whole
support. The hypotheses below abstract the geometry of the trapped word D.
The radius estimate supplying a small initial potential is external.
-/

open Finset
namespace Traps

variable {J I : Type*} [DecidableEq J]

def toggle (x m : Finset J) : Finset J := (x \ m) ∪ (m \ x)

abbrev Improves (x m : Finset J) := (toggle x m).card < x.card

noncomputable def potential (w : J → ℝ) (D x : Finset J) : ℝ := ∑ j ∈ x \ D, w j

/-- The threshold t is a lower bound for exterior weights in any move
that touches D. The comparison of weights is local to each move. -/
structure Local (w : J → ℝ) (D : Finset J) (t : ℝ) (m : Finset J) : Prop where
  lower : 2 ≤ m.card
  upper : m.card ≤ 6
  separated : (m ∩ D).card ≤ 1
  comparable : ∀ i ∈ m, ∀ j ∈ m, 5 * w i ≤ 6 * w j
  near : ¬ Disjoint m D → ∀ j ∈ m \ D, t ≤ w j

variable {w : J → ℝ} {D x y m : Finset J} {t : ℝ}

theorem split_disjoint (x m : Finset J) : Disjoint (x \ m) (m \ x) :=
  disjoint_left.mpr fun _ hx hm => (mem_sdiff.mp hx).2 (mem_sdiff.mp hm).1

/-- A strict improvement removes a strict majority of the toggled checks. -/
theorem improves_iff (x m : Finset J) : Improves x m ↔ m.card < 2 * (m ∩ x).card := by
  unfold Improves toggle
  rw [card_union_of_disjoint (split_disjoint x m)]
  have hx := card_sdiff_add_card_inter x m
  rw [inter_comm x m] at hx
  have hm := card_sdiff_add_card_inter m x
  omega

/-- Even the heaviest possible newly created violations weigh less than
the removed ones. The cardinality comparison uses the bound of six. -/
theorem weighted_drop (pos : ∀ j, 0 < w j) (loc : Local w D t m)
    (h : Improves x m) : (∑ j ∈ toggle x m, w j) < ∑ j ∈ x, w j := by
  obtain ⟨k,hk,hmin⟩ := exists_min_image m w (card_pos.mp (lt_of_lt_of_le (by decide) loc.lower))
  have count : 6 * (m \ x).card < 5 * (m ∩ x).card := by
    have := (improves_iff x m).mp h
    have := card_sdiff_add_card_inter m x
    have := loc.upper
    omega
  have realCount : 6 * ((m \ x).card : ℝ) < 5 * ((m ∩ x).card : ℝ) := by
    exact_mod_cast count
  have added := sum_le_card_nsmul (m \ x) (fun i => 5 * w i) (6 * w k)
    (fun i hi => loc.comparable i (mem_sdiff.mp hi).1 k hk)
  have removed := card_nsmul_le_sum (m ∩ x) w (w k)
    (fun i hi => hmin i (mem_inter.mp hi).1)
  rw [← mul_sum, nsmul_eq_mul] at added
  rw [nsmul_eq_mul] at removed
  have less : (∑ j ∈ m \ x, w j) < ∑ j ∈ m ∩ x, w j := by
    linarith only [added, removed, mul_lt_mul_of_pos_right realCount (pos k)]
  unfold toggle
  rw [sum_union (split_disjoint x m)]
  apply lt_of_lt_of_eq (add_lt_add_left less (∑ j ∈ x \ m, w j))
  rw [inter_comm m x, ← sum_union (disjoint_sdiff_inter x m), sdiff_union_inter]

/-- One exterior defect on such a move would consume the whole budget. -/
theorem avoids (pos : ∀ j, 0 < w j) (loc : Local w D t m)
    (small : potential w D x < t) (h : Improves x m) : Disjoint m D := by
  by_contra touch
  have sub : m ∩ x ⊆ m ∩ D := by
    intro j hj
    obtain ⟨hm,hx⟩ := mem_inter.mp hj
    refine mem_inter.mpr ⟨hm, ?_⟩
    by_contra outside
    have near := loc.near touch j (mem_sdiff.mpr ⟨hm,outside⟩)
    have cost : w j ≤ potential w D x :=
      single_le_sum (fun i _ => (pos i).le) (mem_sdiff.mpr ⟨hx,outside⟩)
    exact (not_le.mpr small) (near.trans cost)
  have few := (card_le_card sub).trans loc.separated
  have := (improves_iff x m).mp h
  have := loc.lower
  omega

theorem exterior_decision (x : Finset J) (away : Disjoint m D) :
    Improves (x \ D) m ↔ Improves x m := by
  have same : m ∩ (x \ D) = m ∩ x := by
    ext j
    by_cases hj : j ∈ m
    · simp [hj, disjoint_left.mp away hj]
    · simp [hj]
  rw [improves_iff, improves_iff, same]

theorem exterior_toggle (x m D : Finset J) :
    toggle x m \ D = toggle (x \ D) (m \ D) := by
  ext j
  by_cases hj : j ∈ D <;> simp [toggle, hj]

theorem accepted_step (pos : ∀ j, 0 < w j) (loc : Local w D t m)
    (small : potential w D x < t) (h : Improves x m) :
    Disjoint m D ∧ potential w D (toggle x m) < potential w D x := by
  have away := avoids pos loc small h
  refine ⟨away, ?_⟩
  unfold potential
  rw [exterior_toggle, sdiff_eq_self_of_disjoint away]
  exact weighted_drop pos loc ((exterior_decision x away).mpr h)

/-- Run any fixed list of proposals. Record accepted move labels in order
so that two different corrections with the same support remain distinct. -/
def sweep (support : I → Finset J) : List I → Finset J → List I × Finset J
  | [], x => ([], x)
  | i :: rest, x =>
      if Improves x (support i) then
        let next := sweep support rest (toggle x (support i))
        (i :: next.1, next.2)
      else sweep support rest x

variable {support : I → Finset J}

/-- The invariant applies to every finite prefix, including a schedule
chosen to consist entirely of accepted moves. -/
theorem protected_sweep (pos : ∀ j, 0 < w j) (locality : ∀ i, Local w D t (support i))
    (order : List I) (small : potential w D x < t) :
    potential w D (sweep support order x).2 ≤ potential w D x ∧
    (sweep support order x).2 ∩ D = x ∩ D ∧
    ∀ i ∈ (sweep support order x).1, Disjoint (support i) D := by
  induction order generalizing x with
  | nil => simp [sweep]
  | cons i rest ih =>
    rw [sweep]
    split
    · rename_i h
      obtain ⟨away,drop⟩ := accepted_step pos (locality i) small h
      obtain ⟨bound,trap,safe⟩ := ih (drop.trans small)
      refine ⟨bound.trans drop.le, trap.trans ?_, ?_⟩
      · ext j
        by_cases hj : j ∈ D
        · simp [toggle, hj, disjoint_left.mp away.symm hj]
        · simp [hj]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact away
        · exact safe a ha
    · exact ih small

/-- A trapped and a clean input agree on every accepted correction and
retain the same exterior syndrome after the entire schedule. -/
theorem same_corrections (pos : ∀ j, 0 < w j) (locality : ∀ i, Local w D t (support i))
    (order : List I) (small : potential w D x < t) (same : x \ D = y \ D) :
    (sweep support order x).1 = (sweep support order y).1 ∧
    (sweep support order x).2 \ D = (sweep support order y).2 \ D := by
  induction order generalizing x y with
  | nil => exact ⟨rfl,same⟩
  | cons i rest ih =>
    have agree : Improves x (support i) ↔ Improves y (support i) := by
      by_cases away : Disjoint (support i) D
      · rw [← exterior_decision x away, ← exterior_decision y away, same]
      · have smallY : potential w D y < t := by
          unfold potential at small ⊢
          rwa [← same]
        exact iff_of_false (fun h => away (avoids pos (locality i) small h))
          (fun h => away (avoids pos (locality i) smallY h))
    simp only [sweep]
    by_cases h : Improves x (support i)
    · rw [if_pos h, if_pos (agree.mp h)]
      have drop := (accepted_step pos (locality i) small h).2
      have next : toggle x (support i) \ D = toggle y (support i) \ D := by
        rw [exterior_toggle, exterior_toggle, same]
      obtain ⟨labels,exterior⟩ := ih (drop.trans small) next
      exact ⟨congrArg (List.cons i) labels, exterior⟩
    · rw [if_neg h, if_neg (mt agree.mpr h)]
      exact ih small same

end Traps

#print axioms Traps.split_disjoint
#print axioms Traps.improves_iff
#print axioms Traps.weighted_drop
#print axioms Traps.avoids
#print axioms Traps.exterior_decision
#print axioms Traps.exterior_toggle
#print axioms Traps.accepted_step
#print axioms Traps.protected_sweep
#print axioms Traps.same_corrections
