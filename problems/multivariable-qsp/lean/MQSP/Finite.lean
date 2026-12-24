import MQSP.Greedy

/-! The two symmetry predicates in the compressed list can be decided on
the input supports alone, including when a reflected monomial is absent. -/
noncomputable section
namespace MQSP
open scoped Classical

variable {m : ℕ} {P Q : Laurent m} {r : Row m} {d : Count m} {k : Lattice m}

/-- Check exactly the coefficients in the union, reading their reflected values. -/
def finiteChecks (d : Count m) (r : Row m) : Prop :=
  ∀ k ∈ r.1.support ∪ r.2.support,
    fits d k ∧ r.1 (-k) = r.1 k ∧ r.2 (-k) = -r.2 k

theorem outside_support (h : k ∉ r.1.support ∪ r.2.support) :
    r.1 k = 0 ∧ r.2 k = 0 := by
  simpa only [Finset.mem_union,Finsupp.mem_support_iff,not_or,not_not] using h

theorem finiteChecks_iff (d : Count m) (r : Row m) :
    finiteChecks d r ↔ mirrors r ∧ inBox d r := by
  constructor
  · intro h
    constructor
    · intro k
      by_cases hk : k ∈ r.1.support ∪ r.2.support
      · exact (h k hk).2
      obtain ⟨a,b⟩ := outside_support hk
      by_cases hn : -k ∈ r.1.support ∪ r.2.support
      · obtain ⟨_,e,f⟩ := h (-k) hn
        rw [neg_neg,a] at e
        rw [neg_neg,b] at f
        rw [a,b,neg_zero]
        exact ⟨e.symm,neg_eq_zero.mp f.symm⟩
      · rw [a,b,neg_zero]
        exact outside_support hn
    · intro k hn
      exact outside_support (fun hk => hn (h k hk).1)
  · rintro ⟨h,b⟩ k hk
    refine ⟨?_,h k⟩
    by_contra hn
    obtain ⟨a,c⟩ := b k hn
    simp [Finset.mem_union,Finsupp.mem_support_iff,a,c] at hk

/-- A purely finite form of the eligibility test. Equality of these
lists lets one substitute the finite predicate before greedy recovery. -/
def finitePartners (P : Laurent m) : Finset (Laurent m) :=
  ((factorsToTest (coreResidual P)).image (render (degrees P))).filter fun Q =>
    unitPhase (endpoint P) ∧ finiteChecks (degrees P) (P,Q)

theorem finitePartners_eq (P : Laurent m) : finitePartners P = compressed P := by
  simp only [finitePartners,compressed,finiteChecks_iff]

/-- Complete negative certificate at arbitrary length. At an admissible
length every retained phase representative must fail. -/
theorem rejection_iff (hm : 2 ≤ m) (n : ℕ) (P : Laurent m) :
    (¬ ∃ a : Angles m, a.word.steps = n ∧ a.word.matrix 0 0 = P) ↔
      n < total P ∨ (n - total P) % 2 ≠ 0 ∨
      ∀ Q ∈ finitePartners P, greedy (total P) (P,Q) = none := by
  rw [← greedy_synthesis hm,finitePartners_eq,synthesize_iff]
  let j : Fin m := ⟨0,by omega⟩
  constructor
  · intro hn
    by_cases h : n < total P
    · exact Or.inl h
    by_cases e : (n - total P) % 2 ≠ 0
    · exact Or.inr (.inl e)
    refine Or.inr (.inr ?_)
    intro Q _
    cases hg : greedy (total P) (P,Q) with
    | none => rfl
    | some a =>
      exact (hn ⟨Q,(greedy_pair j n P Q).mpr
        ⟨⟨(n-total P)/2,by omega⟩,a,hg⟩⟩).elim
  · rintro h ⟨Q,hQ⟩
    obtain ⟨t,ht⟩ := hQ.length
    obtain ⟨z,hz,hc⟩ := hQ.compressed_cover
    obtain ⟨a,ha⟩ := ((greedy_pair j _ _ _).mp (hQ.rotate z hz)).2
    rcases h with hl | hp | hr
    · omega
    · omega
    · rw [hr _ hc] at ha
      contradiction

end MQSP
