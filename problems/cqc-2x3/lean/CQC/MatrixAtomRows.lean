import CQC.MatrixCatalog

/-! The four comparison restrictions survive the actual
rescalings and the weighted sums of the catalogue matrices. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Masks
open Fixed Finset

variable {i : Fin 7} {A : Coeff}

theorem Leg.scaled (h : Leg A i) (a b : ℝ) : Leg (rescale A a b) i := by
  refine ⟨?_,?_⟩
  · rw [rescale,rescale,h.1,mul_comm (scaleAt a b i)]
  intro j hj
  simp [rescale,(h.2 j hj).1,(h.2 j hj).2]

theorem Leg.weighted (h : Leg A i) (a b d : ℝ) : Leg (weights A a b d) i := by
  refine ⟨?_,?_⟩
  · simp only [weights,slice,add_comm (degU i) (degU 1),h.1]
  intro j hj
  simp [weights,slice,(h.2 j hj).1,(h.2 j hj).2]

theorem Leg.zero (h : Leg A i) (e : A 1 i = 0) : Silent A i := by
  intro j
  by_cases hj : j = 1
  · subst j; exact ⟨h.1.trans e,e⟩
  exact h.2 j hj

theorem Leg.cancel (h : Leg A i) (hi : i ≠ 1) {g : Row} (he : g i = A 1 i) :
    Silent (A - (2:ℝ) • crossForm (coord 1) g) i := by
  intro j
  have hn : coord 1 i = 0 := if_neg (Ne.symm hi)
  by_cases hj : j = 1
  · subst j
    have h1 : coord 1 1 = 1 := rfl
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,crossForm,Pi.add_apply,dyad,
      h1,hn,h.1,he]
    constructor <;> ring
  have h0 : coord 1 j = 0 := if_neg (Ne.symm hj)
  simp [crossForm,dyad,(h.2 j hj).1,(h.2 j hj).2,hn,h0]

theorem oriented_zero (q : BoundedLabel) (v : Bool) (x z : ℝ) (hi : i = 5 ∨ i = 6) :
    Silent (q.atom.atPoint x z v).N i := by
  cases v
  · have k : exchange i = 5 ∨ exchange i = 6 := by
      rcases hi with rfl|rfl
      · exact Or.inr rfl
      exact Or.inl rfl
    intro j
    exact ((bounded_zero q k).scaled (q.atom.p.factor z) (q.atom.q.factor x)) (exchange j)
  exact (bounded_zero q hi).scaled _ _

theorem bounded_atom (r : Entry) (u v : ℝ) (hi : i = 5 ∨ i = 6) :
    Silent (r.boundedAtom u v).N i :=
  Silent.combineN _ _ fun k => oriented_zero k.1 k.2 (r.x u) (r.z v) hi

theorem free_atom (r : Entry) (u v : ℝ) (hi : i = 2 ∨ i = 5 ∨ i = 6) :
    Silent (r.freeAtom u v).N i := by
  unfold Entry.freeAtom freeSum
  apply Silent.combineN
  intro k
  exact ((free_zero k hi).scaled _ _).weighted _ _ _

theorem atom_leg (r : Entry) (u v : ℝ) (hi : i = 2 ∨ i = 5) :
    Leg (r.freeAtom u v).D i := by
  let A := fun k : FreeLabel => k.atom.atPoint (r.z v) (r.freeMix u v k)
  have h (k : FreeLabel) : Leg (A k).D i :=
    ((free_leg k hi).scaled _ _).weighted _ _ _
  change Leg (Atom.combine A fun _ => 1).D i
  simp only [Leg,Atom.combine,one_mul]
  refine ⟨sum_congr rfl fun k _ => (h k).1,?_⟩
  intro j hj
  exact ⟨sum_eq_zero fun k _ => ((h k).2 j hj).1,sum_eq_zero fun k _ => ((h k).2 j hj).2⟩

end CQC.Cover.Boxes.Recorded.Masks
