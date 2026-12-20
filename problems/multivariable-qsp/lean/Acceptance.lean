import MQSP

open MQSP
open scoped Classical

section
variable {m : ℕ}

-- The input on the left consists of the length and Laurent target only.
example (hm : 2 ≤ m) (n : ℕ) (P : AddMonoidAlgebra ℂ (Fin m → ℤ)) :
    (recover (⟨0, by omega⟩ : Fin m) n P).Nonempty ↔
    ∃ a : Angles m, a.word.steps = n ∧ a.word.matrix 0 0 = P :=
  real_synthesis hm n P

example (j : Fin m) (n : ℕ) (P : Laurent m) (c : Circuit m)
    (h : c ∈ recover j n P) :
    c.valid ∧ c.steps = n ∧
    c.matrix = !![P, c.row.2; -adjoint c.row.2, adjoint P] :=
  recovered_matrix j n P c h

example (j : Fin m) (n : ℕ) (P Q : Laurent m) :
    Word n P Q ↔ ∃ c ∈ recover j n P, ∃ z : ℂ, unitPhase z ∧ Q = scalar z * c.row.2 :=
  recover_all_classes j n P Q

example (n : ℕ) : recover (0 : Fin 2) n 0 = ∅ := zero_impossible _ _

example (z : ℂ) (hz : unitPhase z) (k : ℕ) :
    (recover (0 : Fin 2) (2*k) (scalar z)).Nonempty := by
  rw [recover_iff]
  have h : legal 0 ((scalar z, 0) : Row 2) := Word.start _ hz
  have hp := h.pad_more 0 k
  rw [zero_add] at hp
  exact ⟨0, hp⟩

example (a b : Fin m) (z : ℂ) (hz : unitPhase z) :
    (recover a 2 (lstep b 1 (lstep a z (scalar 1) 0) (rstep a z (scalar 1) 0))).Nonempty := by
  rw [recover_iff]
  have ho : unitPhase 1 := by simp [unitPhase]
  exact ⟨_, ((Word.start _ ho).append a _ hz).append b _ ho⟩

end

#print axioms MQSP.Built.det
#print axioms MQSP.Built.rotate
#print axioms MQSP.Word.lift
#print axioms MQSP.factorsToTest_cover
#print axioms MQSP.factorsToTest_sound
#print axioms MQSP.all_partners
#print axioms MQSP.projection
#print axioms MQSP.projectTest_spec
#print axioms MQSP.legal.reduction
#print axioms MQSP.search_sound
#print axioms MQSP.search_complete
#print axioms MQSP.recover_iff
#print axioms MQSP.recover_sound
#print axioms MQSP.recover_all_classes
#print axioms MQSP.adjoint_single
#print axioms MQSP.Circuit.matrix_eq
#print axioms MQSP.recovered_matrix
#print axioms MQSP.synthesis
#print axioms MQSP.real_synthesis
#print axioms MQSP.zero_impossible
