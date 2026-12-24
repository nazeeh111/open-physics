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

-- Use the coefficient definition of the degree sum directly.
example (hm : 2 ≤ m) (n : ℕ) (P : AddMonoidAlgebra ℂ (Fin m → ℤ)) :
    (∃ a : Angles m, a.word.steps = n ∧ a.word.matrix 0 0 = P) ↔
      (synthesize (⟨0, by omega⟩ : Fin m)
        (∑ j : Fin m, P.support.sup (fun k => (k j).natAbs)) P).Nonempty ∧
      ∃ k : ℕ, n = (∑ j : Fin m, P.support.sup (fun w => (w j).natAbs)) + 2*k :=
  spectrum hm n P

example (j : Fin m) (n : ℕ) (P Q : Laurent m) :
    Word n P Q ↔ ∃ c ∈ synthesize j n P, ∃ u : ℂ, unitPhase u ∧ Q = scalar u * c.row.2 :=
  synthesize_classes j n P Q

example (j : Fin m) (n : ℕ) (P : Laurent m) (c : Circuit m)
    (h : c ∈ synthesize j n P) :
    c.valid ∧ c.steps = n ∧ c.matrix = !![P, c.row.2; -adjoint c.row.2, adjoint P] :=
  synthesize_matrix j h

-- Universally quantify over the last signal and the choice of square root.
example (n : ℕ) (P Q : Laurent m) (h : Word (n+1) P Q) (hd : total P = n+1)
    (j : Fin m) (u : ℂ) (hu : unitPhase u) (hp : 0 < widthAt P j)
    (he : ∀ k, k j = (widthAt P j : ℤ) → P k = u^2 * Q k) :
    legal n (peel j u (P,Q)) ∧ total (peel j u (P,Q)).1 = n :=
  prefix_length (r := (P,Q)) h hd ⟨hp,hu,he⟩

-- A positive case, its wrong-parity neighbor, and the published negative case.
example (k : ℕ) : (synthesize (0 : Fin 2) (2*k) (scalar 1)).Nonempty :=
  (phase_only _ _ _).mpr ⟨by simp [unitPhase], k, rfl⟩

example (k : ℕ) : ¬ (synthesize (0 : Fin 2) (2*k+1) (scalar 1)).Nonempty := by
  intro h
  obtain ⟨_,a,he⟩ := (phase_only _ _ _).mp h
  omega

example (n : ℕ) : ¬ ∃ a : Angles 2, a.word.steps = n ∧
    a.word.matrix 0 0 = nemethP (25 * (Real.sqrt (37*493) : ℂ)) :=
  nemeth_all_lengths n

example : ∃ P Q : AddMonoidAlgebra ℂ (Fin 2 → ℤ),
    P * adjoint P + Q * adjoint Q = 1 ∧
    ∀ n : ℕ, ¬ ∃ a : Angles 2, a.word.steps = n ∧ a.word.matrix 0 0 = P :=
  norm_without_synthesis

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
#print axioms MQSP.Word.length
#print axioms MQSP.exact_lengths
#print axioms MQSP.Word.symmetries
#print axioms MQSP.Built.minimal_counts
#print axioms MQSP.greedy_step
#print axioms MQSP.prefix_length
#print axioms MQSP.greedy_sound
#print axioms MQSP.greedy_complete
#print axioms MQSP.greedy_pair
#print axioms MQSP.Word.minimal_lift
#print axioms MQSP.Word.compressed_cover
#print axioms MQSP.synthesize_matrix
#print axioms MQSP.synthesize_classes
#print axioms MQSP.greedy_synthesis
#print axioms MQSP.spectrum
#print axioms MQSP.residual_identity
#print axioms MQSP.Word.norm_identity
#print axioms MQSP.Word.zero_residual
#print axioms MQSP.Word.zero_partner
#print axioms MQSP.greedy_zero
#print axioms MQSP.phase_only
#print axioms MQSP.Word.corner_test
#print axioms MQSP.nemeth_corners
#print axioms MQSP.nemeth_all_lengths
#print axioms MQSP.GaussianTerms.integer_identity
#print axioms MQSP.GaussianTerms.norm_raw
#print axioms MQSP.nemeth_norm
#print axioms MQSP.nemeth_obstruction
#print axioms MQSP.norm_without_synthesis
