import MQSP.Divisors
import MQSP.Laurent

/-!
This reduction takes only n and P. The finite set does not depend on the
specified-pair test. If any pair tester is correct, its finite disjunction
decides the top-left problem. The equivalence for the actual word relation
has no oracle hypothesis.
-/

noncomputable section
namespace MQSP
open MvPolynomial ComplexConjugate
open scoped Classical

variable {m n : ℕ}

def residual (c : Count m) (p : Poly m) := p * cc p - weight c

def candidates (n : ℕ) (P : Laurent m) : Finset (Laurent m) :=
  (counts m n).biUnion fun c =>
    (factorsToTest (residual c (encode c P))).image (render c)

theorem Built.residual_eq {p q : Poly m} {c : Count m}
    (b : Built n c p q) : q * cc q = residual c p := by
  unfold residual
  rw [← b.det, sub_sub_cancel]

/-- Every achievable complement occurs up to a constant phase. -/
theorem Word.cover {P Q : Laurent m} (h : Word n P Q) :
    ∃ z, unitPhase z ∧ scalar z * Q ∈ candidates n P := by
  obtain ⟨c, p, q, b, rfl, rfl⟩ := h.lift
  obtain ⟨z, hz, hv⟩ := factorsToTest_cover b.residual_eq
  refine ⟨z, hz, Finset.mem_biUnion.mpr ⟨c, b.count_mem, ?_⟩⟩
  rw [encode_render]
  exact Finset.mem_image.mpr ⟨_, hv, render_scale c z q⟩

/-- Exact classification at length n, with both directions including phase. -/
theorem all_partners (P Q : Laurent m) :
    Word n P Q ↔ ∃ B ∈ candidates n P, Word n P B ∧
      ∃ z, unitPhase z ∧ Q = scalar z * B := by
  constructor
  · intro h
    obtain ⟨z, hz, hmem⟩ := h.cover
    refine ⟨_, hmem, h.rotate z hz, conj z, hz.bar, ?_⟩
    unfold scalar
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, mul_comm (conj z),
        show z * conj z = 1 from hz, add_zero]
    exact (one_mul Q).symm
  · rintro ⟨_, _, h, z, hz, rfl⟩
    exact h.rotate z hz

theorem projection (n : ℕ) (P : Laurent m) :
    (∃ Q, Word n P Q) ↔ ∃ Q ∈ candidates n P, Word n P Q := by
  constructor
  · rintro ⟨Q, h⟩
    obtain ⟨z, hz, hmem⟩ := h.cover
    exact ⟨_, hmem, h.rotate z hz⟩
  · rintro ⟨Q, _, h⟩
    exact ⟨Q, h⟩

def projectTest (test : ℕ → Laurent m → Laurent m → Bool)
    (n : ℕ) (P : Laurent m) : Bool :=
  decide (∃ Q ∈ candidates n P, test n P Q = true)

/-- The only interface hypothesis concerns tests on *specified* pairs. -/
theorem projectTest_spec (test : ℕ → Laurent m → Laurent m → Bool)
    (ht : ∀ k X Y, test k X Y = true ↔ Word k X Y)
    (n : ℕ) (P : Laurent m) :
    projectTest test n P = true ↔ ∃ Q, Word n P Q := by
  rw [projectTest, decide_eq_true_iff, projection]
  simp only [ht]

end MQSP
