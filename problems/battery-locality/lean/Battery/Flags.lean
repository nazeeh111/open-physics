import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact evaluation of the compression at imaginary argument.
Use the unnormalized interval vectors of squared lengths d M. Their
Gram entry is min (d M) (d N). The products of amplitudes live outside it. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

namespace Battery.Flags
variable {J : Type*} [DecidableEq J]

def amp (s : J → ℝ) (M : Finset J) : ℝ := ∏ j ∈ M, s j

def weight (s : J → ℝ) (d : Finset J → ℝ) (M : Finset J) : ℝ :=
  d M * (amp s M)^2

def gram (s : J → ℝ) (d : Finset J → ℝ) (M N : Finset J) : ℝ :=
  min (d M) (d N) * amp s M * amp s N

def v (s : J → ℝ) (y : ℝ) (z : ℂ) (j : J) : ℂ :=
  (s j : ℂ) * (1 - Complex.I * z / y) / 2

def u (s : J → ℝ) (y : ℝ) (z : ℂ) (j : J) : ℂ :=
  (s j : ℂ) * (1 + Complex.I * z / y) / 2

def den (s : J → ℝ) (y : ℝ) (z : ℂ) (A : Finset J) : ℂ :=
  ∏ j ∈ A, (1 + u s y z j * v s y z j)

/-- Matrix entry of the tensor product, before division by the common denominator. -/
def numerator (s : J → ℝ) (y : ℝ) (z : ℂ) (A M N : Finset J) : ℂ :=
  if M \ A = N \ A then
    (∏ j ∈ M ∩ A, v s y z j) * ∏ j ∈ N ∩ A, u s y z j
  else 0

def entry (s : J → ℝ) (y : ℝ) (z : ℂ) (A M N : Finset J) : ℂ :=
  numerator s y z A M N / den s y z A

omit [DecidableEq J] in
lemma plus_eval (s : J → ℝ) {y : ℝ} (hy : 0 < y) (j : J) :
    u s y (Complex.I * y) j = 0 ∧ v s y (Complex.I * y) j = (s j : ℂ) := by
  have h : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  simp [u, v, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I, neg_div, h]
  ring

theorem entry_plus (s : J → ℝ) {y : ℝ} (hy : 0 < y) (A M N : Finset J) :
    entry s y (Complex.I * y) A M N =
      if N = M \ A then (amp s (M ∩ A) : ℂ) else 0 := by
  have hu := fun j => (plus_eval s hy j).1
  have hv := fun j => (plus_eval s hy j).2
  have hd : den s y (Complex.I * y) A = 1 := by simp [den, hu]
  unfold entry numerator
  rw [hd, div_one]
  by_cases hN : N = M \ A
  · subst N
    have h1 : (M \ A) \ A = M \ A := by ext i; simp only [mem_sdiff, mem_inter, not_mem_empty]; tauto
    have h2 : (M \ A) ∩ A = ∅ := by ext i; simp only [mem_sdiff, mem_inter, not_mem_empty]; tauto
    simp [h1, h2, hv, amp]
  · rw [if_neg hN]
    split
    · rename_i hit
      obtain ⟨j, hj⟩ : (N ∩ A).Nonempty := by
        apply Classical.byContradiction
        intro hn
        apply hN
        rw [hit]
        ext i
        simp only [mem_sdiff]
        exact ⟨fun hi => ⟨hi, fun ha => hn ⟨i, mem_inter.mpr ⟨hi, ha⟩⟩⟩, And.left⟩
      rw [Finset.prod_eq_zero hj (hu j), mul_zero]
    · rfl

lemma amp_split (s : J → ℝ) (A M : Finset J) :
    amp s (M \ A) * amp s (M ∩ A) = amp s M := by
  have h : M \ (M ∩ A) = M \ A := by ext i; simp only [mem_sdiff, mem_inter, not_mem_empty]; tauto
  simpa only [h, amp] using Finset.prod_sdiff (f := s) (inter_subset_left (s₁ := M) (s₂ := A))

lemma coefficient_plus (s : J → ℝ) (d : Finset J → ℝ) {y : ℝ} (hy : 0 < y)
    (A M N : Finset J) (hm : d M ≤ d (M \ A)) :
    (gram s d M N : ℂ) * entry s y (Complex.I * y) A M N =
    if N = M \ A then (weight s d M : ℂ) else 0 := by
  rw [entry_plus s hy]
  split
  · rename_i h
    subst N
    rw [← Complex.ofReal_mul]
    congr 1
    rw [gram, min_eq_left hm, mul_assoc, amp_split, weight]
    ring
  · rw [mul_zero]

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- The unnormalized compression in an arbitrary complex operator algebra. -/
def block (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → B) (y : ℝ) (z : ℂ) (A : Finset J) (C : B) : B :=
  ∑ M ∈ L, ∑ N ∈ L, ((gram s d M N : ℂ) * entry s y z A M N) • (P M * C * P N)

def resolution (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → B) : B :=
  ∑ M ∈ L, (weight s d M : ℂ) • P M

theorem block_plus (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → B) {y : ℝ} (hy : 0 < y) (A : Finset J) (C : B)
    (closed : ∀ M ∈ L, M \ A ∈ L)
    (mono : ∀ M ∈ L, d M ≤ d (M \ A))
    (absorb : ∀ M ∈ L, P M * P (M \ A) = P M)
    (locality : ∀ M ∈ L, Commute C (P (M \ A))) :
    block L s d P y (Complex.I * y) A C = resolution L s d P * C := by
  unfold block resolution
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [Finset.sum_eq_single_of_mem (M \ A) (closed M hM)]
  · rw [coefficient_plus s d hy A M _ (mono M hM), if_pos rfl, mul_assoc, (locality M hM).eq,
        ← mul_assoc, absorb M hM, smul_mul_assoc]
  · intro N _ hn
    rw [coefficient_plus s d hy A M N (mono M hM), if_neg hn, zero_smul]

theorem normalized_plus (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → B) {y : ℝ} (hy : 0 < y)
    {T : Type*} (S : Finset T) (A : T → Finset J) (C : T → B)
    (closed : ∀ i ∈ S, ∀ M ∈ L, M \ A i ∈ L)
    (mono : ∀ i ∈ S, ∀ M ∈ L, d M ≤ d (M \ A i))
    (absorb : ∀ i ∈ S, ∀ M ∈ L, P M * P (M \ A i) = P M)
    (locality : ∀ i ∈ S, ∀ M ∈ L, Commute (C i) (P (M \ A i)))
    (D E : B) (hr : D * resolution L s d P = E) :
    D * (∑ i ∈ S, block L s d P y (Complex.I * y) (A i) (C i)) * D =
      E * (∑ i ∈ S, C i) * D := by
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [block_plus L s d P hy _ _ (closed i hi) (mono i hi) (absorb i hi) (locality i hi),
      ← mul_assoc, hr]

section Incidence
variable {ι : Type*}

/-- Each occupied label that is hit consumes a different site. -/
theorem occupied_le (U : J → Finset ι) (M A : Finset J) (Y : Finset ι)
    (overlap : ∀ j ∈ A, ∃ i ∈ Y, i ∈ U j)
    (hd : (M : Set J).PairwiseDisjoint U) : (M ∩ A).card ≤ Y.card := by
  classical
  have h : ∀ j : ↥(M ∩ A), ∃ i ∈ Y, i ∈ U j.val := fun j =>
    overlap j.val (mem_inter.mp j.property).2
  choose f hf hu using h
  have hfi : Set.InjOn f ↑(Finset.univ : Finset ↥(M ∩ A)) := by
    intro j _ l _ he
    apply Subtype.ext
    by_contra hne
    have dis := hd (mem_inter.mp j.property).1 (mem_inter.mp l.property).1 hne
    exact Finset.disjoint_left.mp dis (hu j) (he.symm ▸ hu l)
  simpa using Finset.card_le_card_of_injOn f (fun a _ => hf a) hfi

end Incidence
end Battery.Flags
