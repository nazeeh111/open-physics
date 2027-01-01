import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-!
The low-participation obstruction uses the kernel in a product of one chosen
axis per spin. This file verifies ordering of an arbitrary finite zero sum of
two-endpoint columns and a linear-algebra step giving a complete family.
No compatibility of energy, dynamics, or implementation is assumed in Lean.
-/
namespace Participation

variable {I V : Type*}

abbrev Word (V : Type*) := V → ZMod 2

def Short (x : Word V) : Prop :=
  ∃ a b : V, ∀ t, t ≠ a → t ≠ b → x t = 0

theorem other_end {x : Word V} {j : V} (h : Short x) (hj : x j ≠ 0) :
    ∃ b : V, ∀ t, t ≠ j → t ≠ b → x t = 0 := by
  obtain ⟨a,b,h⟩ := h
  by_cases ha : j = a
  · subst a
    exact ⟨b,h⟩
  have hb : j = b := by
    by_contra ne
    exact hj (h j ha ne)
  subst b
  exact ⟨a,fun t ht hu => h t hu ht⟩

theorem joining {x y : Word V} {j : V} (hx : Short x) (hy : Short y)
    (hj : x j ≠ 0) (hk : y j ≠ 0) : Short (x + y) := by
  obtain ⟨a,ha⟩ := other_end hx hj
  obtain ⟨b,hb⟩ := other_end hy hk
  refine ⟨a,b, fun t hta htb => ?_⟩
  by_cases h : t = j
  · subst t
    have two : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u + v = 0 := by decide
    exact two _ _ hj hk
  · simp only [Pi.add_apply, ha t h hta, hb t h htb, add_zero]

/-- Every prefix has at most two endpoints and the path ends at zero. -/
def Route (d : I → Word V) : Word V → List I → Prop
  | x, [] => x = 0
  | x, i :: tail => Short x ∧ Route d (x + d i) tail

theorem order_moves [DecidableEq I] (d : I → Word V) (S : Finset I)
    (cols : ∀ i, Short (d i)) (x : Word V) (hx : Short x)
    (closes : x + ∑ i ∈ S, d i = 0) :
    ∃ l : List I, l.Nodup ∧ l.toFinset = S ∧ Route d x l := by
  classical
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases e : S = ∅
    · subst S
      simp only [Finset.sum_empty, add_zero] at closes
      exact ⟨[],by simp,by simp,by simpa [Route] using closes⟩
    have pick : ∃ i ∈ S, Short (x + d i) := by
      by_cases h : x = 0
      · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr e
        exact ⟨i,hi,by simpa [h] using cols i⟩
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      change x j ≠ 0 at hj
      have exists_i : ∃ i ∈ S, d i j ≠ 0 := by
        by_contra none
        have hall : ∀ i ∈ S, d i j = 0 := by
          intro i hi
          by_contra ne
          exact none ⟨i,hi,ne⟩
        have hz := congrFun closes j
        simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero hall,
                   add_zero, Pi.zero_apply] at hz
        exact hj hz
      obtain ⟨i,hi,hn⟩ := exists_i
      exact ⟨i,hi,joining hx (cols i) hj hn⟩
    obtain ⟨i,hi,hh⟩ := pick
    have rest : (x+d i) + ∑ j ∈ S.erase i, d j = 0 := by
      rw [add_assoc, Finset.add_sum_erase S d hi]
      exact closes
    obtain ⟨l,hn,hf,hr⟩ := ih (S.erase i) (Finset.erase_ssubset hi) (x+d i) hh rest
    refine ⟨i::l, List.nodup_cons.mpr ⟨?_,hn⟩, ?_, ?_⟩
    · intro hm
      have h : i ∈ l.toFinset := by simpa using hm
      rw [hf] at h
      exact (Finset.mem_erase.mp h).1 rfl
    · simp [hf, Finset.insert_erase hi]
    · exact And.intro hx hr

theorem kernel_path [DecidableEq I] [Nonempty V] (d : I → Word V)
    (S : Finset I) (cols : ∀ i, Short (d i)) (closes : ∑ i ∈ S, d i = 0) :
    ∃ l : List I, l.Nodup ∧ l.toFinset = S ∧ Route d 0 l := by
  obtain ⟨j⟩ := ‹Nonempty V›
  exact order_moves d S cols 0 ⟨j,j,fun _ _ _ => rfl⟩ (by simp [closes])

theorem css_axis (a b : ℕ) (h : a+b ≤ 5) : a ≤ 2 ∨ b ≤ 2 := by omega

theorem pauli_axis (a b c : ℕ) (h : a+b+c ≤ 4) :
    b+c ≤ 2 ∨ a+c ≤ 2 ∨ a+b ≤ 2 := by omega

/- In the application orthogonal complements reverse order and take an
intersection to a sum. The remaining modular-lattice step is purely linear. -/
theorem complete {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    (S T R : Submodule k E) (h : S ≤ R) :
    R ⊓ (T ⊔ S) = S ⊔ (T ⊓ R) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨t,ht,s,hs,hx'⟩ := Submodule.mem_sup.mp hx.2
    have hr : t ∈ R := by
      have h' : t+s ∈ R := hx'.symm ▸ hx.1
      simpa using R.sub_mem h' (h hs)
    exact Submodule.mem_sup.mpr ⟨s,hs,t,⟨ht,hr⟩,by rw [add_comm,hx']⟩
  · exact sup_le (le_inf h le_sup_right)
      (le_inf inf_le_right (le_trans inf_le_left le_sup_left))

end Participation

#print axioms Participation.other_end
#print axioms Participation.joining
#print axioms Participation.order_moves
#print axioms Participation.kernel_path
#print axioms Participation.css_axis
#print axioms Participation.pauli_axis
#print axioms Participation.complete
