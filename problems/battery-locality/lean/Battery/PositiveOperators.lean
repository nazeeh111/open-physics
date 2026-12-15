import Battery.Positive
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.Star.SelfAdjoint

/-!
# Operator products over disjoint families

The ring need not commute.  Only operators attached to disjoint supports must commute.
-/

noncomputable section
open Finset
open scoped Classical Function
namespace Battery.Positive

variable {ι J R : Type*} [Ring R]

/-- Commutation supplied by disjoint supports. -/
def LocalCommute (S : Finset J) (U : J → Finset ι) (X : J → R) : Prop :=
  ∀ j ∈ S, ∀ l ∈ S, Disjoint (U j) (U l) → Commute (X j) (X l)

/-- The ordinary unordered product of commuting operators, extended by zero off its
domain.  All products used in the packing sums are on its commuting domain. -/
def opProd (X : J → R) (M : Finset J) : R :=
  if hc : (M : Set J).Pairwise (Commute on X) then M.noncommProd X hc else 0

@[simp] theorem opProd_empty (X : J → R) : opProd X ∅ = 1 := by
  simp [opProd]

variable {X : J → R} {M N : Finset J} {j : J}

theorem opProd_eq (hc : (M : Set J).Pairwise (Commute on X)) :
    opProd X M = M.noncommProd X hc := dif_pos hc

theorem opProd_insert [DecidableEq J] (hj : j ∉ M)
    (hc : (↑(insert j M) : Set J).Pairwise (Commute on X)) :
    opProd X (insert j M) = X j * opProd X M := by
  have hc' : (M : Set J).Pairwise (Commute on X) :=
    hc.mono fun _ h => mem_insert_of_mem h
  rw [opProd_eq hc, opProd_eq hc', noncommProd_insert_of_not_mem _ _ _ _ hj]

/-- Multiplication by any subproduct of the same idempotents has no effect. -/
theorem opProd_absorb (hc : (M : Set J).Pairwise (Commute on X))
    (hp : ∀ j ∈ M, X j * X j = X j) (hn : N ⊆ M) :
    opProd X M * opProd X N = opProd X M := by
  classical
  have hc' : (N : Set J).Pairwise (Commute on X) := hc.mono hn
  rw [opProd_eq hc, opProd_eq hc']
  refine noncommProd_induction N X hc' (fun y => M.noncommProd X hc * y = M.noncommProd X hc)
    ?_ (mul_one _) ?_
  · intro x y hx hy
    rw [← mul_assoc, hx, hy]
  · intro j hj
    rw [← noncommProd_erase_mul M (hn hj) X hc, mul_assoc, hp j (hn hj)]

/-- Commutation with every factor suffices, with no condition on unrelated labels. -/
theorem commute_opProd {Y : R} (hc : (M : Set J).Pairwise (Commute on X))
    (hy : ∀ j ∈ M, Commute Y (X j)) : Commute Y (opProd X M) := by
  rw [opProd_eq hc]
  exact noncommProd_commute M X hc Y hy

theorem opProd_selfAdjoint [StarRing R] (hc : (M : Set J).Pairwise (Commute on X))
    (hp : ∀ j ∈ M, IsSelfAdjoint (X j)) : IsSelfAdjoint (opProd X M) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | @insert j M hj ih =>
    have hc' : (M : Set J).Pairwise (Commute on X) :=
      hc.mono fun _ h => mem_insert_of_mem h
    have ha := ih hc' (fun l hl => hp l (mem_insert_of_mem hl))
    rw [opProd_insert hj hc]
    apply ((hp j (mem_insert_self _ _)).commute_iff ha).mp
    refine commute_opProd hc' fun l hl => ?_
    exact hc (mem_insert_self _ _) (mem_insert_of_mem hl) (fun h => hj (h ▸ hl))

variable [DecidableEq ι] {S : Finset J} {U : J → Finset ι} {V : Finset ι}

theorem LocalCommute.on_packing (h : LocalCommute S U X) (hM : M ∈ packings S U V) :
    (M : Set J).Pairwise (Commute on X) := by
  obtain ⟨hs, -, hd⟩ := mem_packings.mp hM
  exact fun j hj l hl hne => h j (hs hj) l (hs hl) (hd hj hl hne)

/-- The operator packing polynomial at the specified activities. -/
def opSum (S : Finset J) (U : J → Finset ι) (X : J → R) (V : Finset ι) : R :=
  ∑ M ∈ packings S U V, opProd X M

theorem opSum_empty (X : J → R) (hne : ∀ j ∈ S, (U j).Nonempty) :
    opSum S U X ∅ = 1 := by
  simp [opSum, packings_empty hne]

theorem LocalCommute.opSum_recurrence [DecidableEq J] (h : LocalCommute S U X)
    (V : Finset ι) (i : ι) :
    opSum S U X V = opSum S U X (V.erase i) +
      ∑ j ∈ through S U V i, X j * opSum S U X (V \ U j) := by
  unfold opSum
  rw [packing_sum S U V i]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  exact sum_congr rfl fun M hM => opProd_insert
    (notMem_packing_sdiff (mem_through.mp hj).2.1 hM) (h.on_packing (insert_packing hj hM))

end Battery.Positive
