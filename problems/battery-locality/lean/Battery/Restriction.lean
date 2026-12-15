import Battery.Degree
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Exact charger components by finite subset inversion

This argument allows overlaps, coincidences of charging supports, arbitrary
cancellation across supplied terms, and terms supported on the auxiliary alone.
-/

noncomputable section
open Finset
namespace Battery.Restriction

variable {ι β A : Type*} [DecidableEq ι]

section Inversion
variable [AddCommGroup A]

/-- Inversion of sums on the Boolean lattice, defined by strict subsets. -/
def component (f : Finset ι → A) (S : Finset ι) : A :=
  S.strongInductionOn (p := fun _ => A) fun B ih =>
    f B - ∑ T ∈ B.ssubsets.attach, ih T.1 (mem_ssubsets.mp T.property)

theorem component_eq (f : Finset ι → A) (S : Finset ι) :
    component f S = f S - ∑ T ∈ S.ssubsets, component f T := by
  unfold component
  rw [strongInductionOn_eq]
  exact congrArg (f S - ·) (sum_attach _ _)

theorem recover (f : Finset ι → A) (S : Finset ι) :
    (∑ T ∈ S.powerset, component f T) = f S := by
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl S)), component_eq f S]
  exact add_sub_cancel _ _

end Inversion

variable [Ring A] [StarRing A]

theorem component_sa (f : Finset ι → A) (h : ∀ S, IsSelfAdjoint (f S)) (S : Finset ι) :
    IsSelfAdjoint (component f S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [component_eq]
    refine (h S).sub ?_
    rw [isSelfAdjoint_iff, star_sum]
    exact sum_congr rfl fun T hT => (ih T (mem_ssubsets.mp hT)).star_eq

theorem component_commute (f : Finset ι → A) (X : A) (U : Finset ι)
    (h : ∀ S, Disjoint S U → Commute (f S) X) (S : Finset ι) (hs : Disjoint S U) :
    Commute (component f S) X := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [component_eq]
    refine (h S hs).sub_left (Commute.sum_left _ _ _ fun T hT => ?_)
    have ht := mem_ssubsets.mp hT
    exact ih T ht (hs.mono_left ht.1)

variable [Fintype β]

abbrev Index (β ι : Type*) := Σ _ : β, Finset ι

def supports (Y : β → Finset ι) : Finset (Index β ι) :=
  univ.sigma fun i => (Y i).powerset

def pieces (cut : Finset ι → β → A) (b : Index β ι) : A :=
  component (fun S => cut S b.1) b.2

theorem supports_card {q : ℕ} {Y : β → Finset ι} (hy : ∀ i, (Y i).card ≤ q) :
    ∀ b ∈ supports Y, b.2.card ≤ q :=
  fun b hb => (card_le_card (mem_powerset.mp (mem_sigma.mp hb).2)).trans (hy b.1)

theorem total (Y : β → Finset ι) (cut : Finset ι → β → A) :
    (∑ b ∈ supports Y, pieces cut b) = ∑ i, cut (Y i) i := by
  rw [supports, sum_sigma]
  exact sum_congr rfl fun i _ => recover (fun S => cut S i) (Y i)

variable [Algebra ℂ A] [StarModule ℂ A]

theorem restrict (Y : β → Finset ι) (cut : Finset ι → β → A)
    (he : ∀ S i, cut (Y i ∩ S) i = cut S i) (S : Finset ι) :
    Flags.retained (supports Y) (fun b => b.2) (pieces cut) S = ∑ i, cut S i := by
  rw [Flags.retained, sum_filter, supports, sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, ← he S i]
  have hf : (Y i).powerset.filter (fun T => T ⊆ S) = (Y i ∩ S).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, subset_inter_iff]
  rw [hf]
  exact recover (fun B => cut B i) (Y i ∩ S)

end Battery.Restriction
