import Battery.Qubit

/-! # The effective charging locality counts just the nonidentity battery factors -/

noncomputable section
open Finset Matrix

namespace Battery.Qubit

variable {ι D : Type} [DecidableEq ι] [Fintype ι]

def padded (S : Finset ι) (x : (↥S → Bool) × D) : Basis ι D :=
  (fun i => if hi : i ∈ S then x.1 ⟨i, hi⟩ else false, x.2)

theorem Supported.charger {S : Finset ι} {A : Op ι D} (h : Supported S A) :
    ChargerOn S A := by
  refine ⟨Matrix.of fun a b => A (padded S a) (padded S b), ?_⟩
  intro x y
  rw [Matrix.of_apply]
  by_cases he : agreeOff S x.1 y.1
  · rw [if_pos he]
    let x' := padded S (cut S x.1, x.2)
    let y' := padded S (cut S y.1, y.2)
    have ha : ∀ i ∈ (univ \ S), Inactive i A := fun i hi => h i (mem_sdiff.mp hi).2
    have hx : blend (univ \ S) x' y = x := by
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases hi : i ∈ S
      · simp [blend, x', padded, cut, hi]
      · simpa [blend, hi] using (he i hi).symm
    have hy : blend (univ \ S) y x' = y' := by
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases hi : i ∈ S <;> simp [blend, x', y', padded, cut, hi]
    have eq := inactive_transfer _ ha x' y
    rwa [hx, hy] at eq
  · rw [if_neg he]
    by_contra hne
    exact he fun i hi => by
      by_contra hd
      exact hne ((h i hi).1 x y hd)

/-- Nontrivial sites, as detected by failure of the single-bit identity test. -/
def active (A : Op ι D) : Finset ι := by
  classical
  exact univ.filter fun i => ¬ Inactive i A

theorem active_iff (A : Op ι D) (i : ι) : i ∈ active A ↔ ¬ Inactive i A := by
  classical
  simp [active]

theorem active_on (A : Op ι D) : ChargerOn (active A) A := by
  apply Supported.charger
  intro i hi
  by_contra h
  exact hi ((active_iff A i).mpr h)

theorem active_le {S : Finset ι} {A : Op ι D} (h : ChargerOn S A) : active A ⊆ S := by
  intro i hi
  by_contra hn
  exact (active_iff A i).mp hi (h.supported i hn)

theorem active_characterization (A : Op ι D) (S : Finset ι) :
    ChargerOn S A ↔ active A ⊆ S := by
  refine ⟨active_le, fun hs => Supported.charger ?_⟩
  exact fun i hi => (active_on A).supported i (fun he => hi (hs he))

end Battery.Qubit
