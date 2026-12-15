import Battery.Application
import Battery.Restriction

/-! # Connecting contractive restrictions to the full commutator bound -/

noncomputable section
open Finset

namespace Battery

variable {E ι J β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E] [DecidableEq ι] [Fintype ι]
  [DecidableEq J] [Fintype J] [Fintype β]
local notation "Op" => (E →L[ℂ] E)

open Restriction

/-- The indexed cut family is only required to be contractive on the sum.
No bound on the sum of the individual charging norms enters the result. -/
theorem bound_from_cuts (U : J → Finset ι) (H : J → Op)
    (Y : β → Finset ι) (C : β → Op) (cut : Finset ι → β → Op)
    {k g : ℝ} {q : ℕ} (hk : 1 ≤ k) (hg : 0 < g) (hq : 1 ≤ q) (hn : 0 < ‖∑ i, C i‖)
    (hcard : ∀ j, ((U j).card : ℝ) ≤ k)
    (hsite : ∀ a, (∑ j with a ∈ U j, ‖H j‖) ≤ g)
    (h0 : ∀ j, U j = ∅ → ∃ s : ℝ, H j = s • (1 : E →L[ℂ] E))
    (hh : ∀ j, IsSelfAdjoint (H j)) (hc : Positive.LocalCommute univ U H)
    (hy : ∀ i, (Y i).card ≤ q)
    (he : ∀ A i, cut (Y i ∩ A) i = cut A i)
    (hi : ∀ i, cut (Y i) i = C i)
    (hv : ∀ A i, IsSelfAdjoint (cut A i))
    (hl : ∀ A i j, Disjoint A (U j) → Commute (cut A i) (H j))
    (ha : ∀ A, ‖∑ i, cut A i‖ ≤ ‖∑ i, C i‖) :
    let B := ∑ j, H j
    let X := ∑ i, C i
    ‖B * X - X * B‖ / ((q : ℝ) * g * ‖X‖) ≤ 30720 * Real.sqrt k := by
  have ht : (∑ b ∈ supports Y, pieces cut b) = ∑ i, C i :=
    (total Y cut).trans (sum_congr rfl fun i _ => hi i)
  have hv' : ∀ b ∈ supports Y, IsSelfAdjoint (pieces cut b) :=
    fun b _ => component_sa (fun A => cut A b.1) (fun A => hv A _) b.2
  have hl' : ∀ b ∈ supports Y, ∀ j, Disjoint b.2 (U j) → Commute (pieces cut b) (H j) :=
    fun b _ j => component_commute (fun A => cut A b.1) (H j) (U j)
      (fun A => hl A b.1 j) b.2
  have ha' : ∀ A, ‖Flags.retained (supports Y) (fun b => b.2) (pieces cut) A‖ ≤
      ‖∑ b ∈ supports Y, pieces cut b‖ := by
    intro A
    rw [Restriction.restrict Y cut he A, ht]
    exact ha A
  have h := exact_support_bound U H (supports Y) (fun b => b.2) (pieces cut)
    hk hg hq (by rwa [ht]) hcard hsite h0 hh hc hv' (supports_card hy) hl' ha'
  rwa [ht] at h

end Battery
