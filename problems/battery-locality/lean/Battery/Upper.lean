import Battery.FromCuts
import Battery.Native
import Battery.Twirls
import Battery.Support

/-! # Uniform upper bound on a finite qubit battery and an arbitrary auxiliary -/

noncomputable section
open Finset Matrix
open scoped Matrix.L2OpNorm

namespace Battery.Qubit

private theorem scalar_cast {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : ℝ) (X : E →L[ℂ] E) : (↑s : ℂ) • X = s • X :=
  (RCLike.real_smul_eq_coe_smul (K := ℂ) s X).symm

variable {ι D J β : Type} [DecidableEq ι] [Fintype ι] [DecidableEq D] [Fintype D]
  [Nonempty D] [Fintype J] [DecidableEq J] [Fintype β]

/-- Native battery interactions, extended by the auxiliary identity, and
arbitrary supplied joint charging terms. No positivity, commutativity, degree
decomposition, conditional expectations or spectral estimates are input data. -/
theorem uniform_bound (U : J → Finset ι) (H : J → Native ι) (C : β → Op ι D)
    {k g : ℝ} {q : ℕ}
    (hk : 1 ≤ k) (hg : 0 < g) (hq : 1 ≤ q) (hn : 0 < ‖∑ i, C i‖)
    (hcard : ∀ j, ((U j).card : ℝ) ≤ k)
    (hsite : ∀ a, (∑ j with a ∈ U j, ‖H j‖) ≤ g)
    (hb : ∀ j, BatteryOn (U j) (extend D (H j))) (hh : ∀ j, IsSelfAdjoint (H j))
    (hy : ∀ i, (active (C i)).card ≤ q) (hv : ∀ i, IsSelfAdjoint (C i)) :
    let B := extend D (∑ j, H j)
    let X := ∑ i, C i
    ‖B * X - X * B‖ / ((q : ℝ) * g * ‖X‖) ≤ 30720 * Real.sqrt k := by
  let e := Matrix.toEuclideanCLM (n := Basis ι D) (𝕜 := ℂ)
  let L := EuclideanSpace ℂ (Basis ι D)
  let B := fun j => e (extend D (H j))
  let V := fun i => e (C i)
  let T := fun (A : Finset ι) i => e (restrictTo A (C i))
  let Y := fun i => active (C i)
  have hen (X : Op ι D) : ‖e X‖ = ‖X‖ := rfl
  have hsa (j : J) : IsSelfAdjoint (extend D (H j)) := (hh j).map (extend D)
  have hn' : 0 < ‖∑ i, V i‖ := by
    unfold V
    rwa [← map_sum, hen]
  have hsite' : ∀ a, (∑ j with a ∈ U j, ‖B j‖) ≤ g := by
    intro a
    refine le_trans (sum_le_sum fun j _ => ?_) (hsite a)
    exact (hen _).le.trans (extend_norm_le _)
  have h0 : ∀ j, U j = ∅ → ∃ s : ℝ, B j = s • (1 : L →L[ℂ] L) := by
    intro j hj
    have hbj := hb j
    rw [hj] at hbj
    obtain ⟨s, hs⟩ := scalar_of_empty hbj (hsa j)
    refine ⟨s, ?_⟩
    unfold B
    rw [hs, map_smul, map_one]
    exact scalar_cast s (1 : L →L[ℂ] L)
  have hc : Positive.LocalCommute univ U B := by
    intro j _ l _ hd
    exact ((hb j).charger.supported.commute (hb l) hd).map e
  have hl : ∀ A i j, Disjoint A (U j) → Commute (T A i) (B j) := by
    intro A i j hd
    exact ((restrict_supported A (C i)).commute (hb j) hd).map e
  have ha : ∀ A, ‖∑ i, T A i‖ ≤ ‖∑ i, V i‖ := by
    intro A
    unfold T V
    rw [← map_sum, ← map_sum, hen, hen]
    exact restrict_total A C
  have h := bound_from_cuts U B Y V T hk hg hq hn' hcard hsite' h0
    (fun j => (hsa j).map e) hc hy
    (fun A i => congrArg e (restrict_inter (active_on (C i)).supported A))
    (fun i => congrArg e (restrict_fixed (active_on (C i)).supported))
    (fun A i => (restrict_sa A (hv i)).map e) hl ha
  dsimp only [B, V] at h
  simp only [← map_sum, ← map_mul, ← map_sub, hen] at h
  exact h

end Battery.Qubit
