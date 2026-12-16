import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Selected steps in "Strong commutation from polynomial energy bounds".
The energy estimates giving the weighted recurrence, the existence of weak
cluster points, and the polar decomposition are separate analytic inputs.
For graph pairs one can take the real Hilbert space underlying the graph
ambient space. Real pairings suffice to test weak convergence there.
-/

noncomputable section
namespace PolarDomain
open Finset Filter
open scoped Topology RealInnerProductSpace

/-- Dyadic absorption after applying the graph weights.
The finite support is the set of Galerkin bands.
The seven neighbors have aggregate coefficient at most one half. -/
theorem dyadic_absorb (s : Finset ℕ) (x : ℕ → ℝ)
    (window : ℕ → Finset ℕ) (a : ℝ)
    (hx : ∀ j ∈ s, 0 ≤ x j)
    (hw : ∀ j ∈ s, window j ⊆ s)
    (hc : ∀ j ∈ s, (window j).card ≤ 7)
    (recurrence : ∀ j ∈ s, x j ≤ a + (∑ l ∈ window j, x l) / 14) :
    ∀ j ∈ s, x j ≤ 2*a := by
  intro j hj
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image x ⟨j, hj⟩
  have step := recurrence k hk
  have hs : ∑ l ∈ window k, x l ≤ 7 * x k := by
    calc
      _ ≤ ∑ _l ∈ window k, x k := sum_le_sum fun l hl => hmax l (hw k hk hl)
      _ = ((window k).card : ℝ) * x k := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc k hk) (hx k hk)
  linarith only [step,hs,hmax j hj]

/-- Algebraic commutation of a map with the inverse on the common domain. -/
theorem inverse_commutes {E : Type*} (B : E ≃ E) (A : E → E)
    (h : Function.Commute B A) : Function.Commute B.symm A := by
  intro x
  apply B.injective
  rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]

section Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Weak (u : ℕ → E) (x : E) : Prop :=
  ∀ z, Tendsto (fun n => ⟪u n,z⟫) atTop (𝓝 ⟪x,z⟫)

/-- A weak limit of corrected graph pairs lies in the closed graph. -/
theorem weak_graph [CompleteSpace E] (G : Submodule ℝ E)
    (u v : ℕ → E) (x : E) (hw : Weak u x) (hg : ∀ n, v n ∈ G)
    (err : ∀ z, Tendsto (fun n => ⟪v n,z⟫ - ⟪u n,z⟫) atTop (𝓝 0)) :
    x ∈ G.topologicalClosure := by
  rw [← G.orthogonal_orthogonal_eq_closure]
  apply (Gᗮ.mem_orthogonal' x).mpr
  intro z hz
  have h := (err z).add (hw z)
  simp only [sub_add_cancel, zero_add] at h
  apply tendsto_nhds_unique h
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (G.inner_right_of_mem_orthogonal (hg n) hz).symm)

/-- The strong convergence step for the pair of regularized responses.
Here v represents the vector (input,0) in the product Hilbert space. -/
theorem strong_of_budget (u : ℕ → E) (x v : E) (hw : Weak u x)
    (budget : ∀ n, ‖u n‖^2 ≤ ⟪u n,v⟫) (tight : ‖x‖^2 = ⟪x,v⟫) :
    Tendsto u atTop (𝓝 x) := by
  have h := ((hw v).sub ((hw x).const_mul 2)).add_const (‖x‖^2)
  rw [real_inner_self_eq_norm_sq, ← tight,
      show ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2 = 0 by ring] at h
  have hs : Tendsto (fun n => ‖u n - x‖^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    · exact fun n => sq_nonneg _
    · intro n
      dsimp only
      rw [norm_sub_sq_real]
      linarith only [budget n]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

/-- Weak operator convergence against a fixed map with an adjoint. -/
theorem weak_commutes (seq : ℕ → E → E) (A B Bs : E → E)
    (adj : ∀ x y, ⟪B x,y⟫ = ⟪x,Bs y⟫)
    (hw : ∀ x, Weak (fun n => seq n x) (A x))
    (comm : ∀ n, Function.Commute (seq n) B) : Function.Commute A B := by
  intro x
  apply ext_inner_right ℝ
  intro z
  rw [adj]
  apply tendsto_nhds_unique (hw (B x) z)
  exact (hw x (Bs z)).congr' (Eventually.of_forall fun n => by
    dsimp only
    rw [comm n x, adj])

/-- Passing each of two regularizations separately. No product of
two merely weakly convergent sequences is passed to a limit. -/
theorem commute_weak_limits (seqA seqB : ℕ → E → E) (A B As : E → E)
    (seqBs : ℕ → E → E)
    (adjA : ∀ x y, ⟪A x,y⟫ = ⟪x,As y⟫)
    (adjB : ∀ n x y, ⟪seqB n x,y⟫ = ⟪x,seqBs n y⟫)
    (ha : ∀ x, Weak (fun n => seqA n x) (A x))
    (hb : ∀ x, Weak (fun n => seqB n x) (B x))
    (comm : ∀ n m, Function.Commute (seqA n) (seqB m)) :
    Function.Commute A B := by
  apply Function.Commute.symm
  apply weak_commutes seqB B A As adjA hb
  intro m
  exact (weak_commutes seqA A (seqB m) (seqBs m) (adjB m) ha (fun n => comm n m)).symm

end Weak

#print axioms dyadic_absorb
#print axioms inverse_commutes
#print axioms weak_graph
#print axioms strong_of_budget
#print axioms weak_commutes
#print axioms commute_weak_limits

end PolarDomain
