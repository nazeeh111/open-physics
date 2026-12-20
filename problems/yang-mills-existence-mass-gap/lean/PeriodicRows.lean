import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

/-!
Period-dependent cutoff choices. These lemmas are scalar and topological.
The pressure estimates, Wilson localization and reconstructed spectral
representation are separate inputs in the accompanying article.
-/
namespace PeriodicRows

open Filter Set
open scoped Topology

/-- A bounded real sequence admits an increasing subsequence realizing its lower limit. -/
theorem realize_lower {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Icc (0:ℝ) 1) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (f ∘ u) atTop (𝓝 (liminf f atTop)) := by
  have hl : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, eventually_map.mpr <| Eventually.of_forall fun n => (hf n).1⟩
  have hh : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨1, eventually_map.mpr <| Eventually.of_forall fun n => (hf n).2⟩
  apply TopologicalSpace.FirstCountableTopology.tendsto_subseq
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have hr := frequently_lt_of_liminf_lt (IsBounded.isCobounded_ge hh) hb
  exact (hr.and_eventually (eventually_lt_of_lt_liminf ha hl)).mono
    fun n hn => hab ⟨hn.2,hn.1⟩

theorem lower_range {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Icc (0:ℝ) 1) :
    liminf f atTop ∈ Icc (0:ℝ) 1 := by
  obtain ⟨u,_,hu⟩ := realize_lower hf
  exact isClosed_Icc.mem_of_tendsto hu (Eventually.of_forall fun n => hf (u n))

/-- Choose both a cofinal sequence realizing the lower defect and a limiting width. -/
theorem choose_width {f d : ℕ → ℝ} {a b : ℝ} (hf : ∀ n, f n ∈ Icc (0:ℝ) 1)
    (hd : ∀ n, d n ∈ Icc a b) :
    ∃ z ∈ Icc a b, ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (f ∘ u) atTop (𝓝 (liminf f atTop)) ∧ Tendsto (d ∘ u) atTop (𝓝 z) := by
  obtain ⟨w,hw,hf'⟩ := realize_lower hf
  obtain ⟨z,hz,u,hu,hd'⟩ := isCompact_Icc.tendsto_subseq (x := d ∘ w) (fun n => hd (w n))
  exact ⟨z,hz,w ∘ u,hw.comp hu,hf'.comp hu.tendsto_atTop,hd'⟩

/-- The row mesh may depend on the period. Each inner lower limit is achieved,
    together with a width. Both conclusions persist after any period refinement. -/
theorem select_rows (f d : ℕ → ℕ → ℝ) {a b : ℝ}
    (hf : ∀ p n, f p n ∈ Icc (0:ℝ) 1) (hd : ∀ p n, d p n ∈ Icc a b)
    (h : liminf (fun p => liminf (f p) atTop) atTop = 0) :
    ∃ (mesh : ℕ → ℕ → ℕ) (side : ℕ → ℕ) (width : ℕ → ℝ) (z : ℝ),
      (∀ p, StrictMono (mesh p) ∧
        Tendsto (f p ∘ mesh p) atTop (𝓝 (liminf (f p) atTop)) ∧
        Tendsto (d p ∘ mesh p) atTop (𝓝 (width p))) ∧
      StrictMono side ∧ z ∈ Icc a b ∧
      ∀ r : ℕ → ℕ, StrictMono r →
        Tendsto (fun k => liminf (f (side (r k))) atTop) atTop (𝓝 0) ∧
        Tendsto (width ∘ side ∘ r) atTop (𝓝 z) := by
  choose width hw mesh hm hmf hmd using fun p => choose_width (hf p) (hd p)
  obtain ⟨z,hz,s,hs,hl,hz'⟩ := choose_width (fun p => lower_range (hf p)) hw
  rw [h] at hl
  exact ⟨mesh,s,width,z,fun p => ⟨hm p,hmf p,hmd p⟩,hs,hz,
    fun r hr => ⟨hl.comp hr.tendsto_atTop,hz'.comp hr.tendsto_atTop⟩⟩

/-- A full cutoff limit fixes the reading of a row on every cofinal mesh.
    No conclusion concerns a moving period here. -/
theorem row_identity {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℕ → X} {v w : X} {u : ℕ → ℕ}
    (hf : Tendsto f atTop (𝓝 v)) (hu : StrictMono u)
    (h : Tendsto (f ∘ u) atTop (𝓝 w)) (m : ℕ → ℕ) (hm : StrictMono m) :
    Tendsto (f ∘ m) atTop (𝓝 w) := by
  have e := tendsto_nhds_unique (hf.comp hu.tendsto_atTop) h
  rw [← e]
  exact hf.comp hm.tendsto_atTop

/-- The upper and lower convex secants depend only on three values of a pair.
    The grid spacing cancels. In particular there is no modulus depending on
    the norm of the bare fields. -/
theorem three_readings {x₀ x₁ x₂ x t y ε : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₀ : |x₀ - y| ≤ ε) (h₁ : |x₁ - y| ≤ ε) (h₂ : |x₂ - y| ≤ ε)
    (hlo : x₁ + t * (x₁ - x₀) ≤ x) (hhi : x ≤ (1-t) * x₁ + t*x₂) :
    |x-y| ≤ 3*ε := by
  have he : 0 ≤ ε := (abs_nonneg _).trans h₁
  obtain ⟨_,h₀⟩ := abs_le.mp h₀
  obtain ⟨h₁,h₁'⟩ := abs_le.mp h₁
  obtain ⟨_,h₂⟩ := abs_le.mp h₂
  rw [abs_le]
  constructor
  · nlinarith only [h₁,hlo,mul_le_mul_of_nonneg_left h₀ ht,
      mul_le_mul_of_nonneg_left h₁ ht,mul_le_mul_of_nonneg_right ht' he]
  · nlinarith only [he,hhi,mul_le_mul_of_nonneg_left h₁' (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left h₂ ht]

/-- A test array on the disjoint infinite fibers of the standard pairing function. -/
def witness (p n : ℕ) : ℝ := if (Nat.unpair n).1 = p then 0 else 1

theorem witness_rows (p : ℕ) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ i, witness p (m i) = 0 :=
  ⟨Nat.pair p,fun _ _ h => Nat.pair_lt_pair_right p h,fun i => by simp [witness]⟩

theorem witness_incompatible (m : ℕ → ℕ) (p r : ℕ)
    (hp : ∀ᶠ i in atTop, witness p (m i) < 1)
    (hr : ∀ᶠ i in atTop, witness r (m i) < 1) : p = r := by
  obtain ⟨i,hp,hr⟩ := (hp.and hr).exists
  have eqp : (Nat.unpair (m i)).1 = p := by
    by_contra h
    simp [witness, h] at hp
  have eqr : (Nat.unpair (m i)).1 = r := by
    by_contra h
    simp [witness, h] at hr
  exact eqp.symm.trans eqr

end PeriodicRows

#print axioms PeriodicRows.realize_lower
#print axioms PeriodicRows.lower_range
#print axioms PeriodicRows.choose_width
#print axioms PeriodicRows.select_rows
#print axioms PeriodicRows.row_identity
#print axioms PeriodicRows.three_readings
#print axioms PeriodicRows.witness_rows
#print axioms PeriodicRows.witness_incompatible
