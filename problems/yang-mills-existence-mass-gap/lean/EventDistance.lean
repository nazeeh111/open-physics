import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Event functionals can be instantiated on any family of measurable sets.
For the family of all measurable sets, eventDistance is total variation in
the convention with range [0,1]. -/
namespace EventDistance

open Filter Topology

noncomputable def eventDistance {E : Type*} (u v : E → ℝ) : ℝ :=
  sSup (Set.range (fun e => |u e - v e|))

private theorem upper {E : Type*} (u v : E → ℝ)
    (hu : ∀ e, u e ∈ Set.Icc 0 1) (hv : ∀ e, v e ∈ Set.Icc 0 1) :
    1 ∈ upperBounds (Set.range (fun e => |u e - v e|)) := by
  rintro _ ⟨e, rfl⟩
  obtain ⟨u0, u1⟩ := hu e
  obtain ⟨v0, v1⟩ := hv e
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A separating event may depend on the cutoff. -/
theorem tendsTo_one_of_events {E : Type*} (u v : ℕ → E → ℝ) (event : ℕ → E)
    (hu : ∀ n e, u n e ∈ Set.Icc 0 1) (hv : ∀ n e, v n e ∈ Set.Icc 0 1)
    (ht : Tendsto (fun n => u n (event n)) atTop (𝓝 1))
    (hs : Tendsto (fun n => v n (event n)) atTop (𝓝 0)) :
    Tendsto (fun n => eventDistance (u n) (v n)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n => u n (event n) - v n (event n)) atTop (𝓝 1) := by
    simpa using ht.sub hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
  · intro n
    exact (le_abs_self _).trans (le_csSup ⟨1, upper _ _ (hu n) (hv n)⟩
      (Set.mem_range_self (event n)))
  · intro n
    exact csSup_le ⟨_, Set.mem_range_self (event n)⟩ (upper _ _ (hu n) (hv n))

/-- A sequence concentrating on events of arbitrarily small reference mass
separates maximally from any sequence with a uniform density bound there.
Only the event probabilities enter the argument. -/
theorem tendsTo_one {E : Type*} (u v : ℕ → E → ℝ) (ref : E → ℝ)
    (C : ℝ) (hC : 0 < C)
    (hu : ∀ n e, u n e ∈ Set.Icc 0 1) (hv : ∀ n e, v n e ∈ Set.Icc 0 1)
    (hdom : ∀ n e, v n e ≤ C * ref e)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ e, ref e < δ ∧
      Tendsto (fun n => u n e) atTop (𝓝 1)) :
    Tendsto (fun n => eventDistance (u n) (v n)) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨e, he, hlim⟩ := hsmall (ε / 2 / C) (div_pos (half_pos hε) hC)
  have he' := (lt_div_iff₀ hC).mp he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have close := hN n hn
  rw [Real.dist_eq] at close
  have hlow := (abs_lt.mp close).1
  have hbound := hdom n e
  have distLower : |u n e - v n e| ≤ eventDistance (u n) (v n) :=
    le_csSup ⟨1, upper _ _ (hu n) (hv n)⟩ (Set.mem_range_self e)
  have distUpper : eventDistance (u n) (v n) ≤ 1 :=
    csSup_le ⟨_, Set.mem_range_self e⟩ (upper _ _ (hu n) (hv n))
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [le_abs_self (u n e - v n e), mul_comm (ref e) C]
  · linarith

#print axioms tendsTo_one_of_events
#print axioms tendsTo_one
end EventDistance
