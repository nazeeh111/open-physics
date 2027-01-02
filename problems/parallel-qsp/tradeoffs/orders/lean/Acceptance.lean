import CycleLinear
import CycleProduct
import CycleResidues
import CycleSharp

/-!
# Independent interface checks

The first three statements use elementary sums and finite maxima to
record what the imported declarations must prove. No assumption that
the maximizing tests agree is used.
-/

noncomputable section
open Finset
namespace Acceptance

variable {n : ℕ} {X G : Type*}

/-- The stated simplex weights sum to one, even when the cost is zero. -/
theorem representation [Nonempty X] (hn : 0 < n)
    (f : ℕ → X → ℝ) (m : ℕ → ℝ)
    (edge : ∀ i ∈ range n, ∀ x, f i x - f ((i+1)%n) x ≤ m i) :
    ∃ c : ℕ → ℝ, ∑ i ∈ range n, c i = 0 ∧
      ∀ x : X, ∃ p : ℕ → ℝ, (∀ t ∈ range n, 0 ≤ p t) ∧
       (∑ t ∈ range n, p t = 1) ∧
       ∀ i ∈ range n, f i x - (∑ j ∈ range n, f j x) / n - c i =
         (∑ t ∈ range n, m t) * ∑ t ∈ range n,
           p t * (((t + 1 : ℕ) : ℝ)/n - if i ≤ t then 1 else 0) := by
  have hc : Cycle.Caps n f m := edge
  obtain ⟨_, c, h, r⟩ := Cycle.caps_simplex hn hc
  refine ⟨c, h, ?_⟩
  intro x
  obtain ⟨p, ⟨p0, p1⟩, eq⟩ := r x
  exact ⟨p, p0, p1, eq⟩

/-- The raw sums use arbitrary test points, one per group. -/
theorem grouping [Nonempty X] [Fintype G] [DecidableEq G] (hn : 0 < n)
    (f : ℕ → X → ℝ) (m : ℕ → ℝ) (s : ℝ)
    (edge : ∀ i ∈ range n, ∀ x, f i x - f ((i+1)%n) x ≤ m i)
    (combined : ∀ x, ∑ i ∈ range n, f i x ≤ s)
    (group : ℕ → G) (x : G → X) :
    (∑ b, ∑ i ∈ (range n).filter (fun i => group i = b), f i (x b)) ≤
     s + (∑ i ∈ range n, m i) *
       ∑ b, (range n).sup' (nonempty_range_iff.mpr hn.ne') (fun t =>
        (((range n).filter (fun i => group i = b)).card : ℝ) * ((t+1 : ℕ) : ℝ) / n -
        ((((range n).filter (fun i => group i = b)).filter (fun i => i ≤ t)).card : ℝ)) := by
  have hc : Cycle.Caps n f m := edge
  exact Cycle.simultaneous hn hc combined group x

/-- Exact maxima, with all groups formed from one test table. -/
theorem divisible [Fintype X] [Nonempty X] (hn : 0 < n)
    (f : ℕ → X → ℝ) {d : ℕ} (hd : 0 < d) (divides : d ∣ n) :
    (∑ r : Fin d, (univ : Finset X).sup' univ_nonempty
       (fun x => ∑ i ∈ (range n).filter (fun i => Cycle.residue hd i = r), f i x)) -
       (univ : Finset X).sup' univ_nonempty (fun x => ∑ i ∈ range n, f i x) ≤
      (∑ t ∈ range n, (univ : Finset X).sup' univ_nonempty
          (fun x => f t x - f ((t+1)%n) x)) * (((d:ℝ)-1)/2) :=
  Cycle.divisor_bound hn f hd divides

/-- A nearby false strengthening: a common zero cost does not work
for the two-label vertex table. -/
theorem zero_fails : ¬ Cycle.InSimplex 2 (Cycle.model 2) 0 := by
  intro h
  have e := Cycle.cost_minimal (by decide : 0 < 2) h
  rw [Cycle.model_cost (by decide)] at e
  norm_num at e

end Acceptance
