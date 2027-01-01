import Cloning.SignedGame
import Cloning.SignedRows

/-!
# Limiting equations for the signed comparison

At a maximizing sequence, changing an accepted input gives a trial
identity. A local skew variation has zero first variation if the two
signs have a uniform quadratic remainder. These rules can be combined
with arbitrary real weights. The Gram input may be a limit of ordinary
finite Euclidean vectors in changing dimensions.
-/

namespace Cloning.SignedModel
noncomputable section
open Cloning.SignedRows Cloning.SignedGame Filter Topology
open scoped RealInnerProductSpace

/-- A rule records its constant and linear coefficients at the moments.
The coefficient of the trial parameter carries the negative sign. -/
inductive Rule (s : ℕ → Sample) : ℝ → ℝ → Prop
  | probe (i : Game.X)
      (v : ∀ n : ℕ, Space (Game.World (s n).n (s n).m)) (hv : ∀ n, ‖v n‖ ≤ 1)
      {a b : ℝ} (ha : Tendsto
        (fun n => ⟪questions (s n).A (s n).B i (∑ j, (s n).g j),v n⟫) atTop (𝓝 a))
      (hb : Tendsto (fun n => ⟪(s n).g i,v n⟫) atTop (𝓝 b)) :
      Rule s a (-b)
  | first (u : ℕ → ℝ) {a C : ℝ} (hu : Tendsto u atTop (𝓝 a))
      (bound : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n,
        0 ≤ value - (s n).energy + t*u n + t^2*C ∧
        0 ≤ value - (s n).energy - t*u n + t^2*C) :
      Rule s a 0
  | zero : Rule s 0 0
  | add {a b c d : ℝ} : Rule s a b → Rule s c d → Rule s (a+c) (b+d)
  | scale (t : ℝ) {a b : ℝ} : Rule s a b → Rule s (t*a) (t*b)

variable {s : ℕ → Sample}

/-- The rule is evaluated at the true supremum. -/
theorem Rule.vanishes {a b : ℝ} (h : Rule s a b)
    (top : Tendsto (fun n => (s n).energy) atTop (𝓝 value)) :
    a + value*b = 0 := by
  induction h with
  | probe i v hv ha hb =>
    rw [limitingTrial s top i v hv ha hb]
    ring
  | first u hu bound =>
    rw [Projection.uniformFirst _ u top hu bound]
    ring
  | zero => ring
  | add _ _ left right => linarith only [left,right]
  | scale t _ ih => linarith only [congrArg (fun x : ℝ => t*x) ih]

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Input to the physical comparison. Integer and word coefficients
are external data. The equations are supplied by the probe and
variation rules, and positivity by convergence of Gram pairings. -/
structure Source (s : ℕ → Sample) (X : Expansion I J K L) (m : I → ℝ) : Prop where
  earlier : value ≤ evaluate X.base m + value*evaluate X.rate m
  rules : ∀ j, Rule s (evaluate (X.eqBase j) m) (evaluate (X.eqRate j) m)
  weights : ∀ j, 0 ≤ X.weight j
  vectors : ∃ (d : ℕ → ℕ) (v : ∀ n, K → EuclideanSpace ℝ (Fin (d n))),
    ∀ j k, Tendsto (fun n => ⟪v n j,v n k⟫) atTop (𝓝 (evaluate (X.pairing j k) m))

omit [Fintype J] [Fintype L] in
theorem Source.input {X : Expansion I J K L} {m : I → ℝ} (src : Source s X m)
    (top : Tendsto (fun n => (s n).energy) atTop (𝓝 value)) :
    X.Input m value := by
  refine ⟨src.earlier,fun j => (src.rules j).vanishes top,src.weights,?_⟩
  obtain ⟨d,v,lim⟩ := src.vectors
  refine closed (fun n j k => ⟪v n j,v n k⟫) _ (fun n x => ?_) lim
  rw [gram]
  exact sq_nonneg _

/-- Exact inputs for one selected moment expansion. -/
structure Witness (s : ℕ → Sample) (W : Window) (cut : ℝ) (near rate : Table)
    (X : Expansion I J K L) (a b : ℝ) (m : I → ℝ) : Prop where
  mass : Balances W value a b
  moments : ∀ i, Matches a b (m i) (X.tag i)
  source : Source s X m
  trial : near.records X.tag (X.atTrial (4*cut))
  slope : rate.records X.tag X.slope

theorem Witness.comparison {W : Window} {cut : ℝ} {near rate : Table}
    {X : Expansion I J K L} {a b : ℝ} {m : I → ℝ}
    (wit : Witness s W cut near rate X a b m)
    (top : Tendsto (fun n => (s n).energy) atTop (𝓝 value)) :
    RateComparison W cut near rate value X a b m :=
  ⟨wit.mass,wit.moments,wit.source.input top,wit.trial,wit.slope⟩

end
end Cloning.SignedModel
