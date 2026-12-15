import Battery

/-! Downstream checks in the unmodified consumer environment. -/

open Finset Filter Asymptotics Battery Battery.Qubit
open scoped Matrix.L2OpNorm

/- No antecedent other than the positivity of the integer locality. -/
example (k : ℕ) (hk : 1 ≤ k) :
    max 2 (Real.sqrt k) ≤ sSup {r | Attains k r} ∧
    sSup {r | Attains k r} ≤ 30720 * Real.sqrt k :=
  pointwise hk

example : (fun k : ℕ => sSup {r | Attains k r}) =Θ[atTop] (fun k : ℕ => Real.sqrt k) :=
  Battery.Qubit.order

example (k : ℕ) (hk : 2 ≤ k) :
    Battery.Witness.Certificate (Fin k) k 2 (Real.sqrt k) := Battery.Witness.family k hk

example :
    F 1 = 2 ∧
    (∀ k : ℕ, 2 ≤ k → max 2 (Real.sqrt ((k : ℝ) + 1)) ≤ F k ∧
      F k ≤ min (2 * ((k : ℝ) - 1 + 1 / k)) (30720 * Real.sqrt k)) ∧
    F =Θ[atTop] (fun k : ℕ => Real.sqrt k) :=
  Battery.Qubit.theorem_1_1

section Degenerate

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

/- The zero charging term has no effective support. -/
example : active (0 : Op ι D) = ∅ := by
  ext i
  simp [active_iff, Inactive]

/- A term acting only on the auxiliary contributes zero sites. -/
example (A : Op ι D) (ha : ChargerOn ∅ A) : active A = ∅ :=
  Finset.Subset.antisymm (active_le ha) (Finset.empty_subset _)

/- Exact cancellation in the supplied charger forces the denominator to zero. -/
example {J : Type} [Fintype J] (U : J → Finset ι) (H : J → Native ι) (A : Op ι D) :
    denominator U H (fun b : Bool => if b then A else -A) = 0 := by
  simp [denominator, Fintype.sum_bool]

end Degenerate

#print axioms Battery.Flags.normalized_plus
#print axioms Battery.Flags.Frame.bound_disk
#print axioms Battery.Positive.positive_representation
#print axioms Battery.Positive.positive_representation_at_time
#print axioms Battery.Moment.compose_disk
#print axioms Battery.battery_ratio_bound
#print axioms Battery.Witness.family
#print axioms Battery.Witness.singleton_family
#print axioms Battery.Witness.lower_bound
#print axioms Battery.Moment.growth_le_exp
#print axioms Battery.exact_support_bound
#print axioms Battery.Restriction.restrict
#print axioms Battery.bound_from_cuts
#print axioms Battery.Qubit.BatteryOn.commute
#print axioms Battery.Qubit.restrict_total
#print axioms Battery.Qubit.restrict_supported
#print axioms Battery.Qubit.active_characterization
#print axioms Battery.Qubit.extend_norm_le
#print axioms Battery.Qubit.uniform_bound
#print axioms Battery.Witness.attains
#print axioms Battery.Qubit.Attains.upper
#print axioms Battery.Qubit.realizable
#print axioms Battery.Qubit.pointwise
#print axioms Battery.Qubit.order
#print axioms Battery.Band.Levels.norm_bound
#print axioms Battery.Greedy.weighted
#print axioms Battery.commuting_bound
#print axioms Battery.linear_bound
#print axioms Battery.Qubit.comparison
#print axioms Battery.Qubit.linear_upper
#print axioms Battery.Qubit.one
#print axioms Battery.Qubit.bounds
#print axioms Battery.Fractional.large
#print axioms Battery.Fractional.round
#print axioms Battery.Fractional.weighted
#print axioms Battery.fractional_bound
#print axioms Battery.Qubit.refined_upper
#print axioms Battery.Cycle.bell_fixed
#print axioms Battery.Cycle.positive_sector
#print axioms Battery.Cycle.comm_norm
#print axioms Battery.Cycle.active_eq
#print axioms Battery.Cycle.family
#print axioms Battery.Qubit.sharp_order_bounds
#print axioms Battery.Qubit.theorem_1_1
