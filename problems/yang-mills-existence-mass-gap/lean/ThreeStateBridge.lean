import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs

/-! Exact finite sums for the stationary three-state control. All
probabilities, conditional means and squared errors are rational. -/
namespace ThreeStateBridge
open scoped BigOperators

abbrev State := Fin 3

def transition (i j : State) : ℚ := if i = j then 2 / 3 else 1 / 6
def stationary (_ : State) : ℚ := 1 / 3
def observable (i : State) : ℚ := (i.val : ℚ) - 1
def eigenvalue : ℚ := 1 / 2
def variance : ℚ := ∑ i, stationary i * observable i ^ 2

def joint (i m j : State) : ℚ := stationary i * transition i m * transition m j
def mass (i j : State) : ℚ := ∑ m, joint i m j
def bridge (i j : State) : ℚ := (∑ m, joint i m j * observable m) / mass i j
def linear (i j : State) : ℚ :=
  eigenvalue * (observable i + observable j) / (1 + eigenvalue ^ 2)

def error (predict : State → State → ℚ) : ℚ :=
  ∑ i, ∑ m, ∑ j, joint i m j * (observable m - predict i j) ^ 2

def improvement : ℚ := ∑ i, ∑ j, mass i j * (bridge i j - linear i j) ^ 2
def integratedVariance : ℚ := variance * (1 + eigenvalue ^ 2) / (1 - eigenvalue ^ 2)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Every entry is positive, rows sum to one and the displayed probability
law is reversible and stationary. All nine endpoint events have positive mass. -/
theorem chain :
    (∑ i, stationary i) = 1 ∧
    (∀ i j, 0 < transition i j) ∧ (∀ i, ∑ j, transition i j = 1) ∧
    (∀ i j, stationary i * transition i j = stationary j * transition j i) ∧
    (∀ j, ∑ i, stationary i * transition i j = stationary j) ∧
    (∀ i j, 0 < mass i j) ∧ (∑ i, ∑ j, mass i j) = 1 := by decide +kernel

/-- The centered observable is a transfer eigenfunction; its raw variance
is retained until the normalization of the errors. -/
theorem eigenfunction :
    (∑ i, stationary i * observable i) = 0 ∧ variance = 2 / 3 ∧
    (∀ i, ∑ j, transition i j * observable j = eigenvalue * observable i) := by decide +kernel

/-- These quantities are computed by summing the actual 27 path probabilities.
The conditional improvement is orthogonal to the remaining prediction error. -/
theorem normalized_errors :
    improvement = error linear - error bridge ∧
    improvement / variance = 1 / 360 ∧ error bridge / variance = 43 / 72 := by decide +kernel

/-- The integrated variance is the closed-form eigenfunction variance
factor for an even-slice sum. This theorem evaluates the two quotients. -/
theorem quotients :
    integratedVariance = 10 / 9 ∧ error bridge / integratedVariance = 43 / 120 ∧
    error linear / integratedVariance = 9 / 25 ∧ (43 / 120 : ℚ) < 9 / 25 := by decide +kernel

#print axioms chain
#print axioms eigenfunction
#print axioms normalized_errors
#print axioms quotients
end ThreeStateBridge
