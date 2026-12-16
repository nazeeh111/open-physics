import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Local operations in a selected vacuum and the Wilson thermal trace.
The algebraic identities hold for arbitrary rings. For unbounded operators
one must separately justify the common invariant domain. The thermal,
locality and spectral assumptions of the paper are not formalized here.
-/

namespace SpatialTilt

section Products

variable {R : Type*} [Ring R]

/-- Differential of the product on the common domain. -/
theorem product_derivation (H A B : R) :
    H * (A * B) - A * B * H =
      (H * A - A * H) * B + A * (H * B - B * H) := by
  noncomm_ring

/-- The energy difference after multiplying the two sides of the density. -/
theorem double_commutator (H A : R) :
    A * (H * A - A * H) - (H * A - A * H) * A =
      2 * (A * H * A) - A * A * H - H * A * A := by
  noncomm_ring

/-- Only cross-site commutations are used. No commutation of H with A or B. -/
theorem product_double {A B D E : R}
    (h : Commute B A) (hd : Commute B D) (he : Commute E A) :
    A * B * (D * B + A * E) - (D * B + A * E) * (A * B) =
      (A * D - D * A) * (B * B) + A * A * (B * E - E * B) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h.left_comm,
    hd.left_comm, he.left_comm]
  noncomm_ring

/-- Factoring the two *same-order* outside multipliers. -/
theorem product_sandwich {A B U V : R}
    (h : Commute B A) (hu : Commute B U) (hv : Commute V A) :
    A * B * (U + V) * (A * B) =
      A * U * A * (B * B) + A * A * (B * V * B) := by
  simp only [mul_add, add_mul, mul_assoc, hu.left_comm, hv.left_comm, h.left_comm]

end Products

/-- A single summand of the finite-alphabet dual bound, including zero
posterior probability. The score is finite and the prior positive. -/
theorem score_term {p r : ℝ} (l : ℝ) (hp : 0 < p) (hr : 0 ≤ r) :
    r * l ≤ r * Real.log (r / p) + (p * Real.exp l - r) := by
  rcases eq_or_lt_of_le hr with h|h
  · subst r
    simpa using (mul_nonneg hp.le (Real.exp_pos l).le)
  have hp' := div_pos h hp
  have hx := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos l) hp')
  rw [Real.log_div (Real.exp_pos l).ne' hp'.ne', Real.log_exp] at hx
  have hy := mul_le_mul_of_nonneg_left hx h.le
  have hz : r * (Real.exp l / (r / p)) = p * Real.exp l := by
    field_simp
    ring
  rw [mul_sub r _ 1, hz, mul_one] at hy
  linarith

/-- Dual score for any finite posterior. -/
theorem posterior {ι : Type*} (s : Finset ι) (p r l : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hn : ∑ i ∈ s, r i = 1)
    (hc : ∑ i ∈ s, p i * Real.exp (l i) ≤ 1) :
    ∑ i ∈ s, r i * l i ≤ ∑ i ∈ s, r i * Real.log (r i / p i) := by
  have h := Finset.sum_le_sum (s := s)
    (fun i hi => score_term (l i) (hp i hi) (hr i hi))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hn] at h
  linarith

/-- The pressure difference retains the original partition function.
All entries are in a single finite system. -/
theorem retain_denominator {Zt ZP S E b n M L t eta e c : ℝ}
    (ht : 0 ≤ t) (h : S - t * E + n * (b - eta) ≤ Zt)
    (hs : ZP - 2 * M * n * L ≤ S)
    (he : E ≤ e + c * n * L^2) :
    n * (b - eta - 2 * M * L - c * t * L^2) - t * e ≤ Zt - ZP := by
  linarith only [h, hs, mul_le_mul_of_nonneg_left he ht]

/-- A smoothed polar column at K = 32 k² has the required band response. -/
theorem column_response {k a : ℝ} (hk : 0 < k)
    (ha : (15/16) * (3/8) / (32*k^2) - (2*k / (32*k^2))^2 ≤ 2*a) :
    1 / (10 * (32*k^2)) ≤ a := by
  have eq : (2*k / (32*k^2))^2 = 1 / (8*(32*k^2)) := by
    field_simp
    ring
  rw [eq] at ha
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  apply le_trans _ ha
  have h0 : 0 ≤ (k^2)⁻¹ := by positivity
  convert mul_le_mul_of_nonneg_right
    (show (1 : ℝ) / 160 ≤ 29 / 4096 by norm_num) h0 using 1 <;> ring

/-- The two-sign measurement and the energy of the preparations. -/
theorem commutator_gain {a C I E s t g : ℝ}
    (hC : 0 < C) (ht : 0 ≤ t)
    (hi : a^3 / (18*C^3) ≤ I) (he : E ≤ s*a^2/(6*C))
    (hsmall : t*s ≤ a/(6*C^2)) (hg : I - t*E ≤ g) :
    a^3 / (36*C^3) ≤ g := by
  have h : t * (s*a^2/(6*C)) ≤ a^3/(36*C^3) := by
    calc
      _ = (t*s) * (a^2 / (6*C)) := by ring
      _ ≤ (a/(6*C^2)) * (a^2/(6*C)) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by field_simp; ring
  have eq : a^3 / (18*C^3) = 2 * (a^3 / (36*C^3)) := by ring
  linarith only [h, hi, hg, eq, mul_le_mul_of_nonneg_left he ht]

/-- A half-volume dilution cannot satisfy the selected-phase inequality. -/
theorem dilution {z : ℝ} (hz : 0 < z) :
    Real.log (1+z) / 2 < Real.log (1+z) := by
  linarith [Real.log_pos (show 1 < 1+z by linarith)]

end SpatialTilt

#print axioms SpatialTilt.product_derivation
#print axioms SpatialTilt.double_commutator
#print axioms SpatialTilt.product_double
#print axioms SpatialTilt.product_sandwich
#print axioms SpatialTilt.score_term
#print axioms SpatialTilt.posterior
#print axioms SpatialTilt.retain_denominator
#print axioms SpatialTilt.column_response
#print axioms SpatialTilt.commutator_gain
#print axioms SpatialTilt.dilution
