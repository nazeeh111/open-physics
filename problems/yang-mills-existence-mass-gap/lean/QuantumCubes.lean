import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Selected finite steps of Quantum measurements on growing regions of a
Wilson lattice. The integral kernels, lattice regularity, Gaussian and
operator estimates, and the passage to stationary laws are analytic.
-/
namespace QuantumCubes
open Finset

/-- Interior cancellation of a scalar gauge at an oriented square. -/
theorem plaquette_gradient (a b c d x y z w : ℝ) :
    (a + (y-x)) + (b + (z-y)) - (c + (z-w)) - (d + (w-x)) =
      a+b-c-d := by ring

/-- On one transverse pair of neighboring squares, d*d splits into
    a scalar difference and the difference of the two vertex divergences. -/
theorem incident_pair (q up down lplus lminus rplus rminus : ℝ) :
    (q+rplus-up-lplus) - (down+rminus-q-lminus) =
      2*q-up-down + ((lminus-lplus)-(rminus-rplus)) := by ring

/-- Addition of dd* on interior vertices leaves just the longitudinal
    second difference. At the two ends the boundary sources have opposite signs. -/
theorem mixed_end_rows (x y z L R : ℝ) :
    (L-R) + ((y-z+R)-(x-y+L)) = 2*y-x-z ∧
    (L-R) + (y-z+R) = (y-z)+L ∧
    (L-R) - (x-y+L) = (y-x)-R := by
  constructor
  · ring
  constructor <;> ring

/-- d* kills a two-boundary even when the input temporal edge generates
    a nonconstant spatial gradient. -/
theorem temporal_gradient (u x y z w : ℝ) :
    u*(y-x) + u*(z-y) - u*(z-w) - u*(w-x) = 0 := by ring

/-- Summation of a closed two-form along the first coordinate. D₁ and
    D₂ are the transverse differences of its first-row components. -/
theorem dual_primitive (D₁ D₂ B : ℕ → ℝ)
    (closed : ∀ j, B (j+1) - B j = D₁ j - D₂ j) (n : ℕ) :
    B 0 + (∑ j ∈ range n, D₁ j) - (∑ j ∈ range n, D₂ j) = B n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith [closed n]

/-- Testing a temporal difference by a compactly supported primitive. -/
theorem primitive_telescope (η u : ℕ → ℝ) (n : ℕ) :
    (∑ t ∈ range n, (η t*(u t-u (t+1)) + (η t-η (t+1))*u (t+1))) =
      η 0*u 0 - η n*u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

/-- Averaging a linear functional over a group with zero first moment
    kills the first variation of a rank-one matrix element. -/
theorem zero_variation {ι : Type*} (s : Finset ι) (L R : ι → ℝ) (x y : ℝ)
    (hl : ∑ i ∈ s, L i = 0) (hr : ∑ i ∈ s, R i = 0) :
    ∑ i ∈ s, (L i * y + x * R i) = 0 := by
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, hl, hr, zero_mul, mul_zero, add_zero]

/-- Schur completion of the precision form with a nonzero off-diagonal. -/
theorem schur_seam (a b c x y : ℝ) (ha : 0 < a) :
    a*x^2 + 2*b*x*y + c*y^2 =
      a*(x + b/a*y)^2 + (c-b^2/a)*y^2 := by
  field_simp
  ring

/-- The unobserved tilt is immaterial to the reduced kernel, even when the
    two observed arguments differ. -/
theorem crossed_exponent (x x' y hx hy p q l : ℝ) :
    (p*(x-hx)+q*(y-hy)) - (p*(x'-hx)+q*(y-hy)) =
      p*((x-hx)+l*(y-hy)) - p*((x'-hx)+l*(y-hy)) := by ring

/-- Translation and exponential tilt of either wavefunction. -/
theorem tilted_gaussian (x h c p t : ℝ) :
    -c*(x-t*h)^2/2 + t*p*(x-t*h) + c*x^2/2 =
      t*(h*c*x+p*x) - t^2*(c*h^2/2+p*h) := by ring

/-- For a Gaussian scalar with rate A the maximizing tilt lies in [0,R/2]. -/
theorem truncated_tilt (A x R u : ℝ) (hA : 0 < A)
    (h : 0 ≤ x) (hx : x ≤ A*R) :
    0 ≤ x/(2*A) ∧ x/(2*A) ≤ R/2 ∧
    -A*u^2 + u*x = x^2/(4*A) - A*(u - x/(2*A))^2 := by
  refine ⟨div_nonneg h (by positivity), ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 2*A)]
    linarith
  · field_simp
    ring

/-- Absorption of the entropy of an exponential tilt, for the
    logarithmic moment M and its derivative d. -/
theorem tilt_inequality (M d t U K J : ℝ)
    (force : d ≤ K + U) (entropy : 2*U ≤ J + t*d - M) :
    (2-t)*d + M ≤ 2*K + J := by linarith

/-- Summing block costs by thresholds charges just the actual occupancy. -/
theorem level_cost {ι : Type*} (s : Finset ι) (n : ι → ℕ) (S : ℕ)
    (hn : ∀ i ∈ s, n i ≤ S) :
    (∑ j ∈ range S, (∑ i ∈ s, if j < n i then (1:ℕ) else 0)) =
      ∑ i ∈ s, n i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  have he : (range S).filter (fun j => j < n i) = range (n i) := by
    ext j
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun h => lt_of_lt_of_le h (hn i hi))
  simp [he]

/-- Product-to-one-cube reduction with no overhead depending exponentially
    on the number of cubes. -/
theorem active_cube {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (hs : s.Nonempty) (he : ∀ i ∈ s, 0 ≤ e i) :
    (∏ i ∈ s, (1 + e i)) - 1 ≤
      (s.card:ℝ)⁻¹ * ∑ i ∈ s, ((1+e i)^s.card - 1) := by
  have hc : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have h : ∀ i ∈ s, 0 ≤ 1 + e i := fun i hi => add_nonneg zero_le_one (he i hi)
  have hw : (∑ _i ∈ s, (s.card:ℝ)⁻¹) = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have hp : ∀ i ∈ s, ((1+e i)^s.card) ^ ((s.card:ℝ)⁻¹) = 1+e i := by
    intro i hi
    rw [← Real.rpow_natCast, ← Real.rpow_mul (h i hi), mul_inv_cancel₀ hc.ne',
        Real.rpow_one]
  have g := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card:ℝ)⁻¹)
    (fun i => (1+e i)^s.card) (fun _ _ => (inv_pos.mpr hc).le) hw
    (fun i hi => pow_nonneg (h i hi) _)
  rw [prod_congr rfl hp, ← mul_sum] at g
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hc.ne']
  exact sub_le_sub_right g 1

/-- The determinant of I+2Σ, including the case of singular Σ. -/
theorem det_comparison (a b k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : k^2 ≤ a*b) :
    1 ≤ (1+2*a)*(1+2*b)-4*k^2 ∧
    (1+2*a)*(1+2*b)-4*k^2 ≤ (1+2*a)*(1+2*b) := by
  constructor <;> nlinarith [sq_nonneg k]

/-- Inverse square roots of the two determinants give exactly the
    quadratic factor in the zero-mean covariance. -/
theorem reciprocal_sqrt (x y k : ℝ) (hx : 0 < x) (hy : 0 < y)
    (h : y^2 - x^2 = 4*k^2) :
    1/x - 1/y = 4*k^2/(x*y*(x+y)) := by
  rw [← h]
  have hxy : 0 < x+y := by positivity
  field_simp
  ring

/-- Retention of this factor for any positive number of colors. -/
theorem all_colors (a b : ℝ) (hb : 0 ≤ b) (ha : b ≤ a) (n : ℕ) :
    (a-b)*b^n ≤ a^(n+1) - b^(n+1) := by
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb ha n)
    (hb.trans ha)
  rw [pow_succ, pow_succ]
  linarith

/-- Integrating over the wall changes a covariance by a covariance of
    the two conditional means. Finite law version with no independence. -/
theorem covariance_split {ι : Type*} (s : Finset ι) (w a b j : ι → ℝ) :
    (∑ i ∈ s, w i * j i) - (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) =
      (∑ i ∈ s, w i * (j i - a i*b i)) +
      ((∑ i ∈ s, w i * (a i*b i)) -
        (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i)) := by
  simp_rw [mul_sub, sum_sub_distrib]
  ring

/-- The small scale in the high-energy subtraction is admissible
    with a fixed loss in the radius restriction. -/
theorem transfer_steps (R r : ℕ) (hR : 960 ≤ R) (hr : 960*r ≤ R) :
    20*r ≤ R/24 ∧ 10*(R/24) ≤ (R+1)/2 ∧ R/3 ≤ R-(R+1)/2 := by omega

/-- The power 19 in the bare-coupling restriction, without logarithmic
    notation. L stands for the sixth power of the logarithmic factor. -/
theorem chart_strength (R r B L W : ℝ) (hR : 0 < R) (hr : 0 < r)
    (hB : 0 < B) (hW : W^2 = R^11)
    (h : R^19*L^2 ≤ B^2*r^8) :
    W*L/B ≤ (r/R)^4 := by
  rw [div_le_iff₀ hB, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < R^4)]
  have h₂ : (W*L*R^4)^2 ≤ (r^4*B)^2 := by
    calc
      _ = W^2 * L^2 * R^8 := by ring
      _ = R^19 * L^2 := by rw [hW]; ring
      _ ≤ B^2*r^8 := h
      _ = _ := by ring
  have h₁ : 0 < r^4*B := by positivity
  by_contra bad
  nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge bad))
    (add_pos (h₁.trans (lt_of_not_ge bad)) h₁)]

/-- Removing the low and high portions in norm gives an actual
    nonzero squared spectral weight in the remaining interval. -/
theorem spectral_interval (L H W c : ℝ) (hc : 0 < c)
    (h : c ≤ L + W + H) (hL : L ≤ c/4) (hH : H ≤ c/4) :
    0 < W ∧ c^2/4 ≤ W^2 := by
  have hw : c/2 ≤ W := by linarith
  exact ⟨by linarith, by nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ c/2) hw]⟩

#print axioms plaquette_gradient
#print axioms incident_pair
#print axioms mixed_end_rows
#print axioms temporal_gradient
#print axioms dual_primitive
#print axioms primitive_telescope
#print axioms zero_variation
#print axioms schur_seam
#print axioms crossed_exponent
#print axioms tilted_gaussian
#print axioms truncated_tilt
#print axioms tilt_inequality
#print axioms level_cost
#print axioms active_cube
#print axioms det_comparison
#print axioms reciprocal_sqrt
#print axioms all_colors
#print axioms covariance_split
#print axioms transfer_steps
#print axioms chart_strength
#print axioms spectral_interval

end QuantumCubes
