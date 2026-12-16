import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite components of "Weak-coupling eigenvalues of Wilson transfer
matrices on spatial tori". The trace step is for arbitrary nonnegative
interlacing intervals and a concave real function. Field-space estimates,
gauge fixing, compactness and eigenvalue convergence are outside these
algebraic statements.
-/
namespace WilsonZeroModes
open Finset
open scoped RealInnerProductSpace

/-- Gaussian exponent after completing the square at a single mode. -/
theorem mode (c b : ℝ) (h : c^2-b^2=1) (hp : 0 < c+b) :
    c-1/(c+b)=b := by
  have he : (c-b)*(c+b)=1 := by nlinarith
  have hz : c-b=1/(c+b) := (eq_div_iff hp.ne').mpr he
  linarith

/-- The conditional trace contribution of the zero temporal frequency
has to be treated separately from the remaining modes. -/
theorem zero_frequency (σ m : ℝ) (hm : 0 < m) :
    σ/(m^2+σ^2) ≤ 1/(2*m) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (m-σ)]

/-- Projecting away the nonlinear column in the nonconstant modes.
The comparison holds in any real Hilbert space. -/
theorem projected_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z p : E) (hx : ⟪x,z-p⟫=0) (hp : ⟪p,z-p⟫=0) :
    ‖x+p‖^2 ≤ ‖x+z‖^2 := by
  have h : ⟪x+p,z-p⟫ = 0 := by rw [inner_add_left, hx, hp, add_zero]
  have he : x+z=x+p+(z-p) := by simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  rw [he, norm_add_sq_real (x+p) (z-p), h]
  nlinarith [sq_nonneg ‖z-p‖]

/-- The mean is retained before extending the Gaussian integral.
r is the minimum norm on the convex chart and e the size of the
remainder error in the mean. -/
theorem mean_penalty (r u e : ℝ) (hr : 0 ≤ r) (h : r ≤ u+e) :
    r^2/2-e^2 ≤ u^2 := by
  nlinarith [sq_nonneg (u-e)]

/-- Absorption of both curvature errors at h²=β^(-1/3).
Write s=√R and k=√K. The penalty is β s⁴. -/
theorem curvature_penalty (x k : ℝ) (hk : 1 ≤ k) :
    x + k*x^2 - x^4 ≤ 2*k^2 := by
  nlinarith [sq_nonneg (x-1), sq_nonneg (x^2-1),
    sq_nonneg (x^2-k), sq_nonneg (k-1)]

/-- Real concavity in the form obtained by multiplying the usual
chord inequality by the positive length of the interval. -/
def Chord (f : ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z →
    (z-y)*f x + (y-x)*f z ≤ (z-x)*f y

theorem concave_increment (f : ℝ → ℝ) (hf : Chord f)
    (a b d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) :
    f (b+d) - f b ≤ f (a+d) - f a := by
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  have h₁ := hf a b (b+d) ha hab (by linarith)
  have h₂ := hf a (a+d) (b+d) ha (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < b+d-a by linarith)
  nlinarith

/-- Trace subadditivity for one rank-one positive perturbation,
given its interlacing eigenvalue increments d. -/
theorem interlacing_trace (f : ℝ → ℝ) (hf : Chord f) (hf0 : f 0=0)
    (x d : ℕ → ℝ) (n : ℕ)
    (h0 : 0 ≤ x 0) (hd : ∀ i, 0 ≤ d i)
    (hi : ∀ i, x i+d i ≤ x (i+1)) :
    (∑ i ∈ range n, (f (x i+d i)-f (x i))) ≤ f (∑ i ∈ range n, d i) := by
  have ha (k : ℕ) : (∑ i ∈ range k, d i) ≤ x k := by
    induction k with
    | zero => simpa using h0
    | succ j hj =>
        rw [sum_range_succ]
        linarith [hi j]
  induction n with
  | zero => simp [hf0]
  | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      have h := concave_increment f hf (∑ i ∈ range n, d i) (x n) (d n)
        (sum_nonneg (fun i _ => hd i)) (ha n) (hd n)
      linarith

/-- An orthogonal map with no trace deficit
on a unit vector fixes the vector. -/
theorem no_deficit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hn : ‖x‖=‖y‖) (he : ⟪x,y⟫=‖x‖^2) :
    x=y := by
  have hz : ‖x-y‖^2=0 := by rw [norm_sub_sq_real, he, hn]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

/-- At bounded physical heat trace, a fixed higher eigenvalue has
a strictly positive threshold independent of the regulator. -/
theorem fixed_level (j t E C : ℝ)
    (ht : 0 < t) (hc : 0 < C) (hj : C < j)
    (he : j*Real.exp (-t*E) ≤ C) :
    0 < Real.log (j/C) / t ∧ Real.log (j/C) / t ≤ E := by
  have h : 1 < j/C := (one_lt_div hc).mpr hj
  constructor
  · exact div_pos (Real.log_pos h) ht
  · rw [div_le_iff₀ ht, Real.log_le_iff_le_exp (by linarith : 0 < j/C)]
    rw [div_le_iff₀ hc]
    have hp := mul_le_mul_of_nonneg_right he (Real.exp_pos (E*t)).le
    rw [mul_assoc, ← Real.exp_add, show -t*E+E*t=0 by ring,
      Real.exp_zero, mul_one, mul_comm C] at hp
    exact hp
end WilsonZeroModes

#print axioms WilsonZeroModes.mode
#print axioms WilsonZeroModes.zero_frequency
#print axioms WilsonZeroModes.projected_square
#print axioms WilsonZeroModes.mean_penalty
#print axioms WilsonZeroModes.curvature_penalty
#print axioms WilsonZeroModes.concave_increment
#print axioms WilsonZeroModes.interlacing_trace
#print axioms WilsonZeroModes.no_deficit
#print axioms WilsonZeroModes.fixed_level
