import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite comparisons for "The perimeter coefficient and heat kernels for
four-dimensional Wilson loops". The score inequalities start with their
integration-by-parts inputs. The comparison of trial observables takes
the conditional product, overlap and transfer bounds as hypotheses.
The analysis on the group, probability estimates and continuum questions
are outside this file.
-/

namespace PerimeterLimit
open Finset

variable {ι : Type*}

/-- In each real component the conditional noise errors e and f
have zero mean against the difference d. Positivity of the complement
kernel enters as the last hypothesis. -/
theorem variance (s : Finset ι) (p d e f : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (he : ∑ i ∈ s, p i * (d i * e i) = 0)
    (hf : ∑ i ∈ s, p i * (d i * f i) = 0)
    (h : 0 ≤ ∑ i ∈ s, p i * ((d i-e i)*(-d i-f i))) :
    ∑ i ∈ s, p i*(d i)^2 ≤
      (∑ i ∈ s, p i*((e i)^2+(f i)^2))/2 := by
  have h1 : ∑ i ∈ s, (p i * ((d i-e i)*(-d i-f i)) + p i*(d i)^2) ≤
      ∑ i ∈ s, (p i*((e i)^2+(f i)^2)/2 +
        p i*(d i * e i) - p i*(d i * f i)) := by
    apply sum_le_sum
    intro i hi
    linarith only [mul_nonneg (hp i hi) (sq_nonneg (e i-f i))]
  have hd : (∑ i ∈ s, p i*((e i)^2+(f i)^2)/2) =
      (∑ i ∈ s, p i*((e i)^2+(f i)^2))/2 := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, he, hf, hd] at h1
  linarith

/-- Ordered pairs using both the remainder and any edge pay
twice the cross term. -/
theorem remainder_pairs (s : Finset ι) (m r : ι → ℝ) :
    ∑ i ∈ s, ((m i+r i)^2-(m i)^2) =
      2*(∑ i ∈ s, m i*r i) + ∑ i ∈ s, (r i)^2 := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Crude control of the second factorial cost without a
uniformly short bound on the whole path. -/
theorem shared_sets (J K L M : ℝ)
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (hL : J ≤ L) (hM : K ≤ M) :
    (J+K)^2 ≤ 2*(L*J+M*K) := by
  linarith only [sq_nonneg (J-K),mul_le_mul_of_nonneg_right hL hJ,
    mul_le_mul_of_nonneg_right hM hK]

theorem turn_decrease (a b c : ℝ) :
    (a-b)-(b-c) = a-2*b+c := by ring

theorem cutoff_energy (a b s t : ℝ) :
    (a-b)*(s^2*a-t^2*b) = (s*a-t*b)^2-a*b*(s-t)^2 := by ring

theorem current_norm (s : Finset ι) (f g : ι → ℝ)
    (h : ∑ i ∈ s, f i*g i = ∑ i ∈ s, (g i)^2) :
    ∑ i ∈ s, (f i)^2 =
      (∑ i ∈ s, (g i)^2) + ∑ i ∈ s, (f i-g i)^2 := by
  have h1 : ∑ i ∈ s, (f i-g i)^2 =
      ∑ i ∈ s, ((f i)^2-2*(f i*g i)+(g i)^2) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, h]
  ring

/-- Once the errors are small the one-scale interpolation
contracts the input by at least a quarter. -/
theorem halve_step (u v k b : ℝ) (hv : v ≤ u/2+b+k*u^2)
    (hu : 0 ≤ u) (hk : k*u ≤ 1/4) :
    v ≤ 3/4*u+b := by
  linarith only [hv, mul_le_mul_of_nonneg_right hk hu]

theorem wedge_cancel (a b c d x : ℝ) :
    a*d*x + b*c*(-x) = (a*d-b*c)*x := by ring

theorem linear_cost (u s : ℝ) (hs : 0 < s) :
    u ≤ 1/s + s*u^2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ hs]
  linarith only [sq_nonneg (s*u-1/2)]

/-- Resolvent lower bound on an eigenvalue of the Green matrix. -/
theorem score_resolvent (k r : ℝ) (hk : 0 < k) (hr : 0 ≤ r) :
    k-r ≤ k*(k+r)⁻¹*k := by
  rw [show k*(k+r)⁻¹*k = k^2/(k+r) by
        rw [div_eq_mul_inv]
        ring, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg r]

/-- Both score vectors have the same squared norm. The mixed
entry of the Green matrix is nonnegative. -/
theorem pair_score (a b c v h : ℝ) (hc : 0 ≤ c) (hv : -v ≤ h) :
    (a+b-2*c)*v ≤ a*v+b*v+2*c*h := by
  linarith only [mul_le_mul_of_nonneg_left hv hc]

theorem score_contraction (k β x : ℝ) (hk : 0 ≤ k) (hp : 0 < β)
    (h : k*x ≤ β*(1-x)) :
    x ≤ 1 / (1+k/β) := by
  have he : 1/(1+k/β) = β/(β+k) := by
    field_simp
  rw [he, le_div_iff₀ (by positivity)]
  linarith only [h]


/-- Convex combination of the two unitary scalar lifts
used on each singular value. -/
theorem sign_mean (x : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p*1+(1-p)*(-1) = x := by
  refine ⟨(1+x)/2, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · ring

/-- Exact cancellation of the weights for two unequal path lengths. -/
theorem compensate (h u v a : ℝ) :
    a*(u-h)+a*(v-h)-a*(u+v) = -2*a*h := by ring

/-- A bound on the cost in a nonnegative quadratic form,
using its parallelogram identity. -/
theorem quadratic_change (dst base rest other : ℝ)
    (h : dst + other = 2*base + 2*rest)
    (hn : 0 ≤ other) : dst ≤ 2*base+2*rest := by linarith

/-- Simultaneous control of two energies and their squared
distance by a lower mixed product and two upper bounds. -/
theorem joint_saturation (x y z d f e : ℝ)
    (hx : x ≤ f+e) (hy : y ≤ f+e) (hz : f-e ≤ z)
    (hd : d = x+y-2*z) (hn : 0 ≤ d) :
    f-3*e ≤ x ∧ f-3*e ≤ y ∧ d ≤ 4*e := by
  constructor
  · linarith
  constructor <;> linarith

/-- From the two time-side comparisons and squared-distance
estimates, transfer near equality for the trial to the loop. -/
theorem trial_transfer (q f x y v w d k e : ℝ)
    (hq : 0 < q) (hq' : q ≤ 1) (he : 0 ≤ e)
    (ht : q*x-e ≤ v) (hd : v ≤ q*(x-d)+e)
    (hy : f-e ≤ y) (hk : k ≤ 2*d+4*e)
    (hw : q*(y-k)-e ≤ w) :
    q*f-10*e ≤ w := by
  have h1 := mul_le_mul_of_nonneg_left hy hq.le
  have h2 := mul_le_mul_of_nonneg_left hk hq.le
  have h3 := mul_le_mul_of_nonneg_right hq' he
  linarith only [ht,hd,hw,h1,h2,h3]

/-- The update divided by the fixed point is a square root. -/
theorem step_rescale (u t m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (h : u^2 = c^2*t*m) :
    (u/(c^2*m))^2 = t/(c^2*m) := by
  rw [div_pow, h]
  field_simp
  ring

/-- Bound the iteration including all inhomogeneous terms. -/
theorem recursion (R : ℕ → ℝ) (e A : ℝ) (he : 0 ≤ e) (ha : 1 ≤ A)
    (start : R 0 ≤ e) (step : ∀ n, R (n+1) ≤ A*(e+R n)) :
    ∀ n, e + R n ≤ (2*A)^n * (2*e) := by
  intro n
  induction n with
  | zero => simp only [pow_zero, one_mul]; linarith
  | succ n ih =>
    have ham : 0 ≤ A := by linarith
    have bound : 1 ≤ (2*A)^n := one_le_pow₀ (by linarith)
    have h1 := mul_le_mul_of_nonneg_left ih ham
    have h2 := mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le ha bound) he
    rw [pow_succ]
    linarith only [step n,h1,h2,he]

/-- Use both upper and lower estimates at n and 2n. -/
theorem secant (x y z t e : ℝ) (ht : 0 ≤ t)
    (hx : -e ≤ x) (hy : y ≤ e) (hz : z ≤ y+t*(y-x)) :
    z ≤ (1+2*t)*e := by
  have h := mul_le_mul_of_nonneg_left (show y-x ≤ 2*e by linarith) ht
  linarith

theorem two_secants (u v x y z r s e : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : -e ≤ u) (hv : v ≤ e)
    (hx : -(1+2*r)*e ≤ x) (hy : y ≤ v+r*(v-u))
    (hz : z ≤ y+s*(y-x)) :
    z ≤ (1+2*s)*(1+2*r)*e := by
  rw [mul_assoc]
  apply secant x y z s _ hs _ (secant u v y r e hr hu hv hy) hz
  simpa only [neg_mul] using hx

theorem scaled_area (u v β e : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hp : 0 < β) :
    (1+u/β)*(1+v/β)*e/(u*v) = e*(1/u+1/β)*(1/v+1/β) := by
  field_simp
  ring

theorem coulomb_secants (x a : ℝ) (hx : 0 < x) (ha : 0 < a)
    (hb : a < 1) :
    x^2*((1/x-1/(x+a*x))/(a*x)) = 1/(1+a) ∧
    x^2*((1/(x-a*x)-1/x)/(a*x)) = 1/(1-a) := by
  have hm : 0 < x-a*x := by nlinarith
  have hp : 0 < 1-a := by linarith
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Geometric inverse remainder after removing the linear part. -/
theorem inverse_remainder (u : ℝ) (hu : 0 < 1+u) :
    1/(1+u) = 1-u + u^2/(1+u) := by
  field_simp
  ring

theorem tower_clock (a b c n β : ℝ) :
    n*(c-b)/(2*β) + n*(b-a)/(2*β) = n*(c-a)/(2*β) := by ring

#print axioms variance
#print axioms remainder_pairs
#print axioms shared_sets
#print axioms turn_decrease
#print axioms cutoff_energy
#print axioms current_norm
#print axioms halve_step
#print axioms wedge_cancel
#print axioms linear_cost
#print axioms score_resolvent
#print axioms pair_score
#print axioms score_contraction
#print axioms sign_mean
#print axioms compensate
#print axioms quadratic_change
#print axioms joint_saturation
#print axioms trial_transfer
#print axioms step_rescale
#print axioms recursion
#print axioms secant
#print axioms two_secants
#print axioms scaled_area
#print axioms coulomb_secants
#print axioms inverse_remainder
#print axioms tower_clock

end PerimeterLimit
