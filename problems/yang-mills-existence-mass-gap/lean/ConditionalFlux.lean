import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Selected finite estimates and both scale iterations from
"Conditional curvature and separated Wilson observations".
The analytic inputs to the recurrences are hypotheses.
-/

namespace ConditionalFlux
open Finset

/-- The shift of a plaquette center in the weighted sum. -/
theorem center_displacement (M L j : ℝ) :
    M*(j-(L-1)/2) + (M*L-1)/2 = M*j + (M-1)/2 := by ring

/-- Both the constant and the linear Taylor terms combine exactly. -/
theorem taylor_cancel {ι : Type*} (s : Finset ι) (p h r : ι → ℝ)
    (a b : ℝ) (hp : ∑ i ∈ s, p i = 1) (hh : ∑ i ∈ s, p i * h i = 0) :
    ∑ i ∈ s, p i * (a + b*h i + r i) = a + ∑ i ∈ s, p i*r i := by
  have he : ∀ i, p i*(a + b*h i + r i) =
      (p i*a + b*(p i*h i)) + p i*r i := by intro i; ring
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hp, hh]
  ring

theorem normalized_flux (L M H q : ℝ) (hm : M ≠ 0) (hl : L ≠ 0) (hq : q ≠ 0) :
    L^2 * (M^2*H/q^2)/(M*L)^2 = H/q^2 := by
  field_simp
  ring

theorem noise_scale (L q : ℝ) (hl : L ≠ 0) (hq : q ≠ 0) :
    q^4 * (L/q^5/L^2)^2 = 1/(L^2*q^6) := by
  field_simp
  ring

/-- Orthogonality removes both cross terms for a cutoff extension. -/
theorem cutoff_energy (a b cross norm : ℝ) (hcross : cross = norm) (hb : b = norm) :
    a - norm = (a - 2*cross + b) := by linarith

/-- The sign in the density ratio changes in output coordinates. -/
theorem swap_ratio (z u a s n drift drift' : ℝ)
    (hk : u - z = 2*a + s) (hl : drift' = drift + n) :
    (a + drift + (s+n)/2) - (u-z)/2 = drift' - n/2 := by
  linarith

theorem product_error (x y h k : ℝ) (hx : |x| ≤ h) (hy : |y| ≤ h)
    (hd : |x-y| ≤ k) : |x^2-y^2| ≤ k*(2*h) := by
  rw [show x^2-y^2 = (x-y)*(x+y) by ring, abs_mul]
  exact mul_le_mul hd ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
    ((abs_nonneg _).trans hd)

/-- The two first-moment conditions kill every term except a quadratic. -/
theorem gaussian_cancel {ι : Type*} (s : Finset ι) (w f u : ι → ℝ) (z l n : ℝ)
    (hc : ∑ i ∈ s, w i * f i = 0)
    (hl : ∑ i ∈ s, w i * f i * u i = 0) :
    (∑ i ∈ s, w i * f i * (1 + l*(z-u i) +
         ((l*(z-u i))^2 - n*(z-u i)^2)/2)) =
      ((l^2 - n)/2) * ∑ i ∈ s, w i * f i * (u i)^2 := by
  have he : ∀ i, w i * f i * (1 + l*(z-u i) +
         ((l*(z-u i))^2 - n*(z-u i)^2)/2) =
      (1+l*z+(l^2-n)*z^2/2)*(w i*f i) +
      (-l-(l^2-n)*z)*(w i*f i*u i) +
      ((l^2-n)/2)*(w i*f i*(u i)^2) := by intro i; ring
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hc, hl]
  ring

theorem calibration (s M a c f g : ℝ)
    (h : a = f/M^4) (k : c = g/M^4) :
    s^8 * (a*c) = (s/M)^8*(f*g) := by
  rw [h, k, div_pow]
  ring

theorem norm_comparison (a b e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (h : |a^2-b^2| ≤ e^2) : |a-b| ≤ e := by
  have hh : (a-b)^2 ≤ e^2 := by
    rcases le_total a b with h₁|h₁
    · nlinarith [neg_le_abs (a^2-b^2), mul_nonneg ha (sub_nonneg.mpr h₁)]
    · nlinarith [le_abs_self (a^2-b^2), mul_nonneg hb (sub_nonneg.mpr h₁)]
  rw [abs_le]
  constructor <;> nlinarith

/-- A uniform estimate through an arbitrary finite number of steps.
The variable J majorizes the unweighted initial coefficient and B is
the trial uniform bound on the test norms. -/
theorem forward {n : ℕ} (x u : ℕ → ℝ) (A r e J B : ℝ)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (he : 0 ≤ e) (hB : 0 ≤ B)
    (hx : x 0 ≤ B) (hu : u 0 ≤ J)
    (hsmall : A * (J + (n : ℝ)*e*B + r*B) ≤ B)
    (hm : ∀ i < n, x (i+1) ≤ A*(u i+r*x i))
    (hd : ∀ i < n, |u (i+1)-u i| ≤ e*x i) :
    ∀ i ≤ n, x i ≤ B ∧ |u i - u 0| ≤ (i : ℝ)*e*B := by
  intro i hi
  induction i with
  | zero => simp [hx]
  | succ i ih =>
    have h : i < n := hi
    obtain ⟨hb, hv⟩ := ih h.le
    have hcast : (i : ℝ) ≤ n := by exact_mod_cast h.le
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcast he) hB
    have hv1 : u i ≤ J + (n : ℝ)*e*B := by
      linarith only [hu, le_abs_self (u i - u 0), hv, hstep]
    refine ⟨(hm i h).trans ((mul_le_mul_of_nonneg_left
      (add_le_add hv1 (mul_le_mul_of_nonneg_left hb hr)) hA).trans hsmall), ?_⟩
    have h2 := (hd i h).trans (mul_le_mul_of_nonneg_left hb he)
    rw [Nat.cast_succ]
    have tt := abs_add_le (u (i+1) - u i) (u i - u 0)
    rw [sub_add_sub_cancel] at tt
    linarith only [tt, hv, h2]

theorem backward_step (A r e x u y v : ℝ)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (he : 0 ≤ e)
    (h1 : 2*e*A ≤ 1/4) (h2 : A*r ≤ 1/4)
    (hm : y ≤ A*(u+r*x)) (hd : |v-u| ≤ e*x)
    (hv : v ≤ 2*e*y) : u ≤ 2*e*x := by
  have h3 := mul_le_mul_of_nonneg_right h1 hu
  have h4 := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 2*e)
  have h5 := mul_le_mul_of_nonneg_right h2 (mul_nonneg he hx)
  have h6 := neg_le_abs (v-u)
  linarith only [h3,h4,h5,h6,hv,hd]

/-- If the last output has zero quadratic coefficient, recover the fast
component estimate backwards, then multiply the step bounds forwards. -/
theorem fast {n : ℕ} (x u : ℕ → ℝ) (A r e : ℝ)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, 0 ≤ u i)
    (h1 : 2*e*A ≤ 1/4) (h2 : A*r ≤ 1/4)
    (hm : ∀ i < n, x (i+1) ≤ A*(u i+r*x i))
    (hd : ∀ i < n, |u (i+1)-u i| ≤ e*x i) (hz : u n = 0) :
    x n ≤ (A*(2*e+r))^n*x 0 := by
  have hback : ∀ i ≤ n, u i ≤ 2*e*x i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [hz]
      exact mul_nonneg (by positivity) (hx n)
    | of_succ i h ih =>
      exact backward_step A r e (x i) (u i) (x (i+1)) (u (i+1))
        (hx i) (hu i) he h1 h2 (hm i h) (hd i h) ih
  have hforward : ∀ i ≤ n, x i ≤ (A*(2*e+r))^i*x 0 := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h : i < n := hi
      calc
        _ ≤ A*(u i+r*x i) := hm i h
        _ ≤ A*(2*e*x i+r*x i) :=
          mul_le_mul_of_nonneg_left (add_le_add (hback i h.le) (le_refl _)) hA
        _ = A*(2*e+r)*x i := by ring
        _ ≤ A*(2*e+r)*((A*(2*e+r))^i*x 0) :=
          mul_le_mul_of_nonneg_left (ih h.le) (by positivity)
        _ = _ := by ring
  exact hforward n le_rfl

theorem gain (q A H r x : ℝ) (hq : 0 < q)
    (h : |A*x| ≤ r) (hh : 0 ≤ H) :
    H*(A*x)^2/q^8 ≤ H*r^2/q^8 := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hh
  rw [← sq_abs (A*x)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2


/-- Subtracting a component in either of the two pivot spans leaves
the Schur residual unchanged. This is the scalar pivot formula. -/
theorem two_sided (a b c d x y : ℝ) (ha : a ≠ 0) :
    (d-x*b-y*c+x*y*a) - (c-x*a)*(b-y*a)/a =
    d-c*b/a := by
  field_simp
  ring

/-- The two-sided residual gains the product of the two factors. -/
theorem two_gains (a b c d t U : ℝ) (ht : 0 ≤ t) (hU : 0 ≤ U)
    (ha : |a| ≤ U) (hb : |b| ≤ U*t) (hc : |c| ≤ U*t)
    (hd : |d| ≤ U*t^2) :
    |d-c*a*b| ≤ (U+U^3)*t^2 := by
  have hca : |c*a| ≤ U*t*U := by
    rw [abs_mul]
    exact mul_le_mul hc ha (abs_nonneg _) (mul_nonneg hU ht)
  have hcab : |c*a*b| ≤ U*t*U*(U*t) := by
    rw [abs_mul]
    exact mul_le_mul hca hb (abs_nonneg _) (by positivity)
  calc
    _ ≤ |d| + |c*a*b| := abs_sub _ _
    _ ≤ U*t^2 + U*t*U*(U*t) := add_le_add hd hcab
    _ = _ := by ring

/-- The positive root of the scalar covariance inequality. -/
theorem endpoint (a b e : ℝ) (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : a^2 ≤ b*a+e^2) : a ≤ b+e := by
  by_contra! hr
  have hp : 0 < (a-b-e)*(a+e) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_nonneg hb he]

theorem rank_trace (r : ℝ) (w : Fin 21 → ℝ)
    (hw : ∀ j, w j ≤ r^8*r^8) :
    (∑ j, w j)/2 ≤ 21/2*r^16 := by
  have t := Finset.sum_le_sum (s := univ) (fun j _ => hw j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at t
  linarith

/-- A finite conditional variance can be compared by testing a bounded square. -/
theorem conditional_variance (a c z : ℝ) :
    (a-c)^2 - (2*(a-c)*z-z^2) = (a-c-z)^2 := by ring

theorem entropy_test (x y w e : ℝ) (hw : 0 ≤ w)
    (hx : (21-e)*w ≤ x) (hy : y ≤ (21+e)*w^2/2) :
    (21/2-3*e/2)*w^2 ≤ w*x-y := by
  linarith only [mul_le_mul_of_nonneg_left hx hw,hy]

theorem first_difference (g h k : ℝ) (hg : 0 < g)
    (hc : g*k > h^2) : 0 < k - h^2/g := by
  rw [sub_pos, div_lt_iff₀ hg]
  linarith

theorem angular_average (x y : ℝ) (h : 2*y = x) : x - 2*y = 0 := by
  linarith

#print axioms center_displacement
#print axioms taylor_cancel
#print axioms normalized_flux
#print axioms noise_scale
#print axioms cutoff_energy
#print axioms swap_ratio
#print axioms product_error
#print axioms gaussian_cancel
#print axioms calibration
#print axioms norm_comparison
#print axioms forward
#print axioms backward_step
#print axioms fast
#print axioms gain
#print axioms two_sided
#print axioms two_gains
#print axioms endpoint
#print axioms rank_trace
#print axioms conditional_variance
#print axioms entropy_test
#print axioms first_difference
#print axioms angular_average

end ConditionalFlux
