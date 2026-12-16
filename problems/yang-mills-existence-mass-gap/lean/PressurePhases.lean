import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Scalar estimates in the pressure criterion. These implications check the
finite error arithmetic, independently of the probabilistic and operator inputs.
-/
namespace PressurePhases

theorem mismatch {r rp rm : ℝ}
    (hr : 2*r ≤ rp + rm) (hp : rp ≤ 1) (hm : rm ≤ 1) :
    1-rp ≤ 2*(1-r) ∧ 1-rm ≤ 2*(1-r) := by
  constructor <;> linarith

/-- Write v = λ^(n-2), so λ^n = λ² v. -/
theorem deficit {v q l : ℝ} (hpos : 0 ≤ v) (hv : v ≤ q) :
    l^2*(v-q)^2 ≤ q*(q*l^2-l^2*v) := by
  have h := mul_nonneg (sq_nonneg l) (mul_nonneg hpos (sub_nonneg.mpr hv))
  linarith

theorem signed_powers {x y z a b c q d e t n : ℝ} (hn : 2 ≤ n)
    (he : 0 ≤ e)
    (hx : x ≤ a + ((2*n-2)^2/2)*t^2*e)
    (hy : q*(b-y) ≤ (n^2/2)*t^2*e)
    (hz : q^2*(z-c) ≤ 2*t^2*e)
    (hd : a-2*q*b+q^2*c ≤ q*d) :
    x-2*q*y+q^2*z ≤ q*d+3*n^2*t^2*e := by
  have ha : 0 ≤ (4*n-4)*t^2*e :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg t)) he
  linarith only [hx,hy,hz,hd,ha]

/-- Direct squaring avoids introducing a constant involving √3. -/
theorem absorb {n d e q t r : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hq : 0 ≤ q) (ht : q ≤ t)
    (hr : r^2 ≤ e*(q*d + 3*n^2*t^2*e)) :
    n*r ≤ d+2*n^2*t*e := by
  have ht0 : 0 ≤ t := le_trans hq ht
  have aux : 0 ≤ n^2*e*d*(4*t-q) := by
    have : 0 ≤ 4*t-q := by linarith
    positivity
  have h : (n*r)^2 ≤ (d+2*n^2*t*e)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg n),
      sq_nonneg d, sq_nonneg (n^2*t*e), aux]
  by_contra! hbad
  have hh : 0 ≤ d+2*n^2*t*e := by positivity
  exact (not_lt.mpr h) (pow_lt_pow_left₀ hbad hh (by decide))

theorem trace_bound {n d e q t r A : ℝ} (hn : 2 ≤ n) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hq : 0 ≤ q) (ht : q ≤ t)
    (hr : r^2 ≤ e*(q*d + 3*n^2*t^2*e))
    (hA : A ≤ q-d+n*(q*e+r)+n^2*t*e) :
    A ≤ q+4*n^2*t*e := by
  have hn0 : 0 ≤ n := by linarith
  have ht0 : 0 ≤ t := le_trans hq ht
  have hdiff : 0 ≤ n*t - q :=
    sub_nonneg.mpr (le_trans ht (le_mul_of_one_le_left ht0 (by linarith)))
  linarith only [hA, absorb hd he hq ht hr,
      mul_nonneg (mul_nonneg hn0 he) hdiff]

theorem alpha_margin {x g k a : ℝ} (hx : 0 ≤ x) (hg : 1 ≤ g)
    (hk : 2 ≤ k) (hsmall : g*k^2*x ≤ 1/64)
    (ha : a ≤ 1+g*x/2+2*Real.sqrt (2*g*x)) :
    (2*k-2)*(a-1) < 1 := by
  have hg0 : 0 ≤ g := by linarith
  have k0 : 0 ≤ k := by linarith
  have hv : (k*Real.sqrt (2*g*x))^2 ≤ 1/32 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  have hu : k*Real.sqrt (2*g*x) ≤ 3/16 := by
    nlinarith [sq_nonneg (k*Real.sqrt (2*g*x)-3/16)]
  have hp : 0 ≤ k*g*x*(k-1) :=
    mul_nonneg (by positivity) (by linarith)
  have hge : 0 ≤ g*x := by positivity
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*k-2 by linarith),
    Real.sqrt_nonneg (2*g*x), hu,hp,hge,hsmall]

theorem three_steps {g k M x y z w : ℝ} (hg : 1 ≤ g) (hk : 2 ≤ k)
    (hM : M = 100*k^2) (hs : 64*g*M^3*x < 1)
    (h1 : g*k^2*x ≤ 1/64 → y ≤ M*x)
    (h2 : g*k^2*y ≤ 1/64 → z ≤ M*y)
    (h3 : g*k^2*z ≤ 1/64 → w ≤ M*z) : 64*g*w < 1 := by
  have hg0 : 0 ≤ g := by linarith
  have hm1 : 1 ≤ M := by nlinarith
  have hm : 0 ≤ M := by linarith
  have one_step (A u v : ℝ) (hu : 64*g*A*u < 1)
      (hA : k^2 ≤ A)
      (h : g*k^2*u ≤ 1/64 → v ≤ M*u) : v ≤ M*u := by
    apply h
    by_cases hneg : u ≤ 0
    · have hle := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hg0 (sq_nonneg k)) hneg
      linarith
    have hn : 0 ≤ u := le_of_not_ge hneg
    linarith only [hu, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA hg0) hn]
  have ha : k^2 ≤ M := by nlinarith
  have hb : M ≤ M^2 := by nlinarith
  have hc : M^2 ≤ M^3 := by
    linarith [mul_le_mul_of_nonneg_left hm1 (sq_nonneg M)]
  have hy := one_step (M^3) x y hs (ha.trans (hb.trans hc)) h1
  have hy' : 64*g*M^2*y < 1 := by
    linarith only [hs, mul_le_mul_of_nonneg_left hy
      (show 0 ≤ 64*g*M^2 by positivity)]
  have hz := one_step (M^2) y z hy' (ha.trans hb) h2
  have hz' : 64*g*M*z < 1 := by
    linarith only [hy', mul_le_mul_of_nonneg_left hz
      (show 0 ≤ 64*g*M by positivity)]
  have hw := one_step M z w hz' ha h3
  linarith only [hz', mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 64*g by positivity)]

theorem sharp (k : ℝ) :
    (4*k)*(4*k-1)/2 - 6*k = 8*k*(k-1) := by ring

theorem cooling {m L : ℝ} (hm : 4*(1+L) ≤ m) :
    L-3*(m-1)/4 ≤ -m/2 := by linarith

#print axioms mismatch
#print axioms deficit
#print axioms signed_powers
#print axioms absorb
#print axioms trace_bound
#print axioms alpha_margin
#print axioms three_steps
#print axioms sharp
#print axioms cooling
end PressurePhases
