import Cloning.Cubic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Scalar estimates for polynomial bounds in the spectral test

The coordinates of the invariant plane, the singular-vector estimates and
the passage from interpolation to an obstruction are separated here from
the spectral construction and the choice of the Chebyshev nodes.
-/

namespace Cloning.Spectral
noncomputable section
open Finset

def eta (x : ℝ) := x^4 * (1 - x^2)^2

def radius (s R : ℝ) : Prop := 4 < R ∧ R^2 - s*R + 1 = 0

theorem parameters {s : ℝ} (hs : Cloning.Root s) :
    2*(8/(s-1)) = s-1-2/s ∧ 0 < 2/s ∧ 2/s < 39/100 := by
  have hs₀ := hs.lo
  have hp : 0 < s := by linarith
  have h1 : 0 < s-1 := by linarith
  have he := hs.zero
  unfold Cloning.poly at he
  refine ⟨?_, by positivity, ?_⟩
  · field_simp
    linarith
  · rw [div_lt_iff₀ hp]
    linarith

theorem amplitude {t : ℝ} (ht : 0 < t) (hu : t < 39/100) :
    4/5 < 2*(1-t)*(2+t)/3 := by
  nlinarith [mul_pos (show 0 < 39/100-t by linarith) (show 0 < 2+t by linarith)]

theorem weak_contact {s t : ℝ} (ht : s*t = 2) :
    s*t-2 = 0 := sub_eq_zero.mpr ht

theorem strong_contact {s t d : ℝ} (hd : 2*d = s-1-t) :
    s-2*(1/4+1/4+t/2) = d*2 := by linarith

/-- The norm, orthogonality and amplified coordinate of the new direction. -/
theorem plane {x y t : ℝ} (hx : x = 1/4) (hy : y = (1+x)/2) :
    (4*x-1)/3 = 0 ∧ (16*y-8*x+1)/9 = 1 ∧
    4*(1-t/2-t^2/2)/3 = 2*(1-t)*(2+t)/3 := by
  rw [hy, hx]
  constructor
  · norm_num
  constructor
  · norm_num
  · ring

theorem determinant (v : ℝ) :
    (1/4 : ℝ)*(v^3/4) - (3*v^2/4)*(3*v/4) = -v^3/2 := by ring

theorem diagonal_difference (v : ℝ) :
    ((1/4 : ℝ)^2+(3*v/4)^2) - ((1/4 : ℝ)^2+(3*v^2/4)^2)
       = 9*v^2*(1-v^2)/16 := by ring

theorem smaller_branch {x v : ℝ} (hx : |x| ≤ 3/8)
    (h₀ : |x| ≤ 2*v) (h₁ : 1/2-|x| ≤ 2*(1-v)) :
    |x|/16 ≤ v ∧ (1-x^2)/32 ≤ 1-v := by
  constructor
  · linarith [abs_nonneg x]
  · linarith [sq_nonneg x]

theorem larger_branch {x v : ℝ} (hx : 3/8 ≤ |x|) (hy : |x| ≤ 1)
    (h₀ : |x|-1/4 ≤ 2*v) (h₁ : 1-|x| ≤ 2*(1-v)) :
    |x|/16 ≤ v ∧ (1-x^2)/32 ≤ 1-v := by
  constructor
  · linarith
  · nlinarith [sq_nonneg (1-|x|), sq_abs x]

theorem coordinate_gap {x v : ℝ} (hx : x^2 ≤ 1)
    (v₀ : |x|/16 ≤ v) (v₁ : (1-x^2)/32 ≤ 1-v) :
    x^2*(1-x^2)/2^14 ≤ 9*v^2*(1-v^2)/16 := by
  have hv : 0 ≤ v := le_trans (by positivity : 0 ≤ |x|/16) v₀
  have hv' : v ≤ 1 := by linarith
  have h : x^2/256 ≤ v^2 := by
    nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr v₀)
      (show 0 ≤ v + |x|/16 by positivity)]
  have g : (1-x^2)/32 ≤ 1-v^2 := by nlinarith
  have p := mul_le_mul h g (by linarith : 0 ≤ (1-x^2)/32) (sq_nonneg v)
  have q := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)
  linarith

theorem two_signs {p q r : ℝ} (h : r ≤ |p^2-q^2|) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    r/2 ≤ |p+q| ∧ r/2 ≤ |p-q| := by
  have hu : |p+q| ≤ 2 := by linarith [abs_add_le p q]
  have hv : |p-q| ≤ 2 := by linarith [abs_sub p q]
  rw [sq_sub_sq, abs_mul] at h
  constructor
  · linarith [mul_le_mul_of_nonneg_left hv (abs_nonneg (p+q))]
  · linarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (p-q))]

theorem spectral_weight {x z a : ℝ} (hx : x^2 ≤ 1)
    (hz : x^2*(1-x^2)/2^14/2 ≤ |z|) (ha : 1/2^6 ≤ a) :
    eta x / 2^36 ≤ a*z^2 := by
  have h : 0 ≤ x^2*(1-x^2)/2^14/2 := by
    have := sub_nonneg.mpr hx
    positivity
  have e := mul_le_mul hz hz h (abs_nonneg z)
  rw [← sq |z|, sq_abs] at e
  have g := mul_le_mul_of_nonneg_right ha (sq_nonneg z)
  unfold eta
  linarith

theorem shift {x l s : ℝ} (hx : x ≤ 1) (hs : 5 ≤ s) (hl : s ≤ l) :
    1/(s-2*x) ≤ 1/(l-2*x)+(l-s)/(s-2)^2 := by
  have h : 0 < s-2*x := by linarith
  have h' : 0 < l-2*x := by linarith
  have w : 0 < s-2 := by linarith
  have p : (s-2)^2 ≤ (s-2*x)*(l-2*x) := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) w.le h.le
  have e : 1/(s-2*x)-1/(l-2*x) = (l-s)/((s-2*x)*(l-2*x)) := by
    field_simp
  have hp := div_le_div_of_nonneg_left (sub_nonneg.mpr hl) (by positivity : 0 < (s-2)^2) p
  rw [← e] at hp
  linarith

theorem shifted_cost {l s : ℝ} (hs : 5 ≤ s) (hl : s ≤ l) :
    (l-s)/8+2*((l-s)/(s-2)^2) ≤ l-s := by
  have q : (9 : ℝ) ≤ (s-2)^2 := by nlinarith
  have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hl) (by norm_num : (0:ℝ)<9) q
  linarith

theorem cosine_bound {D : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 4 ≤ R)
    (c u : ℕ → ℝ) (hc : ∀ k ≤ D, |c k| ≤ 2*M)
    (hu : ∀ k ≤ D, |u k| ≤ R^k) :
    |∑ k ∈ range (D+1), c k * u k| ≤ 4*R^D*M := by
  have r : 0 < R := by linarith
  have point : ∀ k ≤ D, |c k*u k| ≤ 2*M*R^k := by
    intro k hk
    rw [abs_mul]
    exact mul_le_mul (hc k hk) (hu k hk) (abs_nonneg _) (by positivity)
  clear hc hu
  induction D with
  | zero =>
    simpa using (show |c 0*u 0| ≤ 4*R^0*M by linarith [point 0 (le_refl _)])
  | succ n ih =>
    have tail := ih (fun j hj => point j (Nat.le.step hj))
    rw [sum_range_succ]
    refine le_trans (abs_add_le _ _) ?_
    apply le_trans (add_le_add tail (point _ (le_refl _)))
    rw [pow_succ]
    have t := mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ R^n*M)
    linarith [show 0 ≤ R^n*M by positivity]

/-- The interpolation bound in terms of the mean of the nonnegative samples.
    The two coefficient bounds come from discrete cosine orthogonality. -/
theorem interpolation_loss {D : ℕ} {M R E : ℝ} (hM : 0 ≤ M) (hR : 4 ≤ R)
    (c u : ℕ → ℝ) (hc : ∀ k ≤ D, |c k| ≤ 2*M)
    (hu : ∀ k ≤ D, |u k| ≤ R^k)
    (hval : 1 ≤ |∑ k ∈ range (D+1), c k * u k|) (he : M/2^39 ≤ E) :
    1/(2^41*R^D) ≤ E := by
  have hv := hval.trans (cosine_bound hM hR c u hc hu)
  have r : 0 < R := by linarith
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^41*R^D)]
  have p := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^41*R^D)
  linarith

theorem node_charge {x y q w : ℝ} (hy : 0 < y) (hu : y ≤ 8)
    (hq : 0 ≤ q) (hw : eta x / 2^36 ≤ w) :
    eta x*q/2^39 ≤ w*(q/y) := by
  have hp : 0 ≤ eta x := by unfold eta; positivity
  have hz : 0 ≤ w := le_trans (by positivity : 0 ≤ eta x/2^36) hw
  have h₁ := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ q/8)
  have h₂ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hq hy hu) hz
  linarith

theorem threshold_gap {D : ℕ} {R E l s : ℝ} (hl : s ≤ l) (hs : 5 ≤ s)
    (he : 1/(2^41*R^D) ≤ E)
    (hpass : E/2 ≤ (l-s)/8+2*((l-s)/(s-2)^2)) :
    1/(2^41*R^D)/2 ≤ l-s := by
  linarith [shifted_cost hs hl]

/-- The uniform polynomial error follows just from the two Chebyshev bounds. -/
theorem majorizing_error {x s a b : ℝ} (hs : 5 ≤ s) (hx : x ≤ 1)
    (ha : |a| ≤ 1) (hb : 0 < b) :
    0 ≤ ((1-a/b)/(s-2*x)+1/((s-2)*b)) - 1/(s-2*x) ∧
    ((1-a/b)/(s-2*x)+1/((s-2)*b)) - 1/(s-2*x) ≤ 2/((s-2)*b) := by
  have h : 0 < s-2*x := by linarith
  have w : 0 < s-2 := by linarith
  have hh : 0 < (s-2)*b := by positivity
  have inc : (s-2)*b ≤ (s-2*x)*b :=
    mul_le_mul_of_nonneg_right (by linarith) hb.le
  have hh' : |a/((s-2*x)*b)| ≤ 1/((s-2)*b) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (s-2*x)*b)]
    exact div_le_div₀ (by norm_num) ha hh inc
  rw [abs_le] at hh'
  have e : ((1-a/b)/(s-2*x)+1/((s-2)*b)) - 1/(s-2*x) =
      1/((s-2)*b)-a/((s-2*x)*b) := by
    field_simp
    ring
  rw [e]
  constructor
  · linarith
  · rw [show (2 : ℝ)/((s-2)*b) = 2*(1/((s-2)*b)) by ring]
    linarith

end
end Cloning.Spectral
