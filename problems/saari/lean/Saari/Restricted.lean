import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Algebra at the two singular limits in the spatial restricted problem

These lemmas concern identities *after* taking leading coefficients. They do
not assume real signs of the continued lengths. The order comparisons and
the existence of the series field in the paper are outside these lemmas.
-/
namespace Saari.Restricted
variable {K : Type*} [Field K] [CharZero K]

/-- Two positive-order zeros give a nonzero leading gradient square.
The mass ratio k and the primary mass a are nonzero. -/
theorem simultaneous_gradient (a k : K) (ha : a ≠ 0) (hk : k ≠ 0) :
    (-(a*(1+1/k^2))/2)^2 - (a*(1-1/k^2))^2/4 ≠ 0 := by
  have h : (-(a*(1+1/k^2))/2)^2 - (a*(1-1/k^2))^2/4 = a^2/k^2 := by
    field_simp
    ring
  rw [h]
  exact div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hk)

/-- If the transverse positions have hidden poles in the unequal-mass
branch, the leading Jacobi, vertical and horizontal equations contradict
the nonzero leading gradient square. -/
theorem hidden_impossible {P A Y s : K}
    (hQ : P^2-A^2/4 ≠ 0) (hJ : Y^2 = 9*s^2/16)
    (hV : A = -(9/2)*s^2) (hX : P = 3*s*Y) : False := by
  apply hQ
  rw [hV,hX]
  linear_combination (9*s^2)*hJ

omit [CharZero K] in
/-- Reduction of the leading radial equation with a possibly varying
logarithmic derivative of the selected exponential monomial. -/
theorem forced_rate {w dw ddw u du A dA : K}
    (hc : du = -1-u^2)
    (ha : A = -dw-1-u^2-(w-u)^2)
    (hd : dA = -ddw-2*u*du-2*(w-u)*(dw-du))
    (hr : ddw+3*w*dw+w^3+A*w+dA+2*A*u = 0) : 2*u = 3*w := by
  rw [ha,hd,hc] at hr
  linear_combination hr

/-- For an additive operator L, the four homogeneous coefficient
equations have zero kernel if L and L-2 are injective. No division by
L-4 is needed. -/
theorem coefficient_kernel (L : K →+ K)
    (hL : Function.Injective L) (hS : Function.Injective (fun a => L a - 2*a))
    {p q v h : K} (hp : L (L p + 2*p) = h)
    (hq : L (L q - 4*q) - 2*(L q - 4*q) = h)
    (hv : L (L v) - 2*L v = h)
    (hn : p+q = 2*v) : p = 0 ∧ q = 0 ∧ v = 0 ∧ h = 0 := by
  have h1 : L p + 2*p = L v - 2*v := by
    apply hL
    rw [hp, map_sub, two_mul, map_add]
    simpa only [two_mul] using hv.symm
  have h2 : L q - 4*q = L v := hS (hq.trans hv.symm)
  have h3 : L p + L q = 2*L v := by
    rw [← map_add, hn, two_mul, map_add, two_mul]
  have h4 : -2*p+4*q-2*v = 0 := by linear_combination -h1 - h2 + h3
  have h5 : p = v := by linear_combination (2/3)*hn - (1/6)*h4
  have h6 : v = 0 := by
    rw [h5] at h1
    linear_combination (1/4)*h1
  have h7 : q = 0 := by rw [h5,h6,zero_add,mul_zero] at hn; exact hn
  rw [h5,h6,mul_zero,map_zero,add_zero,map_zero] at hp
  exact ⟨h5.trans h6,h7,h6,hp.symm⟩

/-- At order three the exact coefficient of the observable is fixed,
including when the other primary's signed length has the opposite sign. -/
theorem third_coefficient {a k d m c x p q v h : K}
    (hk : k = -9*a/8)
    (hc : c^2*d*x = 1)
    (hp : 15*p = h)
    (hq : -k*q = k*h + d*9*m*c^3)
    (hv : 3*v = h)
    (hn : p+q-2*v = 0) :
    a*x*p/2+m*c = 7*m*c/6 := by
  have h1 : 24*k*p + d*9*m*c^3 = 0 := by
    linear_combination -hq - k*hn + (5*k/3)*hp - (2*k/3)*hv
  rw [hk] at h1
  linear_combination (-x/54)*h1 + (m*c/6)*hc

/-- Zero at the opposite frequency cannot be the conjugate partner of
the coefficient computed in the preceding lemma. -/
theorem no_real_pair {m c f g : ℂ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hf : f = 7*m*c/6) (hg : g = 0) (hr : f = star g) : False := by
  rw [hg,star_zero,hf] at hr
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm) hc)
    (by norm_num)) hr

/-- For a zero next to a pole of x, the leading relative speed and its
derivative are incompatible with the horizontal equation when y has
no pole of order 5/2. The scale and mass are nonzero. -/
theorem lone_without_hidden {m s a C t : K} (hm : m ≠ 0) (hs : s ≠ 0)
    (hC : a*C = -m) (hX : (5/2)*s^2 = -m)
    (hr : s^2 = 2*t-2*m+2*a*C)
    (hv : -s*t = -2*m*s - 2*a*C*s) : False := by
  apply mul_ne_zero hm hs
  linear_combination (-5/9)*hv + (5*s/18)*hr - (s/9)*hX + (5*s/3)*hC

/-- In the remaining balance y and z have poles of order 5/2.
The relative speed derivative is again incompatible with the other
leading equations. -/
theorem lone_with_hidden {m s a C t Y : K} (hm : m ≠ 0) (hs : s ≠ 0)
    (hC : a*C = -m) (hZ : 10*s^2 = -m)
    (hX : (5/2)*s^2*C = -5*s*Y-m*C)
    (hr : s^2 = 2*t-2*m+2*a*C)
    (hv : -s*t = -2*m*s - 2*a*(C*s+Y)) : False := by
  have hY : Y = (3/2)*s*C := by
    apply mul_left_cancel₀ hs
    linear_combination (1/5)*hX - (C/5)*hZ
  rw [hY] at hv
  apply mul_ne_zero hm hs
  linear_combination (-20/99)*hv + (10*s/99)*hr - (s/99)*hZ + (40*s/33)*hC

end Saari.Restricted
