import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Identities used in the two local certificates. No Euclidean regularity is assumed here. -/
namespace Foam

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {C F : Type*} [Fintype C] [Fintype F] [DecidableEq C]

def transfer (src dst : F → C) (t : F → K) (i : C) : K :=
  ∑ e, ((if src e = i then t e else 0) - (if dst e = i then t e else 0))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cancels (src dst : F → C) (t : F → K) :
    ∑ i, transfer src dst t i = 0 := by
  unfold transfer
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq]

/-- The cells may be any finite quotient. Both incidences of each face evaluate the same transfer. -/
theorem gluing (src dst : F → C) (t : F → K)
    (area vol price linear defect : C → K) (mu : K)
    (fixed : ∀ i, vol i = 0) (balance : ∑ i, linear i = 0)
    (star : ∀ i, mu * defect i ≤ area i - price i * vol i + (vol i)^2 / 2 -
       linear i + transfer src dst t i) :
    mu * ∑ i, defect i ≤ ∑ i, area i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => star i)
  simp only [fixed, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, balance, cancels, ← Finset.mul_sum] at h
  exact h

theorem rigid (src dst : F → C) (t : F → K)
    (area vol price linear defect : C → K) (mu : K) (pos : 0 < mu)
    (fixed : ∀ i, vol i = 0) (balance : ∑ i, linear i = 0)
    (star : ∀ i, mu * defect i ≤ area i - price i * vol i + (vol i)^2 / 2 -
       linear i + transfer src dst t i)
    (nn : ∀ i, 0 ≤ defect i) (equality : ∑ i, area i = 0) (i : C) :
    defect i = 0 := by
  have g := gluing src dst t area vol price linear defect mu fixed balance star
  rw [equality] at g
  have h := Finset.single_le_sum (f := defect) (fun j _ => nn j) (Finset.mem_univ i)
  exact le_antisymm (h.trans (le_of_mul_le_mul_left (by simpa only [mul_zero] using g) pos)) (nn i)

/-- s = |J|, a is a polynomial scalar, b = J·n, d = n·n.
    e is the squared residual of the vector approximation. -/
theorem envelope (s a b d e m : K) (hs : 0 ≤ s) (hm : 0 < m)
    (ha : m ≤ a) (he : 0 ≤ e) (res : e = s^2 - 2*a*b + a^2*d) :
    b + a*(1-d)/2 - (s^2-a^2)^2/(2*m^3) ≤ s ∧
    s ≤ b + a*(1-d)/2 + e/(2*m) := by
  have ap : 0 < a := lt_of_lt_of_le hm ha
  have h1 : m^3 ≤ a*(s+a)^2 := by
    have aa : 0 ≤ s+a := add_nonneg hs ap.le
    have h2 : m^2 ≤ (s+a)^2 := pow_le_pow_left₀ hm.le (ha.trans (le_add_of_nonneg_left hs)) 2
    rw [pow_succ']
    exact mul_le_mul ha h2 (sq_nonneg m) ap.le
  constructor
  · have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (s-a))
    have h3 := mul_nonneg he (pow_nonneg hm.le 3)
    have h4 : 0 ≤ (m^3 * e + a * (s+a)^2 * (s-a)^2 - m^3 * (s-a)^2) := by
      nlinarith only [h2,h3]
    rw [res] at h4
    field_simp
    apply le_of_mul_le_mul_left _ ap
    nlinarith only [h4]
  · have h := mul_nonneg (sub_nonneg.mpr ha) he
    have h2 := mul_nonneg hm.le (sq_nonneg (s-a))
    rw [res] at h
    rw [res]
    field_simp
    apply le_of_mul_le_mul_left _ ap
    nlinarith only [h,h2]
/-- An epsilon-optimality test from a box lower bound, plus a repair cost.
    The proof is independent of how the bounds were found. -/
theorem squeeze {B L U Kstar eps seam : K} (lo : L ≤ B) (hi : B ≤ U)
    (floor : B ≤ Kstar) (repair : Kstar ≤ B + seam) (gap : U - L + seam < eps) :
    L ≤ Kstar ∧ Kstar ≤ U + seam ∧ U + seam - L < eps := by
  exact ⟨lo.trans floor, repair.trans (add_le_add_left hi seam), by linarith⟩

/-- Protected elimination, in one pivot direction. If the protected remainder
    is positive, a negative direction cannot be hidden by the eliminated variable. -/
theorem pivot (p u v a r : K) (hp : 0 < p)
    (bound : r ≤ a - v^2 / p) :
    r ≤ p*u^2 + 2*u*v + a := by
  refine bound.trans ?_
  field_simp
  nlinarith only [sq_nonneg (p*u + v)]
end Foam

namespace Foam
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Only horizontal translations and their central coordinates are needed here. -/
def composeH (u v : K × K × K) : K × K × K :=
  (u.1 + v.1, u.2.1 + v.2.1,
    u.2.2 + v.2.2 + u.1*v.2.1 - u.2.1*v.1)

def repeatH (u : K × K × K) : ℕ → K × K × K
  | 0 => (0,0,0)
  | m+1 => composeH (repeatH u m) u

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem repeatH_eq (a b c : K) (m : ℕ) :
    repeatH (a,b,c) m = ((m : K)*a,m*b,m*c) := by
  induction m with
  | zero => simp [repeatH]
  | succ m ih =>
    rw [repeatH, ih]
    simp only [composeH, Nat.cast_succ, Prod.mk.injEq]
    constructor
    · ring
    constructor <;> ring

/-- Two closed walks with these horizontal labels cannot have commuting positive powers. -/
theorem obstruction (s t : K) (m n : ℕ) (hm : 0 < (m : K)) (hn : 0 < (n : K)) :
    let a := repeatH (-2,1,s) m
    let b := repeatH (-1,-1,t) n
    composeH a b ≠ composeH b a := by
  dsimp only
  rw [repeatH_eq,repeatH_eq]
  intro h
  have H := congrArg (fun x : K × K × K => x.2.2) h
  simp only [composeH] at H
  nlinarith only [H,mul_pos hm hn]

/-- A directed local potential lower bound holds on all finite unions of cycles. -/
theorem cycle_bound {I : Type*} [Fintype I] (next : Equiv.Perm I)
    (w p d : I → K) (k : K)
    (h : ∀ i, k*d i ≤ w i + p i - p (next i)) :
    k * ∑ i, d i ≤ ∑ i, w i := by
  have g := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp next p] at g
  simpa using g
end Foam

namespace Foam
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- At an extreme triple of Robin coefficients, estimate the signed balance on the trace plane.
    The two terms of the sum are the real and imaginary parts. -/
theorem robin_vertex (a b c x y z : K) (abc : a+b+c=0) (xyz : x+y+z=0) :
    3 * ((a^2+x^2)-(b^2+y^2))^2 ≤ (a^2+b^2+c^2+x^2+y^2+z^2)^2 := by
  have hc : c = -(a+b) := by linarith
  have hz : z = -(x+y) := by linarith
  rw [hc,hz]
  have h1 := sq_nonneg (3*((a+b)^2+(x+y)^2)-((a-b)^2+(x-y)^2))
  have h2 := sq_nonneg ((a+b)*(x-y)-(x+y)*(a-b))
  nlinarith only [h1,h2]

/-- The scalar Schur estimate used for the long-wave theorem, including a margin. -/
theorem long_wave_margin (r u y : K) (hr : r^2 ≤ (16/1000:K)^2) :
    (4/1000:K)*(u^2+y^2) ≤
      (45/1000-34*r^2)*u^2 + (1-25*r^2)*y^2 - (201/10)*r*u*y := by
  have hx := mul_le_mul_of_nonneg_right hr (sq_nonneg u)
  have hy := mul_le_mul_of_nonneg_right hr (sq_nonneg y)
  have h := sq_nonneg ((201:K)*r*u-19*y)
  nlinarith only [hx,hy,h,sq_nonneg u,sq_nonneg y]

/-- If a first-order skew contribution is orthogonal to the admissible gradients,
    averaging the two ambient tensors keeps the pairing and saves the squared difference. -/
theorem average_pairing {I : Type*} [Fintype I] (g u v : I → K)
    (cancel : ∑ i, g i * (u i - v i) = 0) :
    (∑ i, g i * ((u i + v i)/2)) = ∑ i, g i*u i := by
  simp_rw [mul_sub] at cancel
  rw [Finset.sum_sub_distrib] at cancel
  simp_rw [← mul_div_assoc, mul_add]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← sub_eq_zero.mp cancel]
  ring

theorem average_gain {I : Type*} [Fintype I] (u v : I → K) :
    ∑ i, ((u i + v i)/2)^2 =
       ∑ i, ((u i)^2/2+(v i)^2/2-(u i-v i)^2/4) := by
  apply Finset.sum_congr rfl
  intro i _
  ring
end Foam
