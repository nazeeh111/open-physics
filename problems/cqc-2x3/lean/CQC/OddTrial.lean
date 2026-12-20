import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
The algebra following the moment bounds for complementary measurements.
The trace pairings are scalar inputs here. The information losses and the
numerical certificates are separate parts of the proof.
-/

noncomputable section
namespace CQC.Odd
open Finset

/-- Second-order support in the square of the second coordinate. -/
theorem square_support {f g k v t : ℝ}
    (h : g + k * (v^2 - t^2) ≤ f) :
    g + (2*t*k)*(v-t) + k*(v-t)^2 ≤ f := by
  linarith

theorem tangent_power {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    t^(n+1) + ((n:ℝ)+1)*t^n*(s-t) ≤ s^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hs
    have g := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
      (pow_nonneg ht n)) (sq_nonneg (s-t))
    push_cast
    rw [pow_succ s (n+1), pow_succ t (n+1)]
    simp only [pow_succ t n] at h ⊢
    linarith

theorem quadratic_loss {k a b : ℝ} (hk : 0 < k)
    (h : b^2 ≤ 4*k*a) (x : ℝ) : 0 ≤ a + b*x + k*x^2 := by
  apply nonneg_of_mul_nonneg_right _ hk
  linarith [sq_nonneg (b+2*k*x)]

theorem near_loss {k d e a f b : ℝ} (hk : 0 < k)
    (hd : d*a^2/2 ≤ f) (he : b^2 ≤ e^2*a^2)
    (hc : e^2 ≤ 2*d*k) (x : ℝ) : 0 ≤ f + b*x + k*x^2 := by
  apply quadratic_loss hk _ x
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg a),
    mul_le_mul_of_nonneg_left hd hk.le]

/-- A polynomial envelope after cancelling a common factor. This
    form uses no division by u or a. -/
theorem cancelled_loss {k q w p : ℝ} (hk : 0 < k)
    (h : w^2 ≤ k*(q-p)) (u a v : ℝ) :
    p*a^2 ≤ q*a^2 + 2*w*u*a*v + k*u^2*v^2 := by
  apply le_of_mul_le_mul_left _ hk
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg a),
    sq_nonneg (w*a+k*u*v)]

/-- Odd test before the expectation over the integration variable.
    Split the term from tau + r D into its two centered contributions. -/
theorem normal_cross (r z x na nj : ℝ) (h : 1+r*z ≠ 0) :
    (2*x/(1+r*z)) * (r*na+r^2*nj) =
      2*x*((r/(1+r*z))*na+(r^2/(1+r*z))*nj) := by
  field_simp

theorem trial_cancellation (x y z h H va jj na nj aj naj : ℝ) :
    (2*(va+(x^2+y^2)*H) -
      (va+jj/3 + 2*(z*aj+naj)/3 +
       2*x*((-z*h)*na+h*nj)+(x^2+y^2)*H)) -
      (x^2+y^2)*H - va =
    2*x*z*h*na-2*x*h*nj-2*naj/3-(jj+2*z*aj)/3 := by
  ring

/-- Insert the quadratic lower bounds and eliminate the two
    unmatched trace functionals. -/
theorem trial_bound {g c x z h va vb w loss gamma cost na nj aj naj
    nb ny np byPair jj avg p : ℝ}
    (hc : 0 ≤ c) (hin : loss-vb+c*(w-va)+avg ≤ 2*g)
    (hw : 2*x*z*h*na-2*x*h*nj-2*naj/3-(jj+2*z*aj)/3 ≤ w-va)
    (hp : p+2*np ≤ avg) (hb : nb = vb) (hy : ny = byPair)
    (hm : cost = nb-ny-np-c*x*z*h*na+c*x*h*nj+(c/3)*naj)
    (ho : 2*cost-gamma ≤ loss) :
    vb-2*byPair+p-(c/3)*(jj+2*z*aj)-gamma ≤ 2*g := by
  rw [hb, hy] at hm
  linarith [mul_le_mul_of_nonneg_left hw hc]

/-- The coefficient of the mixed observable after multiplication
    by the square of the weight. -/
theorem jordan_entry (l z t a b c v j delta : ℝ)
    (ha : v*(a+l*z*t) = -(j+delta)*t)
    (hb : c*b*t = 3*v) (ht : 0 < t) :
    -(2*c/3)*b*(a+l*z*t) = 2*(j+delta) := by
  apply mul_left_cancel₀ ht.ne'
  linarith [congrArg (fun y => y*(a+l*z*t)) hb]

theorem row_match (c x h z t l u a b p q mu nu m n o r v : ℝ)
    (hp : p*(l*t) = c*x*h*(a-l*z*t)-m)
    (hq : q*(l*t^2) = c*a*t/3-o)
    (hm : (1-mu)*(l*u) = n-c*x*h*b)
    (hn : nu*(l*u^2) = -r)
    (hv : c*b*t = 3*v) :
    -l*p*t-c*x*z*h*l*t+c*x*h*a = m ∧
    l*(1-mu)*u+c*x*h*b = n ∧
    -l*q*t^2+c*a*t/3 = o ∧ -l*nu*u^2 = r ∧ c*b*t/3 = v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem transfer_coefficients (p q r l t v w y d e f s : ℝ)
    (h2 : (p-s)*(l*t)^2 = v+d-e)
    (h3 : q*((l*t)^2*t) = w-f)
    (h4 : r*((l*t)^2*t^2) = y) :
    l^2*t^2*p-d+e = v+s*l^2*t^2 ∧
    l^2*t^3*q+f = w ∧ l^2*t^4*r = y := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The two rotations have opposite off-diagonal entries. -/
theorem rational_rotation (q : ℝ) :
    ((1-q^2)/(1+q^2))^2 + (2*q/(1+q^2))^2 = 1 := by
  have h : 0 < 1+q^2 := by positivity
  field_simp
  ring

def form (a b d c s : ℝ) := a*c^2+2*b*c*s+d*s^2

theorem cost_preserved {c s : ℝ} (h : c^2+s^2 = 1) (a b d : ℝ) :
    form a b d c s + form a b d (-s) c = a+d := by
  unfold form
  linarith [congrArg (fun y => (a+d)*y) h]

theorem two_orders {g p q a b v w s m l r : ℝ}
    (h1 : p-a+s*l^2*v+m ≤ 2*l^2*g)
    (h2 : q-b+s*r^2*w-m ≤ 2*r^2*g)
    (hc : a+b ≤ p+q) :
    s*(l^2*v+r^2*w) ≤ 2*(l^2+r^2)*g := by
  linarith

theorem chart_weight {l r : ℝ}
    (hl : 94/100 ≤ l) (hr : 0 ≤ r) (hu : r ≤ 106/100) :
    2*(l^2+r^2) ≤ 5*l^2 := by
  have a : (94/100:ℝ)^2 ≤ l^2 := by nlinarith
  have b : r^2 ≤ (106/100:ℝ)^2 := by nlinarith
  linarith

theorem bits {l r v w g : ℝ}
    (hl : 94/100 ≤ l) (hl' : l ≤ 106/100)
    (hr : 94/100 ≤ r) (hr' : r ≤ 106/100)
    (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : (1/10000)*(l^2*v+r^2*w) ≤ 2*(l^2+r^2)*(Real.log 2*g)) :
    (v+w)/(50000*Real.log 2) ≤ g := by
  have a := chart_weight hl (by linarith) hr'
  have b := chart_weight hr (by linarith) hl'
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < 2*(l^2+r^2) := by
    have : 0 < l := by linarith
    positivity
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_right a hv, mul_le_mul_of_nonneg_right b hw]

end CQC.Odd
