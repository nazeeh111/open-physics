import CQC.TwinPencil
import Mathlib.Tactic.FieldSimp

/-! Error propagation for the affine enclosures. The variables in the
linear term may be dependent. Error in each rounded coefficient is
assumed bounded by the unit supplied by the caller. -/

noncomputable section
namespace CQC.Twin.Interval

def encl (x a l e : ℝ) := |x-a-l| ≤ e

theorem radius {x a l e L : ℝ} (h : encl x a l e) (hl : |l| ≤ L) :
    |x-a| ≤ L+e := by
  unfold encl at h
  rw [show x-a = l+(x-a-l) by ring]
  exact (abs_add_le _ _).trans (add_le_add hl h)

theorem plus {x a l e y b k f : ℝ} (h : encl x a l e) (g : encl y b k f) :
    encl (x+y) (a+b) (l+k) (e+f) := by
  unfold encl at *
  rw [show x+y-(a+b)-(l+k) = (x-a-l)+(y-b-k) by ring]
  exact (abs_add_le _ _).trans (add_le_add h g)

theorem times {x a l e y b k f L K : ℝ} (h : encl x a l e) (g : encl y b k f)
    (hl : |l| ≤ L) (hk : |k| ≤ K) :
    encl (x*y) (a*b) (a*k+b*l) (|a| * f+|b| * e+(L+e)*(K+f)) := by
  have h₁ := radius h hl
  have h₂ := radius g hk
  have h₃ := mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  unfold encl at *
  rw [show x*y-a*b-(a*k+b*l) = (a*(y-b-k)+b*(x-a-l))+(x-a)*(y-b) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left g (abs_nonneg a))
      (mul_le_mul_of_nonneg_left h (abs_nonneg b))
  · rw [abs_mul]
    exact h₃

theorem mesh {x a l e b k η : ℝ} (h : encl x a l e)
    (hc : |a-b| ≤ η) (hr : |l-k| ≤ 3*η) :
    encl x b k (e+4*η) := by
  unfold encl at *
  rw [show x-b-k = (x-a-l)+((a-b)+(l-k)) by ring]
  apply (abs_add_le _ _).trans
  rw [show e+4*η = e+(η+3*η) by ring]
  exact add_le_add h ((abs_add_le _ _).trans (add_le_add hc hr))

theorem division {x a l e y b k f t r R K η : ℝ}
    (h : encl x a l e) (g : encl y b k f)
    (hk : |k| ≤ K) (hr : |r| ≤ R) (hb : 0 < b-(K+f))
    (hc : |a-b*t| ≤ b*η) (hs : |l-k*t-b*r| ≤ 3*b*η) :
    encl (x/y) t r ((e+|t| * f+4*b*η+R*(K+f))/(b-(K+f))) := by
  have h₁ := radius g hk
  have h₂ : b-(K+f) ≤ y := by linarith only [(abs_le.mp h₁).1]
  have h₃ := hb.trans_le h₂
  have h₄ : |x-y*(t+r)| ≤ e+|t| * f+4*b*η+R*(K+f) := by
    rw [show x-y*(t+r) = ((x-a-l)+(-t)*(y-b-k)+((a-b*t)+(l-k*t-b*r)))+
         (-r)*(y-b) by ring]
    have hm : |(-r)*(y-b)| ≤ R*(K+f) := by
      rw [abs_mul,abs_neg]
      exact mul_le_mul hr h₁ (abs_nonneg _) ((abs_nonneg _).trans hr)
    have hn : |(-t)*(y-b-k)| ≤ |t| * f := by
      rw [abs_mul,abs_neg]
      exact mul_le_mul_of_nonneg_left g (abs_nonneg _)
    have ho : |(a-b*t)+(l-k*t-b*r)| ≤ 4*b*η := by
      exact (abs_add_le _ _).trans ((add_le_add hc hs).trans (le_of_eq (by ring)))
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h hn)) ho)) hm)
  unfold encl
  have hid : x/y-t-r = (x-y*(t+r))/y := by field_simp; ring
  rw [hid,abs_div,abs_of_pos h₃]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) hb h₂).trans
    (div_le_div_of_nonneg_right h₄ hb.le)

theorem positive_part (x a : ℝ) :
    0 ≤ (max 0 x)^2 - (2*(max 0 a)*x-(max 0 a)^2) ∧
    (max 0 x)^2 - (2*(max 0 a)*x-(max 0 a)^2) ≤ (x-a)^2 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 a with ha|ha
  · rw [max_eq_right hx,max_eq_right ha]
    constructor <;> nlinarith only [sq_nonneg (x-a)]
  · rw [max_eq_right hx,max_eq_left ha]
    constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hx ha]
  · rw [max_eq_left hx,max_eq_right ha]
    constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx]
  · rw [max_eq_left hx,max_eq_left ha]
    constructor <;> nlinarith only [sq_nonneg (x-a)]

end CQC.Twin.Interval
