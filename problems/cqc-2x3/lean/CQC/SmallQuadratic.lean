import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Completing the square when the two increments have opposite
signs, and applying the weighted Cauchy inequality otherwise. -/
noncomputable section
namespace CQC.Small

def multiplier (A x z : ℝ) := (74/100)^2*x^2/A + 43/100*z^2

structure Estimates (A x z m n C : ℝ) : Prop where
  base : 1/3 ≤ A
  x0 : 0 ≤ x
  z0 : 0 ≤ z
  x1 : x ≤ 1/5
  z1 : z ≤ 1/5
  loX : 2*x/3 ≤ m
  hiX : m ≤ 74/100*x
  loZ : z/10 ≤ n
  hiZ : n ≤ 145/1000*z
  mix0 : 0 ≤ C
  mixX : C ≤ 42/100*x
  mixZ : C ≤ 42/100*z

variable {A x z m n C : ℝ}

theorem ranges (h : Estimates A x z m n C) :
    0 ≤ multiplier A x z ∧ multiplier A x z ≤ 83/1000 := by
  have ha : 0 < A := by linarith only [h.base]
  have hx := pow_le_pow_left₀ h.x0 h.x1 2
  have hz := pow_le_pow_left₀ h.z0 h.z1 2
  unfold multiplier
  refine ⟨by positivity,?_⟩
  have he : (74/100:ℝ)^2*x^2/A ≤ (74/100)^2*(1/5)^2*3 := by
    rw [div_le_iff₀ ha]
    linarith only [hx,h.base]
  linarith only [he,hz]

theorem priced (h : Estimates A x z m n C) :
    m^2 ≤ (74/100)^2*x^2 ∧ n^2 ≤ 43/100*z^2*(1/20) := by
  have hm : 0 ≤ m := by linarith only [h.x0,h.loX]
  have hn : 0 ≤ n := by linarith only [h.z0,h.loZ]
  constructor
  · simpa only [mul_pow] using pow_le_pow_left₀ hm h.hiX 2
  linarith only [pow_le_pow_left₀ hn h.hiZ 2,sq_nonneg z]

theorem funds (h : Estimates A x z m n C) :
    m^2 ≤ multiplier A x z*(A-5*C^2) ∧
    n^2 ≤ multiplier A x z*(1/20-C^2/(4*A)) := by
  have ha : 0 < A := by linarith only [h.base]
  have hg : multiplier A x z*A = (74/100)^2*x^2+43/100*z^2*A := by
    rw [multiplier,add_mul,div_mul_cancel₀ _ ha.ne']
  obtain ⟨a,b⟩ := priced h
  have e := (ranges h).2
  have hx := pow_le_pow_left₀ h.mix0 h.mixX 2
  have hz := pow_le_pow_left₀ h.mix0 h.mixZ 2
  have hm := mul_le_mul_of_nonneg_right e (sq_nonneg C)
  constructor
  · linarith only [a,hg,hm,hz,mul_le_mul_of_nonneg_right h.base (sq_nonneg z),sq_nonneg z]
  apply le_of_mul_le_mul_right _ ha
  rw [mul_assoc (multiplier _ _ _),sub_mul,
    show C^2/(4*A)*A=C^2/4 by field_simp; ring]
  linarith only [hg,hm,hx,mul_le_mul_of_nonneg_right b ha.le,sq_nonneg x]

theorem same_direction (h : Estimates A x z m n C) (a b : ℝ) :
    (m*a+n*b)^2 ≤ multiplier A x z*(A*a^2+1/20*b^2) := by
  have ha : 0 < A := by linarith only [h.base]
  obtain ⟨hm,hn⟩ := priced h
  have hq : m^2/A+20*n^2 ≤ multiplier A x z := by
    unfold multiplier
    exact add_le_add (div_le_div_of_nonneg_right hm ha.le) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
  apply sub_nonneg.mp
  have he : (m^2/A+20*n^2)*(A*a^2+1/20*b^2)-(m*a+n*b)^2 =
      (20*A*n*a-m*b)^2/(20*A) := by field_simp; ring
  rw [he]
  positivity

theorem opposite_direction (h : Estimates A x z m n C) {a b : ℝ} (hab : a*b ≤ 0) :
    (m*a+n*b)^2 ≤ multiplier A x z*(A*a^2+1/20*b^2+C*(a*b)) := by
  have ha : 0 < A := by linarith only [h.base]
  have hg := (ranges h).1
  have hm : 0 ≤ m := by linarith only [h.x0,h.loX]
  have hn : 0 ≤ n := by linarith only [h.z0,h.loZ]
  have hmn : m*a*(n*b) ≤ 0 := by
    rw [mul_mul_mul_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hm hn) hab
  obtain ⟨u,v⟩ := funds h
  by_cases hs : m*a*(m*a+n*b) ≤ 0
  · have hl : (1/20-C^2/(4*A))*b^2 ≤ A*a^2+1/20*b^2+C*(a*b) := by
      apply sub_nonneg.mp
      have he : A*a^2+1/20*b^2+C*(a*b)-(1/20-C^2/(4*A))*b^2 =
          (2*A*a+C*b)^2/(4*A) := by field_simp; ring
      rw [he]
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hg)
    rw [← mul_assoc]
    linarith only [hs,hmn,mul_le_mul_of_nonneg_right v (sq_nonneg b)]
  have hs' : n*b*(m*a+n*b) ≤ 0 := by
    apply le_of_mul_le_mul_left _ (lt_of_not_ge hs)
    rw [mul_zero,mul_mul_mul_comm]
    exact mul_nonpos_of_nonpos_of_nonneg hmn (mul_self_nonneg _)
  have hl : (A-5*C^2)*a^2 ≤ A*a^2+1/20*b^2+C*(a*b) := by
    linarith only [sq_nonneg (b+10*C*a)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hg)
  rw [← mul_assoc]
  linarith only [hs',hmn,mul_le_mul_of_nonneg_right u (sq_nonneg a)]

end CQC.Small
