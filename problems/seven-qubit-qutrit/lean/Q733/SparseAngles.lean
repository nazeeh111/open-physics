import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two- and four-term phase cancellations, the sector equation
on support 23 and the fourth-power equation on support 26. -/
namespace Q733.SparseAngles
noncomputable section
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

theorem unit_conj {a : ℂ} (h : Complex.normSq a = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj, h, Complex.ofReal_one]

theorem unit_ne_zero {a : ℂ} (h : Complex.normSq a = 1) : a ≠ 0 := by
  intro hz
  rw [hz, map_zero] at h
  exact zero_ne_one h

theorem paired (a b c d : ℂ)
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (hc : Complex.normSq c = 1) (hd : Complex.normSq d = 1)
    (h : a + b + c + d = 0) :
    (a+b=0 ∧ c+d=0) ∨ (a+c=0 ∧ b+d=0) ∨ (a+d=0 ∧ b+c=0) := by
  have t := congrArg (fun x : ℂ => conj x) h
  simp only [map_add, map_zero] at t
  have r : (a+b)*(a+c)*(a+d)=0 := by
    linear_combination a^2*h + a*b*c*d*t - b*c*d*(unit_conj ha) -
      a*c*d*(unit_conj hb) - a*b*d*(unit_conj hc) - a*b*c*(unit_conj hd)
  rcases mul_eq_zero.mp r with h₀|h₀
  · rcases mul_eq_zero.mp h₀ with h₁|h₁
    · exact Or.inl ⟨h₁, by linear_combination h - h₁⟩
    · exact Or.inr (Or.inl ⟨h₁, by linear_combination h - h₁⟩)
  · exact Or.inr (Or.inr ⟨h₀, by linear_combination h - h₀⟩)

theorem two_signs (z : ℂ) (h : z^2=1) : z=1 ∨ z= -1 := by
  have p : (z-1)*(z+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp p with a|a
  · exact Or.inl (sub_eq_zero.mp a)
  · exact Or.inr (eq_neg_of_add_eq_zero_left a)

theorem same_square (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2=y^2) :
    x=y := by
  have a : (x-y)*(x+y)=0 := by linear_combination h
  rcases mul_eq_zero.mp a with t|t
  · exact sub_eq_zero.mp t
  · linarith

theorem unit_sum (r t : ℂ) (hr : Complex.normSq r = 1) (ht : Complex.normSq t = 1)
    (h : Complex.normSq (1+r) = Complex.normSq (1+t)) :
    t*(1+r)^2 = r*(1+t)^2 := by
  have a : (1+r)*conj (1+r) = (1+t)*conj (1+t) := by
    rw [Complex.mul_conj, Complex.mul_conj, h]
  rw [map_add, map_one, map_add, map_one] at a
  linear_combination r*t*a - (1+r)*t*(unit_conj hr) + (1+t)*r*(unit_conj ht)

theorem sector (b z d u : ℂ)
    (hb : Complex.normSq b = 1) (hz : Complex.normSq z = 1)
    (hd : Complex.normSq d = 1) (hu : u^2=1)
    (off : 1 + u*z ≠ 0)
    (det : z*d^2*(1+u*b)^2 = b^3*(1+u*z)^2) :
    (z=b ∨ z*b=1) ∧ (d=b ∨ d= -b) := by
  have hu' : Complex.normSq u = 1 := by
    rcases two_signs u hu with e|e <;> rw [e] <;> simp
  have mag := congrArg Complex.normSq det
  simp only [map_mul, map_pow, hz, hd, hb, one_pow, one_mul] at mag
  have eq := same_square _ _ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) mag
  have t := unit_sum (u*b) (u*z) (by rw [map_mul, hu', hb, one_mul])
    (by rw [map_mul, hu', hz, one_mul]) eq
  have t' : z*(1+u*b)^2=b*(1+u*z)^2 := by
    rw [mul_assoc, mul_assoc] at t
    exact mul_left_cancel₀ (unit_ne_zero hu') t
  have f : (z-b)*(1-z*b)=0 := by
    linear_combination t' - (z*b^2-b*z^2)*hu
  have g : b*(1+u*z)^2*((d-b)*(d+b))=0 := by
    linear_combination det - d^2*t'
  constructor
  · rcases mul_eq_zero.mp f with e|e
    · exact Or.inl (sub_eq_zero.mp e)
    · exact Or.inr (sub_eq_zero.mp e).symm
  · have non := mul_ne_zero (unit_ne_zero hb) (pow_ne_zero 2 off)
    rcases mul_eq_zero.mp ((mul_eq_zero.mp g).resolve_left non) with e|e
    · exact Or.inl (sub_eq_zero.mp e)
    · exact Or.inr (eq_neg_of_add_eq_zero_left e)

theorem fourth (b c : ℂ) (hb : Complex.normSq b = 1) (hc : Complex.normSq c = 1)
    (h : (c+b)^4=c*(c-b)^4) : c=1 ∧ b^2= -1 := by
  have mag := congrArg Complex.normSq h
  simp only [map_mul, map_pow, hc, one_mul] at mag
  rw [show 4=2*2 from rfl, pow_mul, pow_mul] at mag
  have q := same_square _ _ (sq_nonneg _) (sq_nonneg _) mag
  have r := same_square _ _ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) q
  have a : (c+b)*conj (c+b) = (c-b)*conj (c-b) := by
    rw [Complex.mul_conj, Complex.mul_conj, r]
  rw [map_add, map_sub] at a
  have ortho : c*conj b + b*conj c = 0 := by linear_combination a/2
  have s : c^2+b^2=0 := by
    linear_combination c*b*ortho - c^2*(unit_conj hb) - b^2*(unit_conj hc)
  have off : c-b ≠ 0 := by
    intro z
    rw [z, map_zero] at r
    have p := Complex.normSq_eq_zero.mp r
    exact unit_ne_zero hc (by linear_combination (p+z)/2)
  have f : (1-c)*(c-b)^4=0 := by linear_combination h - 8*b*c*s
  have e := (sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right (pow_ne_zero 4 off))).symm
  refine ⟨e, ?_⟩
  rw [e] at s
  linear_combination s

end
end Q733.SparseAngles
