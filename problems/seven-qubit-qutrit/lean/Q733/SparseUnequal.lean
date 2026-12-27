import Q733.SparseAngles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Unequal transition lengths and the two extra angular constraints
for measurements with eighteen outcomes. -/
namespace Q733.SparseUnequal
noncomputable section
open scoped ComplexConjugate
open Q733.SparseAngles
set_option maxHeartbeats 1500000

theorem direction (x y : ℂ) (r : ℝ)
    (hx : Complex.normSq x = 1) (hy : Complex.normSq y = 1) :
    (r:ℂ)*(x+y) = x*y*conj ((r:ℂ)*(x+y)) := by
  rw [map_mul, map_add, Complex.conj_ofReal]
  linear_combination -(r:ℂ)*y*(unit_conj hx) - (r:ℂ)*x*(unit_conj hy)

theorem coincide (U V p q : ℂ)
    (hu : U = p * conj U) (hv : V = q * conj V) (h : U + V = 0) :
    (U=0 ∧ V=0) ∨ p=q := by
  by_cases e : U=0
  · exact Or.inl ⟨e, by simpa only [e, zero_add] using h⟩
  · right
    have t : V = -U := eq_neg_of_add_eq_zero_right h
    rw [t, map_neg, mul_neg, neg_inj] at hv
    have nz : conj U ≠ 0 := by
      intro k
      rw [k, mul_zero] at hu
      exact e hu
    exact mul_right_cancel₀ nz (hu.symm.trans hv)

theorem two_pairs (a b c d : ℂ) (r s : ℝ)
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (hc : Complex.normSq c = 1) (hd : Complex.normSq d = 1)
    (hr : r ≠ 0) (hs : s ≠ 0)
    (h : (r:ℂ)*(a+b)+(s:ℂ)*(c+d)=0) :
    (a+b=0 ∧ c+d=0) ∨ a*b=c*d := by
  rcases coincide _ _ _ _ (direction a b r ha hb) (direction c d s hc hd) h with p|p
  · exact Or.inl ⟨(mul_eq_zero.mp p.1).resolve_left (Complex.ofReal_ne_zero.mpr hr),
      (mul_eq_zero.mp p.2).resolve_left (Complex.ofReal_ne_zero.mpr hs)⟩
  · exact Or.inr p

theorem double_entry (a b c : ℂ)
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (hc : Complex.normSq c = 1) (h : a+2*b+c=0) :
    a= -b ∧ c= -b := by
  have g : a+b+b+c=0 := by linear_combination h
  rcases paired a b b c ha hb hb hc g with p|p|p
  · exact ⟨eq_neg_of_add_eq_zero_left p.1, eq_neg_of_add_eq_zero_right p.2⟩
  · exact ⟨eq_neg_of_add_eq_zero_left p.1, eq_neg_of_add_eq_zero_right p.2⟩
  · have e : b=0 := by linear_combination p.2/2
    exact (unit_ne_zero hb e).elim

theorem conjugate_factor (P Q r : ℂ) (hr : r^2=2) (h : P+r*Q=0) :
    P^2-2*Q^2=0 := by
  linear_combination (P-r*Q)*h + Q^2*hr

theorem fourth_ratio (a b w r : ℂ) (hr : r^2=2) (hab : a*b=w^2)
    (h : 2*w+r*(a+b)=0) : a^4= -w^4 := by
  have t := conjugate_factor (2*w) (a+b) r hr h
  have p : a^2+b^2=0 := by linear_combination -t/2 - 2*hab
  linear_combination a^2*p - (a*b+w^2)*hab

theorem relative_size (s u : ℝ) (h : s^2=1+u^2) (pos : u ≠ 0) :
    s ≠ 1 ∧ s ≠ -1 := by
  have nz := pow_ne_zero 2 pos
  constructor <;> intro e <;> subst s <;> apply nz <;> linear_combination -h

end
end Q733.SparseUnequal
