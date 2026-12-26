import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The four points in each oriented Hamming slice.
The variables a through d and u through w' are the conjugated
amplitudes on a slice and its complement. -/
namespace Q733.HammingSplit

noncomputable section
set_option maxHeartbeats 1400000

theorem split_row (a b c d u v w w' p q : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hw : w ≠ 0) (hw' : w' ≠ 0)
    (h : p * (v/a + u/b) = q * (d/w + c/w')) :
    p * ((a*u+b*v)*(w*w')) = q * ((c*w+d*w')*(a*b)) := by
  field_simp at h
  linear_combination h

theorem nontrivial_pair (a b c : ℂ) (ha : a ≠ 0) :
    a+b ≠ 0 ∨ a+c ≠ 0 ∨ b+c ≠ 0 := by
  by_contra h
  push_neg at h
  apply ha
  linear_combination h.1 / 2 + h.2.1 / 2 - h.2.2 / 2

theorem paired (r s a b c d p q : ℂ)
    (hr : r ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0)
    (h₁ : p * (r*d) = q * (s*a)) (h₂ : p * (s*c) = q * (r*b)) :
    p ≠ 0 ∧ q ≠ 0 ∧ s ≠ 0 ∧ (q/p)^2 = (c*d)/(a*b) := by
  have hp : p ≠ 0 := by
    intro z
    have hq := hpq.resolve_left (not_not.mpr z)
    exact mul_ne_zero hq (mul_ne_zero hr hb) (by rw [← h₂, z, zero_mul])
  have hs : q * (s*a) ≠ 0 := h₁ ▸ mul_ne_zero hp (mul_ne_zero hr hd)
  have hq : q ≠ 0 := left_ne_zero_of_mul hs
  have hsn : s ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hs)
  refine ⟨hp,hq,hsn,?_⟩
  rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hp) (mul_ne_zero ha hb)]
  apply mul_left_cancel₀ (mul_ne_zero hr hsn)
  linear_combination -p * (s*c) * h₁ - q * (s*a) * h₂

theorem opposite_ratios (a b c d u v w w' p q : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hw' : w' ≠ 0)
    (hpq : p ≠ 0 ∨ q ≠ 0) (hr : a*u+b*v ≠ 0)
    (h₁ : p * (v/a + u/b) = q * (d/w + c/w'))
    (h₂ : p * (w'/c + w/d) = q * (b/u + a/v)) :
    p ≠ 0 ∧ q ≠ 0 ∧ (q/p)^2 = (u*v*(w*w'))/(a*b*(c*d)) := by
  have h := paired _ _ _ _ _ _ p q hr
    (mul_ne_zero ha hb) (mul_ne_zero hc hd)
    (mul_ne_zero hw hw') hpq
    (split_row a b c d u v w w' p q ha hb hw hw' h₁)
    (split_row c d a b w w' u v p q hc hd hu hv h₂)
  exact ⟨h.1,h.2.1,h.2.2.2⟩

end
end Q733.HammingSplit
