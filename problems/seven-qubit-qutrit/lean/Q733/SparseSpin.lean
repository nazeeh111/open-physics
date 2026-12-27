import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Algebra for the two virtual qubits inside a four-dimensional
stabilizer subspace. No assumption of real amplitudes is made. -/
namespace Q733.SparseSpin
noncomputable section
set_option maxHeartbeats 1000000

def spin (a b c d : ℂ) := a*d - b*c - c*b + d*a

theorem spin_product (a b c d : ℂ) (h : spin a b c d = 0) :
    ∃ x y s t : ℂ, a=x*s ∧ b=x*t ∧ c=y*s ∧ d=y*t := by
  unfold spin at h
  have e : a*d=b*c := by linear_combination h/2
  by_cases ha : a=0
  · have z : b*c=0 := by rw [← e, ha, zero_mul]
    rcases mul_eq_zero.mp z with hb|hc
    · exact ⟨0,1,c,d,by simp [ha],by simp [hb],by simp,by simp⟩
    · exact ⟨b,d,0,1,by simp [ha],by simp,by simp [hc],by simp⟩
  · refine ⟨1,c/a,a,b,by simp,by simp,(div_mul_cancel₀ c ha).symm,?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    linear_combination e

theorem product_spin (x y s t : ℂ) :
    spin (x*s) (x*t) (y*s) (y*t)=0 := by
  unfold spin
  ring

/-- Tensor product of two arbitrary bilinear quadratic forms on a product word. -/
def localForm (A B C D x y : ℂ) := x*(A*x+B*y)+y*(C*x+D*y)

def both (A B C D E F G H a b c d : ℂ) :=
  a*(A*(E*a+F*b)+B*(E*c+F*d)) +
  b*(A*(G*a+H*b)+B*(G*c+H*d)) +
  c*(C*(E*a+F*b)+D*(E*c+F*d)) +
  d*(C*(G*a+H*b)+D*(G*c+H*d))

theorem tensor (A B C D E F G H x y s t : ℂ) :
    both A B C D E F G H (x*s) (x*t) (y*s) (y*t) =
      localForm A B C D x y * localForm E F G H s t := by
  unfold both localForm
  ring

theorem three_factors (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : x^2 ≠ y^2) (hp : x^2 ≠ -y^2) :
    localForm 1 0 0 (-1) x y ≠ 0 ∧ localForm 0 (-1) (-1) 0 x y ≠ 0 ∧
    localForm 1 0 0 1 x y ≠ 0 := by
  unfold localForm
  refine ⟨?_,?_,?_⟩
  · intro e
    apply hm
    linear_combination e
  · intro e
    apply mul_ne_zero hx hy
    linear_combination -e/2
  · intro e
    apply hp
    linear_combination e

theorem equator (z : ℂ) (hx : z^2 ≠ 1) (hy : z^2 ≠ -1) :
    z^4 ≠ 1 := by
  intro h
  have p : (z^2-1)*(z^2+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp p with e|e
  · exact hx (sub_eq_zero.mp e)
  · exact hy (eq_neg_of_add_eq_zero_left e)

theorem local_factors (z : ℂ) (h : z^4 ≠ 1) :
    1-z ≠ 0 ∧ 1+z ≠ 0 ∧ 1-z^2 ≠ 0 ∧ 1+z^2 ≠ 0 := by
  have p : (1-z)*(1+z)*(1+z^2) ≠ 0 := by
    intro e
    apply h
    linear_combination -e
  have q := left_ne_zero_of_mul p
  exact ⟨left_ne_zero_of_mul q, right_ne_zero_of_mul q,
    by rw [show 1-z^2 = (1-z)*(1+z) by ring]; exact q, right_ne_zero_of_mul p⟩

/-- For a physical single acting on both factors, the mixed term in the
rotated quadratic is nonzero when the two endpoint quadratics vanish. -/
theorem rotated (p r s t u : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (hp : p=0) (hr : r=0) :
    s^2*p + 2*s*t*u + t^2*r ≠ 0 := by
  rw [hp, hr, mul_zero, mul_zero, zero_add, add_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) ht) hu

/-- Equal and opposite phases on the two eigenspaces of a local axis. -/
theorem make_zero (x y r : ℂ) (hr : r ≠ 0) (h : r^4*x= -y) :
    r^2*x + (r⁻¹)^2*y = 0 := by
  have p : y= -(r^4*x) := by linear_combination h
  rw [p, inv_pow, mul_neg, show r^4*x = r^2*(r^2*x) by ring,
      inv_mul_cancel_left₀ (pow_ne_zero 2 hr)]
  ring

end
end Q733.SparseSpin
