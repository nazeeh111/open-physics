import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-! Projective group consequences of excluding the order-three and
order-four possibilities. A pair of signs labels the projective
logical action once an eigenbasis has been chosen. -/
namespace Q733.GateGroup

variable {G : Type*} [Group G]

theorem from_six (no_three : ∀ y : G, y^3 = 1 → y = 1)
    {x : G} (h : x^6 = 1) : x^2 = 1 := by
  apply no_three
  rw [← pow_mul]
  exact h

theorem exponent_two
    (possible : ∀ x : G, x = 1 ∨ x^2 = 1 ∨ x^3 = 1 ∨ x^4 = 1 ∨ x^6 = 1)
    (no_three : ∀ y : G, y^3 = 1 → y = 1)
    (no_four : ∀ y : G, y^4 = 1 → y^2 = 1)
    (x : G) : x^2 = 1 := by
  rcases possible x with h | h | h | h | h
  · simp [h]
  · exact h
  · simp [no_three x h]
  · exact no_four x h
  · exact from_six no_three h

theorem self_inverse (h : ∀ x : G, x^2 = 1) (x : G) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using h x)

theorem abelian (h : ∀ x : G, x^2 = 1) (x y : G) : x*y = y*x := by
  calc
    _ = (x*y)⁻¹ := (self_inverse h (x*y)).symm
    _ = y*x := by rw [mul_inv_rev, self_inverse h y, self_inverse h x]

theorem phase_one {A : Type*} [Monoid A] {x : A}
    (h : x^2 = 1) (d : x^3 = 1) : x = 1 := by
  rw [pow_succ,h,one_mul] at d
  exact d

abbrev Signs := Bool × Bool

theorem size [Fintype G] (label : G → Signs) (k : G)
    (fiber : ∀ x y, label x = label y → x = y ∨ x = k*y) :
    Fintype.card G ≤ 8 := by
  classical
  let back (s : Signs) : G :=
    if h : ∃ x, label x = s then Classical.choose h else 1
  have hb (x : G) : label (back (label x)) = label x := by
    have hx : ∃ y, label y = label x := ⟨x,rfl⟩
    simp only [back, dif_pos hx]
    exact Classical.choose_spec hx
  let f (x : G) : Signs × Bool := (label x, decide (x = back (label x)))
  let g (p : Signs × Bool) : G := if p.2 then back p.1 else k * back p.1
  have l : Function.LeftInverse g f := by
    intro x
    by_cases e : x = back (label x)
    · simpa only [g,f,decide_eq_true e,if_true] using e.symm
    · have a := (fiber x _ (hb x).symm).resolve_left e
      simpa only [g,f,decide_eq_false e,Bool.false_eq_true,if_false] using a.symm
  have b := Fintype.card_le_of_injective f l.injective
  simpa [Signs] using b

omit [Group G] in
theorem faithful_size [Fintype G] (label : G → Signs)
    (inj : Function.Injective label) : Fintype.card G ≤ 4 := by
  simpa [Signs] using Fintype.card_le_of_injective label inj

end Q733.GateGroup
