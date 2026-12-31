import Q733.LocalSpans

/-!
The determinant contradiction for a plane and algebraic steps in the
classification of collisions of product states. The passage from physical
operators to a matrix with duplicated inertia, the limiting argument and
the finite rank calculations are separate mathematical inputs.
-/
namespace Q733.BorderRank

noncomputable section
open Finset
set_option maxHeartbeats 1600000

/-- Two identical inertia lists cannot have three signs of each kind. -/
theorem doubled_inertia (p n : ℕ) (full : p+n=3)
    (pos : 2*p ≤ 3) (neg : 2*n ≤ 3) : False := by omega

/-- Vanishing on four real points of a line suffices for a cubic. -/
theorem cubic_line (a b c d : ℂ)
    (f₀ : a=0) (f₁ : a+b+c+d=0) (fm : a-b+c-d=0)
    (f₂ : a+2*b+4*c+8*d=0) (t : ℂ) :
    a+t*b+t^2*c+t^3*d=0 := by
  have hc : c = 0 := by linear_combination (f₁+fm)/2 - f₀
  have hd : d = 0 := by linear_combination (f₂-f₀-f₁+fm-4*hc)/6
  have hb : b = 0 := by linear_combination f₁ - f₀ - hc - hd
  simp [f₀,hb,hc,hd]

/-- The three diagonal entries coming from differences of coordinates. -/
def weights (x y : ℂ) : Fin 3 → ℂ :=
  fun i => if i = 0 then x-y else if i = 1 then x else y

def three (g : Fin 3 → Fin 3 → ℂ) : ℂ :=
  g 0 0*(g 1 1*g 2 2-g 1 2*g 2 1) -
  g 0 1*(g 1 0*g 2 2-g 1 2*g 2 0) +
  g 0 2*(g 1 0*g 2 1-g 1 1*g 2 0)

def weighted (g : Fin 3 → Fin 3 → ℂ) (x y u v : ℂ) : Fin 3 → Fin 3 → ℂ :=
  fun i j => weights x y i * g i j * weights u v j

theorem three_scaled (g : Fin 3 → Fin 3 → ℂ) (x y u v : ℂ) :
    three (weighted g x y u v) = three g * (x-y)*x*y*(u-v)*u*v := by
  have hn : (2 : Fin 3) ≠ 1 := by decide
  have hz : (2 : Fin 3) ≠ 0 := by decide
  simp [three, weighted, weights, hn, hz]
  ring

private theorem affine_nonzero (a b t : ℂ) (ok : a ≠ 0 ∨ b ≠ 0)
    (outside : t ≠ -b/a) : a*t+b ≠ 0 := by
  intro h
  by_cases ha : a=0
  · rw [ha, zero_mul, zero_add] at h
    exact (ok.resolve_left (not_ne_iff.mpr ha)) h
  apply outside
  apply (eq_div_iff ha).mpr
  linear_combination h

/-- A nonsingular bilinear form vanishes somewhere away from the six
lines cut out by the three coordinate differences on each side. -/
theorem avoid_lines (a b c d : ℂ) (ok : a*d-b*c ≠ 0) :
    ∃ x y u v : ℂ, (a*x+b*y)*u+(c*x+d*y)*v=0 ∧
      (x-y)*x*y*(u-v)*u*v ≠ 0 := by
  classical
  letI : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨t, ht⟩ := Infinite.exists_not_mem_finset
    ({0,1,-b/a,-d/c,-(b+d)/(a+c)} : Finset ℂ)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  obtain ⟨t₀,t₁,ta,tc,ts⟩ := ht
  have h₁ : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact ok (by simp [h.1,h.2])
  have h₂ : c ≠ 0 ∨ d ≠ 0 := by
    by_contra! h
    exact ok (by simp [h.1,h.2])
  have h₃ : a+c ≠ 0 ∨ b+d ≠ 0 := by
    by_contra! h
    apply ok
    linear_combination a*h.2 - b*h.1
  have ha := affine_nonzero a b t h₁ ta
  have hc := affine_nonzero c d t h₂ tc
  have hs := affine_nonzero (a+c) (b+d) t h₃ ts
  refine ⟨t,1,c*t+d,-(a*t+b),by ring,?_⟩
  have hdiff : c*t+d- -(a*t+b) ≠ 0 := by
    intro e
    exact hs (by linear_combination e)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr t₁) t₀) one_ne_zero)
    hdiff) hc) (neg_ne_zero.mpr ha)

/-- The complexified zero implication from the inertia test is impossible. -/
theorem determinant_obstruction (g : Fin 3 → Fin 3 → ℂ)
    (a b c d : ℂ) (hg : three g ≠ 0) (hq : a*d-b*c ≠ 0)
    (vanish : ∀ x y u v : ℂ, (a*x+b*y)*u+(c*x+d*y)*v=0 →
      three (weighted g x y u v) = 0) : False := by
  obtain ⟨x,y,u,v,hq₀,hprod⟩ := avoid_lines a b c d hq
  have h := vanish x y u v hq₀
  rw [three_scaled] at h
  exact (mul_ne_zero hg hprod) (by linear_combination h)

/-- The three relations produce the three differences, even without
orthogonality among the three error vectors. -/
theorem pair_relations (a b c x y z : ℂ) :
    x*(a+b)+y*(-a+c)+z*(-b-c) = (x-y)*a+(x-z)*b+(y-z)*c := by ring

/-- Two local slopes and their difference from proportionality. -/
theorem quadratic_residual (a b t w z : ℂ) :
    (t*a+w)*(t*b+z)-t*a*b =
      (t^2-t)*a*b + t*(a*z+b*w)+w*z := by ring

theorem cubic_residual (a b c t : ℂ) :
    (t*a)*(t*b)*(t*c) - t*(a*b*c) = (t^2-t)*(t+1)*a*b*c := by ring

theorem shear_removes_singles (n : ℂ) (live : n-1 ≠ 0)
    (b total : ℂ) :
    b + ((total-n*(total/(n-1))) - (b-total/(n-1))) = 0 := by
  have h : total/(n-1) * (n-1) = total := div_mul_cancel₀ _ live
  linear_combination -h

/-- In the exceptional six-bit configuration, the three pair flips
give an invertible system. -/
theorem exceptional (a b c x y z : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h₁ : a*x+c*z=0) (h₂ : b*x+c*y=0) (h₃ : a*y+b*z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  have hx : 2*a*b*x=0 := by linear_combination b*h₁+a*h₂-c*h₃
  have e := (mul_eq_zero.mp hx).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
  rw [e, mul_zero, zero_add] at h₁ h₂
  exact ⟨e, (mul_eq_zero.mp h₂).resolve_left hc, (mul_eq_zero.mp h₁).resolve_left hc⟩

/-- Three parallel leaves cannot carry a nonzero symmetric array
with zero diagonal and all row sums zero. -/
theorem three_leaves (x y z : ℂ) (r : x+y=0) (s : y+z=0)
    (t : z+x=0) : x=0 ∧ y=0 ∧ z=0 := by
  exact ⟨by linear_combination (r+t-s)/2, by linear_combination (r+s-t)/2,
    by linear_combination (s+t-r)/2⟩

theorem distinct_lines (x y z : ℂ) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    x*y^2-y*x^2+z*x^2-x*z^2+y*z^2-z*y^2 ≠ 0 := by
  have e := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr a) (sub_ne_zero.mpr b))
    (sub_ne_zero.mpr c)
  intro h
  apply e
  linear_combination -h

theorem weighted_layers (m : ℕ) (h : m=3 ∨ m=4) :
    ((2 : ℤ) + 5 - 2*m)^2 = 1 := by
  rcases h with h|h <;> subst m <;> norm_num

end
end Q733.BorderRank
