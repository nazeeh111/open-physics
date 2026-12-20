import Q733.FiveRead

/-! The last two exact weights on a five-qubit subsystem.
These are scalar implications from the trace identities and the
two-plane inequality. All normalizations use the paper's factors. -/

namespace Q733.LastPair
noncomputable section
set_option maxHeartbeats 1000000

theorem single_cross (q f b t c a₃ a₅ h s k : ℝ)
    (odd : f+a₃+a₅ = 4*(1+q)-4*h)
    (tri : a₃+2*h = 1+3*q-f-b+t+c)
    (full : a₃+k+c = 7+q+f+b+t-4*s)
    (spin : h ≤ s) : k ≤ 2*t-4*q+2*f+2*a₅+2*h := by
  linarith

theorem five_compare (f b a₃ a₄ a₅ b₃ b₄ b₅ m₃ m₄ m₅ h k : ℝ)
    (s : 1-f+b-a₃+a₄-a₅ = 8*h)
    (t : 1-f+b-b₃+b₄-b₅ = 8*k)
    (r : 1+f+b+m₃+m₄+m₅ = 0)
    (positive : 0 ≤ a₃+b₃+2*m₃) :
    2*a₅+2*b₅+4*f+8*h+8*k ≤ (a₄+b₄-2*m₄)+(a₅+b₅-2*m₅) := by
  linarith

lemma euclidean (x y a b l p : ℝ)
    (h : x^2+y^2 ≤ p^2) (g : a^2+b^2 ≤ l^2)
    (hl : 0 ≤ l) (hp : 0 ≤ p) : a*x+b*y ≤ l*p := by
  have e : (a*x+b*y)^2 + (a*y-b*x)^2 = (a^2+b^2)*(x^2+y^2) := by ring
  have f := mul_le_mul g h (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg l)
  apply le_of_sq_le_sq _ (mul_nonneg hl hp)
  nlinarith [sq_nonneg (a*y-b*x)]

theorem spectral (r m u v p h k d : ℝ)
    (hr' : r ≤ 1/2) (hm : m = (1-r)^2+r^2)
    (hp : 0 ≤ p) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (bessel : u^2+v^2 ≤ p^2)
    (identity : d = 4*((1+m)*p+h+k-2*(1-r)*u-2*r*v)) :
    r^2*p ≤ d ∧ p-u ≤ d := by
  have m0 : 0 ≤ m := by nlinarith [sq_nonneg (1-r),sq_nonneg r]
  have e : (2*(1-r)-1/4)^2+(2*r)^2 ≤ (1+m-1/4)^2 := by
    rw [hm]
    have z := mul_nonneg (sq_nonneg r) (mul_nonneg
      (sub_nonneg.mpr hr') (by linarith : 0 ≤ 3/2-r))
    linarith
  have g := euclidean u v (2*(1-r)-1/4) (2*r) (1+m-1/4) p bessel e
    (by linarith) hp
  constructor
  · -- Multiply the sharper squared comparison out without a square root.
    have eq : (1+m-r^2/4)^2-(2*(1-r))^2-(2*r)^2 =
        r^2*(3 - 7*r + 49*r^2/16) := by rw [hm]; ring
    have b₁ : 0 ≤ 3-7*r+49*r^2/16 := by
      nlinarith [sq_nonneg (r-1/2)]
    have b₂ : 0 ≤ 1+m-r^2/4 := by nlinarith
    have a := euclidean u v (2*(1-r)) (2*r) (1+m-r^2/4) p bessel
      (by linarith [mul_nonneg (sq_nonneg r) b₁]) b₂ hp
    linarith
  · linarith

theorem combined (u₄ u₅ d e m h h' k a b c f l : ℝ)
    (factor : d = (1+m)*u₄) (factor' : e = (1+m)*u₅)
    (u₀ : 0 ≤ u₄) (v₀ : 0 ≤ u₅) (hm : m ≤ 1)
    (odd : 0 ≤ f) (sa : 0 ≤ h) (sb : 0 ≤ k) (n : 0 ≤ a)
    (plane : l ≤ 2*f+a+b+h+h')
    (test : 9/10 < l+8*(2*d))
    (cs : b ≤ 3*c+24*d) (hh : h' ≤ 4*k)
    (last : 2*a+2*c+4*f+8*h+8*k ≤ d+e) :
    9/10 < 83*u₄+3*u₅ ∧ 1/100 < u₄+u₅ := by
  have q : d ≤ 2*u₄ := by linarith [mul_le_mul_of_nonneg_right hm u₀]
  have p : e ≤ 2*u₅ := by linarith [mul_le_mul_of_nonneg_right hm v₀]
  constructor <;> linarith

end
end Q733.LastPair
