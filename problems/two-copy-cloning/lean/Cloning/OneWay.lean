import Cloning.Short

/-!
# One-sided Bell rechecks

The scalar comparisons here apply after the analytic array estimates in
the paper. A nonnegative variable z parameterizes the first failure mass
as z^6. Its cube root is z^2. The second mass is kept in the conclusion.
-/

namespace Cloning.OneWay
noncomputable section

theorem parameters {s : ℝ} (hs : 5197/1000 < s) (hs' : s < 5198/1000) :
    1299/1000 < s/4 ∧ 2/s < 385/1000 ∧
    952/1000 < 4/(s-1) ∧ 4/(s-1) < 954/1000 := by
  have h : 0 < s-1 := by linarith only [hs]
  rw [div_lt_iff₀ (by linarith : 0 < s), lt_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · linarith only [hs]
  constructor
  · linarith only [hs]
  constructor
  · linarith only [hs']
  · linarith only [hs]

theorem cubic {s : ℝ} (hs : 1 < s) (hc : s^3-2*s^2-17*s+2 = 0) :
    s = 1 + 2/s + 4*(4/(s-1)) := by
  have h : s-1 ≠ 0 := by linarith
  have hz : s ≠ 0 := by linarith
  field_simp
  linarith only [hc]

/-- The two negative quadratic terms absorb a single mixed product. -/
theorem covered {d x y : ℝ} (hd : 1299/1000 < d) :
    x*y ≤ 2*d*(3/4)*x^2 + d*(1/5)*y^2/2 := by
  have h : 0 ≤ 3*x^2/2+y^2/10 := by positivity
  have hq : 0 ≤ (y-5000/1299*x)^2 := sq_nonneg _
  have hx' : 0 ≤ x^2 := sq_nonneg x
  have hxy := mul_le_mul_of_nonneg_right hd.le h
  nlinarith only [hq, hx', hxy]

/-- Check the last angle comparison at its rational worst case. -/
theorem margins :
    let a : ℝ := 2*(952/1000)-1/8
    let b : ℝ := 24*a/25-4*((385:ℝ)/1000)
    let K : ℝ := ((385:ℝ)/1000)^2/4*(1/(952/1000)+6/a+2/(25*b))
    1678/10000 < b ∧ K < 182/1000 ∧
    (954:ℝ)/1000+1/512 < 1299/1000*(4/5) ∧
    2/1000 < 1+952/1000-K-
       (2*((954:ℝ)/1000)+4/5)^2/(4*((1299:ℝ)/1000*(4/5)-1/512)) := by
  norm_num

theorem angle {B W C x y : ℝ}
    (h : C+24/25*W ≤ B) (hx : x^2 ≤ 6*C) (hy : y^2 ≤ 2*W/25) :
    (x+y)^2 ≤ 12*B := by
  have hw : 0 ≤ W := by nlinarith only [sq_nonneg y, hy]
  nlinarith only [h,hx,hy,hw,sq_nonneg (x-y)]

theorem pay {x y b : ℝ} (hb : 3*y^2 ≤ 16*b) :
    (13/5)*x*y - (3/25)*b ≤ 76*x^2 := by
  nlinarith only [hb, sq_nonneg (y - 520/9*x), sq_nonneg x]

theorem opposite {q b s l : ℝ} (hb : 0 ≤ b)
    (h : q ≤ 8*b+8*s+4*l) :
    q/4096-b/8-s/512 ≤ -(3/25)*b+l/1024 := by
  linarith only [hb,h]

def cost (z t : ℝ) : ℝ :=
  13/5*z^3+76*t^2+17*z^3/t+25*z^6/(1024*t^2)

/-- The choice of scale for positive first mass. -/
theorem atHalf {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) :
    cost z (z/2) ≤ 56*z^2 := by
  have he : cost z (z/2) = 13/5*z^3+19*z^2+34*z^2+100/1024*z^4 := by
    unfold cost
    field_simp
    ring
  rw [he]
  have h₃ : z^3 ≤ z^2 := by nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg z)]
  have h₄ : z^4 ≤ z^2 := by
    have h₂ : z^2 ≤ 1 := by nlinarith only [hu, hz, mul_le_mul_of_nonneg_left hu hz.le]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg z)]
  linarith only [h₃,h₄,sq_nonneg z]

/-- At zero error choose a small scale explicitly. -/
theorem atZero {u : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1/2 → u ≤ cost 0 t) :
    u ≤ 0 := by
  by_contra! hu
  have hc := h (1/2) (by norm_num) le_rfl
  norm_num [cost] at hc
  have hx := h (u/100) (by positivity) (by linarith only [hc])
  simp [cost] at hx
  nlinarith only [hu, hx, mul_le_mul_of_nonneg_left hc hu.le]

/-- Normalize by the total accepted mass. The hypothesis is the error
estimate before fixing its scale. -/
theorem finish {W L m z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1/2 → 4*(W-L)+m/4096 ≤ cost z t) :
    W-L+m/16384 ≤ 14*z^2 := by
  rcases lt_or_eq_of_le hz with hp | hp
  · have q := (h (z/2) (by positivity) (by linarith only [hu])).trans (atHalf hp hu)
    linarith only [q]
  · subst z
    linarith only [atZero h]

theorem zeroAndEquality {W L m : ℝ} (hm : 0 ≤ m)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1/2 → 4*(W-L)+m/4096 ≤ cost 0 t) :
    W ≤ L ∧ (W = L → m = 0) := by
  have hp := atZero h
  constructor
  · linarith only [hp,hm]
  · intro eq
    linarith only [hp,hm,eq]

end
end Cloning.OneWay
