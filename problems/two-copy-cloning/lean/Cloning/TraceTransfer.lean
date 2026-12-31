import Cloning.ReadoutDilation

/-!
# Scalar and Hilbert space estimates for the trace comparison

These lemmas certify the scalar squares, the three interpolation intervals,
the allocation across equal and unequal labels, and the last error estimates.
The paper supplies the spectral compression, the integration over layers,
the rounding construction and the connection to the cloning game.
-/

namespace Cloning.TraceTransfer
noncomputable section
open scoped RealInnerProductSpace

section Trace

/-- The error in the trial parameter of the resolvent. -/
theorem resolvent (V σ x z : ℝ) (hV : 0 < V) (hx : 0 ≤ x) :
    σ * (1-z)^2 + (σ*V)*x*z^2 - (σ*V)*x/(1+V*x) =
      σ * (1+V*x) * (z-1/(1+V*x))^2 := by
  have h : 0 < 1+V*x := by positivity
  field_simp
  ring

theorem scalarTrial (V σ x z : ℝ) (hV : 0 < V) (hs : 0 ≤ σ) (hx : 0 ≤ x) :
    (σ*V)*x/(1+V*x) ≤ σ * (1-z)^2 + (σ*V)*x*z^2 := by
  apply sub_nonneg.mp
  rw [resolvent V σ x z hV hx]
  positivity

/-- The lower and upper pieces of the scalar maximization agree at tangency. -/
theorem auxiliarySquare (u γ a y : ℝ) (hu : 0 < u) :
    γ^2*y^2/u - (2*γ*a*y - u*a^2) = (u*a-γ*y)^2/u := by
  field_simp
  ring

theorem upperBranch (u γ a y : ℝ) (hu : 0 ≤ u) (ha : a ≤ 1)
    (hy : u ≤ γ*y) : 2*γ*a*y - u*a^2 ≤ 2*γ*y-u := by
  have h1 := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hy)
  have h2 := mul_nonneg hu (sq_nonneg (1-a))
  linarith only [h1,h2]

theorem capSquare (u γ p : ℝ) (h : 0 < u+p) :
    γ^2/(u+p) - u - (2*γ-2*u-p) = (u+p-γ)^2/(u+p) := by
  field_simp
  ring

theorem maxSquare (γ a b k : ℝ) (hb : 0 < b) (hk : 0 ≤ k) :
    (γ-a)^2/b - (γ^2*k/(1+b*k)-a^2*k) =
      (γ-a*(1+b*k))^2/(b*(1+b*k)) := by
  have hp : 0 < 1+b*k := by positivity
  field_simp
  ring

theorem maxBound (γ a b k : ℝ) (hb : 0 < b) (hk : 0 ≤ k) :
    γ^2*k/(1+b*k)-a^2*k ≤ (γ-a)^2/b := by
  apply sub_nonneg.mp
  rw [maxSquare γ a b k hb hk]
  positivity

theorem affineSupport (z b e t : ℝ) (ht : 0 < t) :
    (b^2+e^2/t)*(z^2+t)-(b*z+e)^2 = (b*t-e*z)^2/t := by
  field_simp
  ring

theorem derivativeNumerator (V y : ℝ) (hV : 0 ≤ V) (h : V ≤ 2) :
    -(1+V*y^2)^2 ≤ 1-2*V*y-V*y^2 := by
  linarith only [h, mul_nonneg hV (sq_nonneg (1-y)), sq_nonneg (V*y^2)]

theorem chord (u γ ν V y : ℝ) (h : 2*γ-2*u = ν/(1+V)) (hV : 0 < V) :
    ν*y^2/(1+V*y^2) - (2*γ*y-u-u*y^2) =
      (1-y)*(2*γ-(1+y)*(u+ν/((1+V)*(1+V*y^2)))) := by
  have hp : 0 < 1+V*y^2 := by positivity
  have hq : 0 < 1+V := by positivity
  have hn : ν = (2*γ-2*u)*(1+V) := (eq_div_iff hq.ne').mp h |>.symm
  rw [hn]
  field_simp
  ring

theorem normalization (s : ℝ) (hs : 5 < s) (c : s^3-2*s^2-17*s+2=0) :
    4*(4/(s-1))=s-1-2/s := by
  have h1 : 0 < s := by linarith
  have h2 : 0 < s-1 := by linarith
  field_simp
  linarith only [c]

/-- Lower polynomial used for the large values of the trial parameter. -/
def lower (b e z : ℝ) : ℝ :=
  (64546/100000-211/1000) *
      (10045/10000*z^2*(1-z)^2+64546/100000*z^2-
       (975/1000)*(211/1000)/(158712/100000)) -
     ((95306/100000-b)*z-e)^2

theorem interval1 (z : ℝ) (hz : (1 / 2) ≤ z) (ht : z ≤ (3 / 4)) :
    8/100000 ≤ lower (19 / 50) (451 / 5000) z := by
  have ha := sub_nonneg.mpr hz
  have hb := sub_nonneg.mpr ht
  have h : lower (19 / 50) (451 / 5000) z - 8/100000 =
      (129176743731 / 206656250000) * ((3 / 4)-z)^4 +
      (312385980609 / 51664062500) * (z-(1 / 2))^1 * ((3 / 4)-z)^3 +
      (4186902555933 / 413312500000) * (z-(1 / 2))^2 * ((3 / 4)-z)^2 +
      (954977763549 / 206656250000) * (z-(1 / 2))^3 * ((3 / 4)-z)^1 +
      (230661011511 / 661300000000) * (z-(1 / 2))^4 := by
    unfold lower
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem interval2 (z : ℝ) (hz : (3 / 4) ≤ z) (ht : z ≤ (9 / 10)) :
    8/100000 ≤ lower (4203 / 10000) (621 / 10000) z := by
  have ha := sub_nonneg.mpr hz
  have hb := sub_nonneg.mpr ht
  have h : lower (4203 / 10000) (621 / 10000) z - 8/100000 =
      (474233249479 / 85704480000) * ((9 / 10)-z)^4 +
      (2139884132749 / 133913250000) * (z-(3 / 4))^1 * ((9 / 10)-z)^3 +
      (5429212612781 / 446377500000) * (z-(3 / 4))^2 * ((9 / 10)-z)^2 +
      (59826473276 / 41847890625) * (z-(3 / 4))^3 * ((9 / 10)-z)^1 +
      (500434286491 / 3347831250000) * (z-(3 / 4))^4 := by
    unfold lower
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem interval3 (z : ℝ) (hz : (9 / 10) ≤ z) (ht : z ≤ 1) :
    8/100000 ≤ lower (4203 / 10000) (621 / 10000) z := by
  have ha := sub_nonneg.mpr hz
  have hb := sub_nonneg.mpr ht
  have h : lower (4203 / 10000) (621 / 10000) z - 8/100000 =
      (500434286491 / 661300000000) * (1-z)^4 +
      (7274166761 / 33065000000) * (z-(9 / 10))^1 * (1-z)^3 +
      (262105515263 / 16532500000) * (z-(9 / 10))^2 * (1-z)^2 +
      (13575674467 / 330650000) * (z-(9 / 10))^3 * (1-z)^1 +
      (8300389329 / 330650000) * (z-(9 / 10))^4 := by
    unfold lower
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem largeRange (z : ℝ) (hz : 1/2 ≤ z) (ht : z ≤ 1) :
    (z ≤ 3/4 ∧ 8/100000 ≤ lower (19/50) (451/5000) z) ∨
    (3/4 ≤ z ∧ 8/100000 ≤ lower (4203/10000) (621/10000) z) := by
  rcases le_total z (3/4) with h|h
  · exact Or.inl ⟨h,interval1 z hz h⟩
  right
  refine ⟨h,?_⟩
  rcases le_total z (9/10) with g|g
  · exact interval2 z h g
  exact interval3 z g ht

theorem supportConstants :
    (19/50:ℝ)^2 + (451/5000)^2 * (158713/100000) / (211/1000)
      < (975/1000)*(211/1000) ∧
    (4203/10000:ℝ)^2 + (621/10000)^2 * (158713/100000) / (211/1000)
      < (975/1000)*(211/1000) := by norm_num

/-- The perspective of the square gives a global supporting line. -/
theorem perspective (γ u x y k j : ℝ) (hk : 0 < k) (hj : 0 < j) :
    (2*γ*y-u*y^2-y^2/j) + (y/j)^2*(k-j) +
      2*(γ-(u+1/j)*y)*(x-y) - (2*γ*x-u*x^2-x^2/k) =
      u*(x-y)^2 + (j*x-k*y)^2/(k*j^2) := by
  field_simp
  ring

/-- Nonnegativity of the scalar shortfall at the base of a tangent. -/
theorem bracketPositive (u γ ν V y : ℝ) (hy' : y ≤ 1)
    (hV : 0 < V) (hn : 0 ≤ ν) (h : ν/(1+V) ≤ u)
    (margin : ν/(1+V)^2 ≤ γ-u) :
    0 ≤ 2*γ-(1+y)*(u+ν/((1+V)*(1+V*y^2))) := by
  have hp : 0 < 1+V*y^2 := by positivity
  have hq : 0 < 1+V := by positivity
  have hi : 0 ≤ 2-2*V*y+V*(1+V)*y^2 := by
    linarith only [sq_nonneg (1-V*y),mul_nonneg hV.le (sq_nonneg y),zero_le_one (α := ℝ)]
  have hr : (1+y)/(1+V*y^2) ≤ 2/(1+V)+(1-y) := by
    rw [show 2/(1+V)+(1-y) = (2+(1-y)*(1+V))/(1+V) by field_simp,
        div_le_div_iff₀ hp hq]
    linarith only [mul_nonneg (sub_nonneg.mpr hy') hi]
  have hc := mul_le_mul_of_nonneg_left hr (show 0 ≤ ν/(1+V) by positivity)
  have hu := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy')
  have step : (1+y)*(ν/((1+V)*(1+V*y^2))) =
      ν/(1+V)*((1+y)/(1+V*y^2)) := by
    rw [div_mul_div_comm, ← mul_div_assoc, mul_comm (1+y) ν]
  have step' : ν/(1+V)*(2/(1+V)) = 2*(ν/(1+V)^2) := by
    rw [div_mul_div_comm, ← mul_div_assoc, mul_comm ν (2:ℝ), pow_two]
  rw [mul_add, step]
  rw [mul_add (ν/(1+V)), step'] at hc
  linarith only [margin,hu,hc]

theorem boundedQuadratic (u γ ν V x y : ℝ) (hu : 0 < u) (hg : 0 < γ) (hV : 0 < V)
    (hn : 0 ≤ ν) (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (cap : 2*γ-2*u = ν/(1+V)) (h : ν/(1+V) ≤ u)
    (margin : ν/(1+V)^2 ≤ γ-u)
    (small : γ^2/u-u ≤ ν/(1+V*(u/γ)^2)) :
    2*γ*x*y-u*x^2-u*y^2 ≤ ν*y^2/(1+V*y^2) := by
  rcases le_total u (γ*y) with H|H
  · have a := upperBranch u γ x y hu.le hx H
    have b := bracketPositive u γ ν V y hy' hV hn h margin
    have c := mul_nonneg (sub_nonneg.mpr hy') b
    linarith only [a, c, chord u γ ν V y cap hV]
  have yb : y ≤ u/γ := by rw [le_div_iff₀ hg]; linarith only [H]
  have d1 : 0 < 1+V*y^2 := by positivity
  have d2 : 0 < 1+V*(u/γ)^2 := by positivity
  have h1 : ν/(1+V*(u/γ)^2) ≤ ν/(1+V*y^2) := by
    rw [div_le_div_iff₀ d2 d1]
    have a := pow_le_pow_left₀ hy yb 2
    linarith only [mul_le_mul_of_nonneg_left a (mul_nonneg hn hV.le)]
  have h2 : 2*γ*x*y-u*x^2 ≤ γ^2*y^2/u := by
    rw [← sub_nonneg, auxiliarySquare u γ x y hu]
    positivity
  have h3 := mul_le_mul_of_nonneg_right (small.trans h1) (sq_nonneg y)
  rw [sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div] at h3
  linarith only [h2, h3]

/-- The small parameter argument, with the tangent point chosen in the proof. -/
theorem smallParameter (x γ b j k rate R : ℝ)
    (hx : x ≤ 1) (hg : 0 ≤ γ) (hb : 0 < b) (hj : 0 < j) (hjk : j ≤ k)
    (slope : (γ/(1+b*j))^2 ≤ rate)
    (base : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 2*γ*y-b*y^2-y^2/j ≤ R) :
    2*γ*x-b*x^2-x^2/k ≤ R+rate*(k-j) := by
  have hk := hj.trans_le hjk
  have hp : 0 < b+1/j := by positivity
  let y := min 1 (γ/(b+1/j))
  have hy : 0 ≤ y := le_min zero_le_one (div_nonneg hg hp.le)
  have hy' : y ≤ 1 := min_le_left _ _
  have upper : y ≤ γ/(b+1/j) := min_le_right _ _
  have stat : 0 ≤ γ-(b+1/j)*y := by
    have h := (le_div_iff₀ hp).mp upper
    linarith only [h]
  have sign : (γ-(b+1/j)*y)*(x-y) ≤ 0 := by
    by_cases h : 1 ≤ γ/(b+1/j)
    · rw [show y=1 from min_eq_left h] at stat ⊢
      exact mul_nonpos_of_nonneg_of_nonpos stat (sub_nonpos.mpr hx)
    have ey : y=γ/(b+1/j) := min_eq_right (le_of_not_ge h)
    have ez : γ-(b+1/j)*y=0 := by
      rw [ey, mul_div_cancel₀ _ hp.ne',sub_self]
    rw [ez, zero_mul]
  have a : y/j ≤ γ/(1+b*j) := by
    calc
      _ ≤ (γ/(b+1/j))/j := div_le_div_of_nonneg_right upper hj.le
      _ = _ := by
        have he : 1+b*j=(b+1/j)*j := by
          rw [add_mul, one_div_mul_cancel hj.ne', add_comm]
        rw [he, div_eq_iff hj.ne', div_mul_eq_mul_div]
        exact (div_eq_div_iff hp.ne' (mul_pos hp hj).ne').mpr (by ring)
  have b1 := (pow_le_pow_left₀ (div_nonneg hy hj.le) a 2).trans slope
  have b2 := mul_le_mul_of_nonneg_right b1 (sub_nonneg.mpr hjk)
  have b3 := perspective γ b x y k j hk hj
  have b4 : 0 ≤ b*(x-y)^2+(j*x-k*y)^2/(k*j^2) := by positivity
  linarith only [b3,b4,base y hy hy',b2,sign]

theorem unboundedSquare (u γ b x y k : ℝ) (hb : 0 < b) (hk : 0 < k) :
    x^2*(γ^2*k/(1+b*k)-u) - (2*γ*x*y-u*x^2-b*y^2-y^2/k) =
    ((1+b*k)*y-γ*k*x)^2/(k*(1+b*k)) := by
  have ha : 0 < 1+b*k := by positivity
  field_simp
  ring

theorem largeParameter (u γ a b x y k R : ℝ) (hk : 0 < k) (hb : 0 < b)
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (trial : (γ-a)^2/b-u ≤ R) (nonneg : 0 ≤ R + a^2*k) :
    2*γ*x*y-u*x^2-b*y^2-y^2/k ≤ R+a^2*k := by
  have h : γ^2*k/(1+b*k)-u ≤ R+a^2*k := by
    linarith only [maxBound γ a b k hb hk.le,trial]
  have hs : x^2 ≤ 1 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right hs nonneg
  have h3 : 0 ≤ ((1+b*k)*y-γ*k*x)^2/(k*(1+b*k)) := by positivity
  linarith only [h1,h2,h3,unboundedSquare u γ b x y k hb hk]

end Trace

section Transfer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem splitPair (x y : E) :
    ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  linarith only [norm_add_sq_real x y, norm_sub_sq_real x y, sq_nonneg ‖x-y‖]

theorem twoCosts (x y : E) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ‖x+y‖^2 ≤ (1/a+1/b)*(a*‖x‖^2+b*‖y‖^2) := by
  have h := sq_nonneg ‖a • x-b • y‖
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, real_inner_smul_left,
      real_inner_smul_right] at h
  rw [norm_add_sq_real]
  field_simp
  rw [le_div_iff₀ (mul_pos ha hb)]
  linarith only [h]

theorem separated (x y : E) (γ α β : ℝ) (ha : 0 < α) (hb : 0 < β)
    (hg : 0 ≤ γ) (bal : γ/(2*α)+γ/β=1) :
    γ/2*‖x+y‖^2 ≤ α*‖x‖^2 + β/2*‖y‖^2 := by
  have h := mul_le_mul_of_nonneg_left (twoCosts x y α (β/2) ha (by positivity))
    (show 0 ≤ γ/2 by positivity)
  have eq : γ/2*(1/α+1/(β/2)) = 1 := by
    calc
      _ = γ/(2*α)+γ/β := by ring
      _ = 1 := bal
  rw [← mul_assoc (γ/2) (1/α+1/(β/2)), eq, one_mul] at h
  exact h

theorem matchingPrice (v b c : ℝ) (hv : 0 ≤ v) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (1+v*c)/(1+v*b) ≤ 1/(1+v*b)+v*c := by
  have hp : 0 < 1+v*b := by positivity
  field_simp
  rw [div_le_div_iff_of_pos_right hp]
  linarith only [show 0 ≤ v^2*b*c by positivity]

theorem pay (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*x*y ≤ a/b*x^2 + b/a*y^2 := by
  field_simp
  rw [le_div_iff₀ (mul_pos hb ha)]
  linarith only [sq_nonneg (a*x-b*y)]

theorem matchLabels (v b c x y : ℝ) (hv : 0 ≤ v) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2*x*y ≤ (1/(1+v*b)+v*c)*x^2 + (1/(1+v*c)+v*b)*y^2 := by
  exact (pay (1+v*c) (1+v*b) x y (by positivity) (by positivity)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (matchingPrice v b c hv hb hc) (sq_nonneg _))
                (mul_le_mul_of_nonneg_right (matchingPrice v c b hv hc hb) (sq_nonneg _)))

theorem reversePair (x y : E) :
    2*⟪x,y⟫ ≤ ‖x‖^2+‖y‖^2 := by
  linarith only [norm_sub_sq_real x y, sq_nonneg ‖x-y‖]

theorem perturbation (t d : ℝ) :
    (8/5)*(2*t*d+d^2) ≤ t^2/600 + 1538*d^2 := by
  linarith only [sq_nonneg (t-960*d), sq_nonneg d]

end Transfer

section Rounding

theorem productError (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  linarith only [sq_nonneg (x-y)]

theorem totalLoss (e e₁ e₂ C δ h : ℝ)
    (hh : 0 < h) (hh' : h ≤ 1) (hC : 2 ≤ C) (hd : 0 ≤ δ)
    (p : e ≤ 18*C*δ)
    (q : e₁ ≤ 56*C^2*δ/h)
    (r : e₂ ≤ 141*C^3*δ/h^2) :
    2*(e+e₁+e₂)+20*h^2+9*C*δ/h ≤ 440*C^3*δ/h^2+20*h^2 := by
  have hc : 1 ≤ C := by linarith
  have hc' : 0 ≤ C := by linarith
  have le : h ≤ C := hh'.trans hc
  have a : C*δ ≤ C^3*δ/h^2 := by
    rw [le_div_iff₀ (by positivity : 0 < h^2)]
    have h2 := pow_le_pow_left₀ hh.le le 2
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ C*δ by positivity)]
  have b : C^2*δ/h ≤ C^3*δ/h^2 := by
    rw [div_le_div_iff₀ hh (by positivity : 0 < h^2)]
    linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ C^2*δ*h by positivity)]
  have c : C*δ/h ≤ C^2*δ/h := by
    apply div_le_div_of_nonneg_right _ hh.le
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ C*δ by positivity)]
  have hp : 0 ≤ C^3*δ/h^2 := by positivity
  rw [show 56*C^2*δ/h = 56*(C^2*δ/h) by ring] at q
  rw [show 141*C^3*δ/h^2 = 141*(C^3*δ/h^2) by ring] at r
  rw [show 9*C*δ/h = 9*(C*δ/h) by ring,
      show 440*C^3*δ/h^2 = 440*(C^3*δ/h^2) by ring]
  linarith only [p,q,r,a,b,c,hp]

theorem balanceLoss (C δ h : ℝ) (hh : 0 < h) (eq : h^4 = 22*C^3*δ) :
    440*C^3*δ/h^2+20*h^2 = 40*h^2 := by
  field_simp
  linarith only [eq]

theorem distance (e h q : ℝ) (hq : 0 ≤ q)
    (loss : e^2 ≤ 40*h^2) (rel : h^4 = 22*q^4) : e ≤ 14*q := by
  by_contra! hn
  have h1 : 196*q^2 < 40*h^2 := by
    linarith only [loss,mul_pos (sub_pos.mpr hn) (show 0 < e+14*q by linarith)]
  have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : (2:ℕ) ≠ 0)
  nlinarith only [h2, rel, show 0 ≤ q^4 by positivity]

end Rounding

end
end Cloning.TraceTransfer
