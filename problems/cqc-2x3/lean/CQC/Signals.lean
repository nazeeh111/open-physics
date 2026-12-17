import CQC.Radial

/-! Scalar estimates in the proof of the small-signal theorem. The operator
inequality, its rational Gram identity, the analytic bounds on individual
words and the finite expansion remain separate inputs. -/

noncomputable section
namespace CQC.Signals

/-- Combining two mixed pieces of an ordered word. -/
theorem cut (w s d n : ℝ) :
    (w + (d-2)*s) * (w + (n-d-2)*s) ≤ (w + (n-4)*s/2)^2 := by
  linarith only [sq_nonneg ((d-n/2)*s)]

/-- A cyclic rotation pays for one commutator on either side. -/
theorem rotate (w s n : ℝ) :
    (w+(n-4)*s/2)^2 + s*(2*w+(n-3)*s) = (w+(n-2)*s/2)^2 := by
  ring

theorem sixth_single (a x : ℝ) :
    288*x^2 ≤ 544*x^2+256*x*a+64*a^2 := by
  linarith only [sq_nonneg (a+2*x)]

/-- The remaining sixth-order quadratic after completing both squares. -/
theorem sixth_pair {x z t : ℝ} (hx : x^2 ≤ t^2) (hz : z^2 ≤ t^2) (u v : ℝ) :
    -(480*t^2)*(u^2+v^2) ≤
      (288*x^2+64*z^2)*u^2+(288*z^2+64*x^2)*v^2+832*(x^2+z^2)*u*v := by
  have hh : 0 ≤ x^2+z^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg u),
    mul_le_mul_of_nonneg_right hx (sq_nonneg v),
    mul_le_mul_of_nonneg_right hz (sq_nonneg u),
    mul_le_mul_of_nonneg_right hz (sq_nonneg v),
    mul_nonneg hh (sq_nonneg (u+v))]

theorem cubic {c s y : ℝ} (hc : 18*c^2 ≤ s^2*y^2) :
    c ≤ s^2/9+y^2/8 := by
  by_contra! h
  have hpos : 0 ≤ s^2/9+y^2/8 := by positivity
  have he : (s^2/9+y^2/8)^2 < c^2 := by
    have hp := mul_pos (sub_pos.mpr h) (show 0 < c+(s^2/9+y^2/8) by linarith)
    linarith only [hp]
  linarith only [hc,he,sq_nonneg (s^2/9-y^2/8)]

/-- The majorant at degree 14, multiplied by the geometric-series factor. -/
theorem tail :
    (120*2^14*(1/10 : ℝ)^10*(1+(6/10)^2)) /
      (1-2/10*(17/15)*(13/12)^2) ≤ 365/10^6 := by
  norm_num

def spectralFloor : ℝ :=
  (1-1733/10000)*((1-2/10)/(1-1/10))^2

def polynomial (l w s y : ℝ) : ℝ :=
  (3610*l^2+11305*w^2+14373*s^2+37092*y^2+
    18826*l*w+3884*l*s+4657*w*s)/10^6

def total (l w s y : ℝ) : ℝ := l^2+w^2+s^2+y^2

/-- A weighted sum of squares checks the full rounded quadratic form. -/
theorem closing_form (l w s y : ℝ) :
    polynomial l w s y + 465/10^6 * total l w s y ≤
      (l^2+w^2)/54 + (spectralFloor/4-8/600-1/9)*s^2 + y^2/24 := by
  unfold polynomial total spectralFloor
  linarith only [sq_nonneg l,sq_nonneg w,sq_nonneg s,sq_nonneg y,
    sq_nonneg (200*l-135*w),sq_nonneg (31*l-135*s),sq_nonneg (31*w-200*s)]

/-- The gap in nats from the trace estimate and its separate bounds.
Here l,w,s,y are square roots of the four nonnegative costs. -/
theorem gap {g p i j c f h l w s y : ℝ}
    (hTrace : (p+y^2)/6+spectralFloor*s^2/4-c-f-h ≤ g)
    (hJordan : (l^2+w^2)/9 ≤ p+6*i+2*j)
    (hi : i ≤ s^2/100) (hj : j ≤ s^2/100)
    (hc : 18*c^2 ≤ s^2*y^2)
    (hf : f ≤ polynomial l w s y)
    (hh : h ≤ 365/10^6 * total l w s y) :
    total l w s y / 10000 ≤ g := by
  linarith only [hTrace,hJordan,hi,hj,cubic hc,hf,hh,closing_form l w s y]

theorem bits {g l w s y : ℝ} (hg : total l w s y / 10000 ≤ g) :
    total l w s y / (10000 * Real.log 2) ≤ g / Real.log 2 := by
  rw [← div_div]
  exact div_le_div_of_nonneg_right hg (Real.log_nonneg (by norm_num))

open Set

def slope (p q t : ℝ) : ℝ :=
  if p = q then t / (1 - (t*p)^2) else (A (t*p) - A (t*q)) / (p-q)

private theorem prod_small {p t : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ t*p ∧ t*p < 1 := by
  exact ⟨mul_nonneg ht.1 hp, (mul_le_of_le_one_left hp ht.2).trans_lt hp1⟩

private theorem denom {p t : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (ht : t ∈ Icc (0:ℝ) 1) : 0 < 1 - (t*p)^2 := by
  obtain ⟨h,k⟩ := prod_small hp hp1 ht
  nlinarith

private theorem deriv_scaled {p t : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun a => A (a*p)) (p / (1 - (t*p)^2)) t := by
  obtain ⟨h,k⟩ := prod_small hp hp1 ht
  convert (hasDeriv_A h k).comp t ((hasDerivAt_id' t).mul_const p) using 1
  ring

/-- Derivative of the scaled divided difference, including coincident data. -/
theorem deriv_slope {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (slope p q) ((1+t^2*p*q)/((1-(t*p)^2)*(1-(t*q)^2))) t := by
  have h := denom hp hp1 ht
  have h' := denom hq hq1 ht
  by_cases he : p = q
  · subst q
    change HasDerivAt (fun a => slope p p a) _ t
    simp only [slope,if_true]
    convert (hasDerivAt_id' t).div
      ((((hasDerivAt_id' t).mul_const p).pow 2).const_sub 1) h.ne' using 1
    ring
  · change HasDerivAt (fun a => slope p q a) _ t
    simp only [slope,if_neg he]
    convert ((deriv_scaled hp hp1 ht).sub (deriv_scaled hq hq1 ht)).div_const (p-q)
      using 1
    have hn := sub_ne_zero.mpr he
    field_simp
    ring

/-- A differential proof of the cutoff underlying the two-table corollary. -/
theorem radial_dominates {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 < r) (hr1 : r < 1) (hm : p^2+p*q+q^2 < r^2) :
    (if p=q then 1/(1-p^2) else (A p - A q)/(p-q)) < A r / r := by
  have hp1 : p < 1 := by nlinarith [mul_nonneg hp hq, sq_nonneg q]
  have hq1 : q < 1 := by nlinarith [mul_nonneg hp hq, sq_nonneg p]
  have h := incOn (f := fun t => A (t*r)/r - slope p q t)
    (d := fun t => 1/(1-(t*r)^2) - (1+t^2*p*q)/((1-(t*p)^2)*(1-(t*q)^2)))
    (show (0:ℝ) < 1 by norm_num)
    (fun t ht => by
      have hd := denom hr.le hr1 ht
      have ha : HasDerivAt (fun a => A (a*r)/r) (1/(1-(t*r)^2)) t := by
        convert (deriv_scaled hr.le hr1 ht).div_const r using 1
        field_simp
      exact ha.sub (deriv_slope hp hq hp1 hq1 ht))
    (fun t ht => by
      have htc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
      rw [sub_pos,div_lt_div_iff₀
        (mul_pos (denom hp hp1 htc) (denom hq hq1 htc)) (denom hr.le hr1 htc)]
      have hv := mul_lt_mul_of_pos_left hm (sq_pos_of_pos ht.1)
      have hw : 0 ≤ t^4*p*q*(r^2+p*q) := by positivity
      linarith only [hv,hw])
  have h0 : slope p q 0 = 0 := by
    unfold slope
    split <;> simp
  change A (0*r)/r - slope p q 0 < A (1*r)/r - slope p q 1 at h
  rw [h0,zero_mul,A_zero,zero_div,sub_zero,one_mul,sub_pos] at h
  simpa only [slope,one_mul] using h

/-- A scalar use of the two tests when the third coordinate is unknown. -/
theorem tables {p q y r g : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp1 : p ≤ 1/10) (hq1 : q ≤ 1/10)
    (hr : 0 < r) (hr1 : r < 1) (he : r^2 = p^2 + y^2 + q^2)
    (hsmall : |y| ≤ 1/10 → 0 ≤ g)
    (hfixed : (if p=q then 1/(1-p^2) else (A p - A q)/(p-q)) ≤ A r / r → 0 ≤ g) :
    0 ≤ g := by
  by_cases hy : |y| ≤ 1/10
  · exact hsmall hy
  have h1 : p*q ≤ (1/10:ℝ)^2 :=
    by simpa only [pow_two] using mul_le_mul hp1 hq1 hq (by norm_num)
  have h2 : (1/10:ℝ)^2 < y^2 := by
    rw [← sq_abs y]
    exact (sq_lt_sq₀ (by norm_num) (abs_nonneg y)).mpr (not_le.mp hy)
  exact hfixed (radial_dominates hp hq hr hr1 (by linarith)).le

/-- Arithmetic at the two ends of the quantitative second variation. -/
theorem coefficient (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    3/2*(1+3*u)*(1-u^2)+9/32*(1+u)^2 ≤ 4 := by
  have ha : 1-u^2 ≤ 5/4-u := by nlinarith [sq_nonneg (u-1/2)]
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+3*u by positivity)
  have hc : (1+u)^2 ≤ 4 := by nlinarith
  linarith only [hb,hc,sq_nonneg (24*u-11)]

theorem second_variation {K S D u : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hu : 0 ≤ u) (h1 : u ≤ 1)
    (hnear : u ≤ 3/10 → (K+u^2*S)/100 ≤ 3*(1+u)*D)
    (hskew : u^2*S ≤ 9*D)
    (hfar : 3/10 ≤ u → K/9-4*S ≤ 3*(1+u)*D) :
    (K+u^2*S)/4000 ≤ D := by
  have h2 := mul_le_mul_of_nonneg_right h1 hD
  rcases le_total u (3/10) with h | h
  · linarith only [h2,hnear h,hD]
  · have h3 : (3/10:ℝ)^2 ≤ u^2 := by nlinarith
    linarith only [h2,hfar h,hskew,hD,mul_le_mul_of_nonneg_right h3 hS]

theorem relative_gap {D N δ g : ℝ} (hN : 0 ≤ N) (hδ : δ ≤ 1/10^6)
    (hsecond : N/4000 ≤ D) (hseries : D-122*δ*N ≤ g) :
    N/8000 ≤ g := by
  linarith only [hN,hsecond,hseries,mul_le_mul_of_nonneg_right hδ hN]

theorem pole_losses {g v a b : ℝ} (hv : 0 < v) (hg : g < v/10000)
    (ha : a ≤ g+(v+2*a)/3000) (hb : b ≤ g+v/3000) :
    a ≤ v/2000 ∧ b ≤ v/2000 := by
  constructor <;> linarith

theorem pole_transfer {q u : ℝ} (hu : 0 ≤ u) (hu2 : u^2 = 1/3)
    (hq : 99/100-2*(u+4/100)^2-4/100 ≤ q) : 6/100 < q := by
  have h : u < 58/100 := by nlinarith
  linarith

theorem absolute_cut {p d : ℝ} (hp : |p| ≤ 1-1/10^8)
    (hd : d ≤ 1/10^14) : d ≤ (1-p^2)/10^6 := by
  have h2 := pow_le_pow_left₀ (abs_nonneg p) hp 2
  rw [sq_abs] at h2
  linarith

end CQC.Signals
