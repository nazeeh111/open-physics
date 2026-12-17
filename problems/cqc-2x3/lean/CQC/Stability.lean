import CQC.Radial

/-! Independent polynomial positivity checks for the two-by-two
compression at a classical record, and the limiting form at a product
on the boundary. Coefficients are checked by Lean's ring tactic. -/

noncomputable section
namespace CQC.Stability

def U (e s : ℝ) : ℝ :=
  2*(e+s)*(1+e)*(1+e+s)^2 - (e-s)^2*(1+e)^2

def W (e s : ℝ) : ℝ := -(e-s)^2*(1+e)*(1+s)

def L (e s : ℝ) : ℝ :=
  4*e*s*(1+e+s)^2 + (e-s)^2*((2*e-1)*(1+e+s)+1-e^2)

def det (e s : ℝ) : ℝ := U e s * L e s - W e s ^ 2

set_option maxHeartbeats 1000000

private theorem U_expanded (u v : ℝ) :
    11^4 * U ((3+u)/11) (v/11) =
      14700 + 9016*v + 7588*u + 672*v^2 +
      2856*u*v + 1055*u^2 + 28*v^3 + 118*u*v^2 +
      270*u^2*v + 56*u^3 + 2*u*v^3 + 5*u^2*v^2 +
      8*u^3*v + 1*u^4 := by
  unfold U
  ring

theorem U_pos {e s : ℝ} (he : 3/11 ≤ e) (hs : 0 ≤ s) :
    0 < U e s := by
  let u := 11*e-3
  let v := 11*s
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; positivity
  have ha : e = (3+u)/11 := by unfold u; ring
  have hb : s = v/11 := by unfold v; ring
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 11^4)
  rw [ha,hb,U_expanded]
  positivity

private theorem L_expanded (u v : ℝ) :
    11^4 * L ((3+u)/11) (v/11) =
      378 + 2055*v + 405*u + 408*v^2 +
      922*u*v + 153*u^2 + 7*v^3 + 151*u*v^2 +
      91*u^2*v + 23*u^3 + 6*u*v^3 + 5*u^2*v^2 +
      4*u^3*v + 1*u^4 := by
  unfold L
  ring

theorem L_pos {e s : ℝ} (he : 3/11 ≤ e) (hs : 0 ≤ s) :
    0 < L e s := by
  let u := 11*e-3
  let v := 11*s
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; positivity
  have ha : e = (3+u)/11 := by unfold u; ring
  have hb : s = v/11 := by unfold v; ring
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 11^4)
  rw [ha,hb,L_expanded]
  positivity

private theorem det_expanded (u v : ℝ) :
    11^8 * det ((3+u)/11) (v/11) =
      3635604 + 35828604*v + 5986008*u + 23948652*v^2 +
      36289428*u*v + 4064661*u^2 + 5245884*v^3 + 19286260*u*v^2 +
      14071639*u^2*v + 1466895*u^3 + 412272*v^4 + 3513366*u*v^3 +
      5750411*u^2*v^2 + 2736324*u^3*v + 302791*u^4 + 14168*v^5 +
      266314*u*v^4 + 800682*u^2*v^3 + 830112*u^3*v^2 + 304314*u^4*v +
      35986*u^5 + 10406*u*v^5 + 47005*u^2*v^4 + 81918*u^3*v^3 +
      63604*u^4*v^2 + 20132*u^5*v + 2375*u^6 + 154*u*v^6 +
      1287*u^2*v^5 + 3199*u^3*v^4 + 3918*u^4*v^3 + 2520*u^5*v^2 +
      747*u^6*v + 79*u^7 + 11*u^2*v^6 + 44*u^3*v^5 +
      75*u^4*v^4 + 72*u^5*v^3 + 41*u^6*v^2 + 12*u^7*v +
      1*u^8 := by
  unfold det U W L
  ring

theorem det_pos {e s : ℝ} (he : 3/11 ≤ e) (hs : 0 ≤ s) :
    0 < det e s := by
  let u := 11*e-3
  let v := 11*s
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; positivity
  have ha : e = (3+u)/11 := by unfold u; ring
  have hb : s = v/11 := by unfold v; ring
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 11^8)
  rw [ha,hb,det_expanded]
  positivity

private theorem form {a b c : ℝ} (ha : 0 < a) (hd : 0 < a*c-b^2)
    {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < a*x^2 + 2*b*x*y + c*y^2 := by
  apply pos_of_mul_pos_right _ ha.le
  rw [show a*(a*x^2 + 2*b*x*y + c*y^2) =
    (a*x+b*y)^2 + (a*c-b^2)*y^2 by ring]
  by_cases hy : y = 0
  · have hx := h.resolve_right (not_not.mpr hy)
    rw [hy, mul_zero, add_zero, sq (0:ℝ), zero_mul, mul_zero, add_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))

theorem record_form {e s x y : ℝ} (he : 3/11 ≤ e) (hs : 0 ≤ s)
    (h : x ≠ 0 ∨ y ≠ 0) :
    0 < U e s * x^2 + 2*W e s*x*y + L e s*y^2 :=
  form (U_pos he hs) (det_pos he hs) h

theorem limiting_record {e x y : ℝ} (he : 3/11 < e) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < 2*(1+e)*x^2 - 2*(1+e)*x*y + (6*e-1)*y^2 := by
  have ht : 0 < 2*(1+e)*(6*e-1)-(-(1+e))^2 := by
    rw [show 2*(1+e)*(6*e-1)-(-(1+e))^2=(1+e)*(11*e-3) by ring]
    exact mul_pos (by linarith) (by linarith)
  convert form (by linarith : 0 < 2*(1+e)) ht h using 1
  ring

def plane (p q v : ℝ) : ℝ :=
  p^2+q^2+4/3*p*q+2/3*v*(p+q)+2/9*v^2

theorem plane_identity (p q v : ℝ) :
    plane p q v = 4*v^2/45 + (p-q)^2/6 + (5*(p+q)+2*v)^2/30 := by
  unfold plane
  ring

theorem plane_bound (p q v : ℝ) : 4*v^2/45 ≤ plane p q v := by
  rw [plane_identity]
  linarith only [sq_nonneg (p-q),sq_nonneg (5*(p+q)+2*v)]

theorem plane_pos {p q v : ℝ} (h : p ≠ 0 ∨ q ≠ 0 ∨ v ≠ 0) : 0 < plane p q v := by
  by_cases hv : v = 0
  · rw [hv]
    have h0 : p ≠ 0 ∨ q ≠ 0 := h.imp_right fun z => z.resolve_right (not_not.mpr hv)
    convert form (by norm_num : (0:ℝ)<1)
      (by norm_num : (0:ℝ) < 1*1-(2/3)^2) h0 using 1
    unfold plane
    ring
  have hs := sq_pos_of_ne_zero hv
  exact lt_of_lt_of_le (by positivity) (plane_bound p q v)

end CQC.Stability
