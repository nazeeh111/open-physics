import CQC.ClosedSmall

/-! Quantitative bounds near a fair readout. This file proves the real
inequalities used after the two operator tests. The inputs f,d are the
square roots of the two costs. The factor z is the absolute value of
the other qubit mean. All estimates allow zero inputs. -/
noncomputable section
namespace CQC.Cover.FairBound

set_option maxHeartbeats 2500000

/-- Consequence of the trace associator estimate. -/
theorem price {p m e h v s : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (test : p^2 ≤ (m + h*e + s)*p + s*h*(e+v)/2) :
    p ≤ 9/8 * (m + h*e + h*v + s) := by
  let u := m + h*e + h*v + s
  have hu : 0 ≤ u := by unfold u; positivity
  have ht : h*(e+v)+s ≤ u := by unfold u; linarith
  have hsquare := pow_le_pow_left₀ (by positivity) ht 2
  have hcont : s*h*(e+v)/2 ≤ u^2/8 := by
    calc
      _ = ((h*(e+v)+s)^2-(h*(e+v)-s)^2)/8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        ((sub_le_self _ (sq_nonneg _)).trans hsquare) (by norm_num)
  have h1 : p^2 ≤ u*p + u^2/8 := by
    have hz := mul_nonneg (mul_nonneg hh hv) hp
    unfold u at hcont ⊢
    linarith only [hcont,test,hz]
  change p ≤ 9/8*u
  apply le_of_not_gt
  intro hbad
  have h2 : 0 < p+u/8 := add_pos_of_pos_of_nonneg
    (lt_of_le_of_lt (mul_nonneg (by norm_num) hu) hbad)
    (div_nonneg hu (by norm_num))
  have positive := mul_pos (sub_pos.mpr hbad) h2
  have identity : (p-9/8*u)*(p+u/8) = p^2 - (u*p + u^2/8) - u^2/64 := by ring
  rw [identity] at positive
  exact (not_lt_of_ge (sub_nonpos.mpr ((sub_nonpos.mpr h1).trans
    (div_nonneg (sq_nonneg _) (by norm_num))))) positive

/-- In the case of a large off-diagonal coefficient, keep its factor
on both sides until the last step. -/
theorem plane {a h q t p r u x v s : ℝ}
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (hs : s ≤ 5*q)
    (hcorner : a ≤ x + 3*h*t + 2*h*(r+u))
    (htwo : t*h*q ≤ 14*p + s*h*(u+13*r))
    (hmove : h*q*(u+13*r) ≤ h*v + 22*q*x) :
    a*q ≤ 375*q*x + 42*p + 17*h*v := by
  have h1 := mul_le_mul_of_nonneg_right hcorner hq
  have h2 := mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ h*(u+13*r))
  have h3 : 0 ≤ h*q*r := by positivity
  linarith only [h1,h2,h3,htwo,hmove]

/-- Either the scalar estimate or the two column argument suffices. -/
theorem geometry {a z h q p m e v x s : ℝ}
    (hz : 0 ≤ z) (hh : 0 ≤ h) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hb : p ≤ 9/8 * (m + h*e + h*v + s*x))
    (alternatives : (s ≤ 5*z ∧ z*a ≤ 5*(p+h*v/2)) ∨
       (0 < q ∧ z ≤ 5*q ∧ s ≤ 5*q ∧ a*q ≤ 375*q*x + 42*p + 17*h*v)) :
    z*a ≤ 612*z*x + 237*m + 237*h*e + 322*h*v := by
  have h1 : 0 ≤ z*x := by positivity
  have h2 : 0 ≤ h*e := by positivity
  have h3 : 0 ≤ h*v := by positivity
  rcases alternatives with ⟨h4,h5⟩ | ⟨hq,h4,h5,h6⟩
  · linarith only [h5,hb,mul_le_mul_of_nonneg_right h4 hx,h1,h2,h3,hm]
  have h7 : z*p ≤ 45/8*q*(m+h*e+h*v+z*x) := by
    linarith only [mul_le_mul_of_nonneg_left hb hz,
      mul_le_mul_of_nonneg_right h4 (show 0 ≤ m+h*e+h*v by positivity),
      mul_le_mul_of_nonneg_right h5 h1]
  apply le_of_mul_le_mul_right _ hq
  linarith only [mul_le_mul_of_nonneg_left h6 hz,h7,mul_le_mul_of_nonneg_right h4 h3,
    mul_nonneg hq.le h1,mul_nonneg hq.le h2,mul_nonneg hq.le h3,mul_nonneg hq.le hm]

/-- Collect the terms involving the two square-root losses. -/
theorem collect {a z h m e v x f d k b : ℝ}
    (hh : 0 ≤ h) (hh' : h ≤ 2) (hf : 0 ≤ f) (hd : 0 ≤ d) (hk : k ≤ 1)
    (he : e ≤ d) (hv : v ≤ 1733/1000*d)
    (hx : z*x ≤ 83/10*f)
    (hm : m ≤ 1733/1000*f + 3*k*(b+d))
    (hcost : z*a ≤ 612*z*x + 237*m + 237*h*e + 322*h*v) :
    z*a ≤ 5500*f + 2350*d + 711*k*b := by
  have h1 := mul_le_mul_of_nonneg_left he hh
  have h2 := mul_le_mul_of_nonneg_left hv hh
  have h3 := mul_le_mul_of_nonneg_right hh' hd
  have h4 := mul_le_mul_of_nonneg_right hk hd
  linarith only [hcost,hx,hm,h1,h2,h3,h4,hf,hd]

/-- The gap bound when the extra crossed measurement is available. -/
theorem crossed {a z f d k b g w : ℝ} (hf : 0 ≤ f) (hd : 0 ≤ d)
    (h : z*a ≤ 5500*f + 2350*d + 711*k*b)
    (loss : f^2 + d^2 + w ≤ 2*g) :
    (max (z*a-711*k*b) 0)^2/36000000 + w ≤ 2*g := by
  have h0 : max (z*a-711*k*b) 0 ≤ 5500*f+2350*d :=
    max_le (by linarith only [h]) (by positivity)
  have h1 := pow_le_pow_left₀ (le_max_right _ _) h0 2
  linarith only [h1,loss,sq_nonneg (2350*f-5500*d),sq_nonneg f,sq_nonneg d]

/-- Eliminate an unknown covariance by paying half the label loss. -/
theorem uncrossed {a z f d k b g w : ℝ} (hf : 0 ≤ f) (hd : 0 ≤ d)
    (h : z*a ≤ 5500*f + 2350*d + 711*k*b)
    (loss : f^2 + d^2 - 2*k*(z*a)*(b+d) - w ≤ 2*g) :
    (max (z*a-711*k*b) 0)^2/42000000 - 2*k*(z*a)*b - 2*k^2*(z*a)^2 - w ≤ 2*g := by
  have h0 : max (z*a-711*k*b) 0 ≤ 5500*f+2350*d :=
    max_le (by linarith only [h]) (by positivity)
  have h1 := pow_le_pow_left₀ (le_max_right _ _) h0 2
  linarith only [h1,loss,sq_nonneg (4700*f-5500*d),sq_nonneg f,sq_nonneg d,
    sq_nonneg (d-2*k*(z*a))]

theorem fair {a z f d g : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (h : z*a ≤ 5500*f + 2350*d) (loss : f^2 + d^2 ≤ 2*g) :
    z^2*a^2/72000000 ≤ g := by
  have h1 := pow_le_pow_left₀ (mul_nonneg hz ha) h 2
  linarith only [h1,loss,sq_nonneg (2350*f-5500*d),sq_nonneg f,sq_nonneg d]

end CQC.Cover.FairBound
#print axioms CQC.Cover.FairBound.price
#print axioms CQC.Cover.FairBound.plane
#print axioms CQC.Cover.FairBound.geometry
#print axioms CQC.Cover.FairBound.collect
#print axioms CQC.Cover.FairBound.crossed
#print axioms CQC.Cover.FairBound.uncrossed
#print axioms CQC.Cover.FairBound.fair
