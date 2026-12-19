import CQC.HiddenEntropy

/-! Scaled derivatives of the qubit radial function. The two strict
rational bounds on atanh give monotonicity without series estimates. -/

open Set CQC.MomentLift
noncomputable section
namespace CQC.Hidden

theorem lower_A {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    3*r/(3-r^2) < A r := by
  have h := incOn (f := fun t => A t - 3*t/(3-t^2))
      (d := fun t => 1/(1-t^2) - (3*(3-t^2)-3*t*(-(2*t)))/(3-t^2)^2)
      hr (fun t ht => by
        have ht' : t < 1 := ht.2.trans_lt hr'
        have hq : 3-t^2 ≠ 0 := by nlinarith [ht.1]
        have hd := hasDerivAt_id' t
        convert (hasDeriv_A ht.1 ht').sub
          ((hd.const_mul 3).div ((hd.pow 2).const_sub 3) hq) using 1
        ring) (fun t ht => by
        have h₁ : 0 < 1-t^2 := by nlinarith [ht.1,ht.2.trans hr']
        have h₂ : 0 < 3-t^2 := by linarith
        rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos h₂) h₁]
        linarith only [pow_pos ht.1 4])
  simpa using h

set_option maxHeartbeats 700000 in
theorem upper_A {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    A r < (15*r-13*r^3)/((15-3*r^2)*(1-r^2)) := by
  let B := fun t : ℝ => (15-3*t^2)*(1-t^2)
  let C := fun t : ℝ => 15*t-13*t^3
  have h := incOn (f := fun t => C t/B t - A t)
    (d := fun t => ((15-39*t^2)*B t-C t*(-36*t+12*t^3))/(B t)^2 - 1/(1-t^2)) hr
    (fun t ht => by
      have ht' := ht.2.trans_lt hr'
      have hq : 0 < 1-t^2 := by nlinarith [ht.1]
      have hb : B t ≠ 0 := mul_ne_zero (by linarith) hq.ne'
      have hd := hasDerivAt_id' t
      have hc : HasDerivAt C (15-39*t^2) t := by
        convert (hd.const_mul 15).sub ((hd.pow 3).const_mul 13) using 1
        ring
      have hv : HasDerivAt B (-36*t+12*t^3) t := by
        convert (((hd.pow 2).const_mul 3).const_sub 15).mul
          ((hd.pow 2).const_sub 1) using 1
        ring
      exact (hc.div hv hb).sub (hasDeriv_A ht.1 ht'))
    (fun t ht => by
      have hq : 0 < 1-t^2 := by nlinarith [ht.1,ht.2.trans hr']
      have hb : 0 < B t := mul_pos (by linarith) hq
      rw [sub_pos,div_lt_div_iff₀ hq (sq_pos_of_pos hb)]
      dsimp [B,C]
      linarith only [mul_pos (pow_pos ht.1 6) hq])
  simpa [C,B] using h

def D (s : ℝ) := (1-(1-s)*f s)/(2*s)

def E (s : ℝ) := (1-3*(1-s)*D s)/(2*s)

def axis (s : ℝ) := f s - 4*s*(D s)^2/(1-2*(1-s)*D s)

def optimal (s : ℝ) := 1/((1-s)*(1+3*s))

theorem rel {s : ℝ} (hs : 0 < s) : 2*s*D s = 1-(1-s)*f s := by
  unfold D
  field_simp

theorem strip {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    0 < D s ∧ D s < 1/2 ∧ 0 < 1-(3-s)*D s ∧ 0 < (15-3*s)*D s-5 := by
  have hr := Real.sqrt_pos.mpr hs
  have he := Real.sq_sqrt hs.le
  have hr' : Real.sqrt s < 1 := by nlinarith
  have hl := lower_A hr hr'
  have hu := upper_A hr hr'
  rw [he,div_lt_iff₀ (by linarith : 0 < 3-s)] at hl
  rw [he,show (Real.sqrt s)^3 = s * Real.sqrt s by rw [pow_succ,he],
    lt_div_iff₀ (mul_pos (by linarith : 0 < 15-3*s) (by linarith : 0 < 1-s))] at hu
  have df : (Real.sqrt s)*f s = A (Real.sqrt s) := by
    rw [f,H,if_neg hr.ne']
    field_simp
  rw [← df] at hl hu
  have hw : 3 < f s*(3-s) := by
    apply lt_of_mul_lt_mul_left _ hr.le
    linarith only [hl]
  have hv : f s*((15-3*s)*(1-s)) < 15-13*s := by
    apply lt_of_mul_lt_mul_left _ hr.le
    linarith only [hu]
  have hf : 1 < f s := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ 3-s)
    linarith
  have a : 0 < (15-3*s)*D s-5 := by
    apply pos_of_mul_pos_right _ hs.le
    linarith only [hv,congrArg (fun x => (15-3*s)*x) (rel hs)]
  refine ⟨?_,?_,?_,a⟩
  · apply pos_of_mul_pos_right _ (by linarith : 0 ≤ 15-3*s)
    linarith
  · apply lt_of_mul_lt_mul_left _ hs.le
    linarith only [rel hs,mul_pos (sub_pos.mpr hs') (sub_pos.mpr hf)]
  · apply pos_of_mul_pos_right _ hs.le
    linarith only [congrArg (fun x => (3-s)*x) (rel hs),mul_lt_mul_of_pos_left hw (sub_pos.mpr hs')]

end CQC.Hidden
