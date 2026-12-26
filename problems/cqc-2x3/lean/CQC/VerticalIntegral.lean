import CQC.VerticalMean

/-! Integration on the parameter square, including zero values
of either argument. The bounds use only the open-disk condition. -/
noncomputable section
namespace CQC.Cover.Vertical
open MeasureTheory Set CQC.MomentLift CQC.Hidden CQC.Small

variable {s b v : ℝ}

theorem inside (hs : 0 ≤ s) (hd : s+b < 1) (p : UnitParam) : p.val*s+b < 1 :=
  (add_le_add (mul_le_of_le_one_left hs p.property.2) le_rfl).trans_lt hd

theorem inner_cont (hs : 0 ≤ s) (hb : 0 ≤ b) (hd : s+b < 1) :
    Continuous (fun q : UnitParam × UnitParam => R (q.2.val^2) (q.1.val*s+b)) := by
  apply continuous_const.div
  · fun_prop
  intro q
  exact (den (unit_square q.2) (add_nonneg (mul_nonneg q.1.property.1 hs) hb)
    (inside hs hd q.1)).ne'

theorem inner_simple (hs : 0 ≤ s) (hd : s < 1) :
    Continuous (fun q : UnitParam × UnitParam => R (q.2.val^2) (q.1.val*s)) := by
  simpa only [add_zero] using inner_cont hs le_rfl (by simpa using hd : s+0 < 1)

theorem inner_constant (hb : 0 ≤ b) (hd : b < 1) :
    Continuous (fun q : UnitParam × UnitParam => R (q.2.val^2) b) := by
  simpa only [mul_zero,zero_add] using
    inner_cont le_rfl hb (by simpa using hd : 0+b < 1)

theorem average_int {F : UnitParam → UnitParam → ℝ} (hf : Continuous F.uncurry) :
    Integrable (fun p => ∫ t, F p t ∂law) law := by
  have hc : Continuous (fun p => ∫ t, F p t ∂law) := by
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := law) hf isCompact_univ)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem D_int (hs : 0 ≤ s) (hb : 0 ≤ b) (hd : s+b < 1) :
    Integrable (fun p : UnitParam => D (p.val*s) b) law := by
  apply average_int (F := fun p t => kernel (t.val^2) (p.val*s) b)
  have ha := inner_simple hs (by linarith : s < 1)
  have hc := inner_cont hs hb hd
  have he := inner_constant hb (by linarith : b < 1)
  exact Continuous.mul (by fun_prop) ((ha.mul hc).sub (continuous_const.mul he))

theorem rate_int (hs : 0 ≤ s) (hb : 0 ≤ b) (hd : s+b < 1) :
    Integrable (fun p : UnitParam => rate (p.val*s) b) law := by
  apply average_int (F := fun p t => slope (t.val^2) (p.val*s) b)
  have hc := inner_cont hs hb hd
  have he := inner_constant hb (by linarith : b < 1)
  exact Continuous.mul (by fun_prop) ((hc.pow 2).sub (continuous_const.mul (he.pow 2)))

theorem support (hs : 0 ≤ s) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hd : s+b < 1) (he : s+v < 1) :
    b*K s b + (v-b)*W s b ≤ v*K s v := by
  have h := integral_mono (((D_int hs hb hd).const_mul b).add
    ((rate_int hs hb hd).const_mul (v-b))) ((D_int hs hv he).const_mul v)
    (fun p => tangent_D (mul_nonneg p.property.1 hs) hb hv (inside hs hd p) (inside hs he p))
  simp only [Pi.add_apply,integral_add ((D_int hs hb hd).const_mul b)
    ((rate_int hs hb hd).const_mul (v-b)),integral_const_mul] at h
  exact h

theorem K_positive (hs : 0 ≤ s) (hb : 0 ≤ b) (hd : s+b < 1) : 7/100 ≤ K s b := by
  have h := integral_mono (integrable_const (7/100 : ℝ)) (D_int hs hb hd)
    (fun p => D_lower (mul_nonneg p.property.1 hs) hb (inside hs hd p))
  simpa [K] using h

theorem W_bound (hs : 0 ≤ s) (hb : 0 ≤ b) (hd : s+b < 1) : K s b ≤ W s b :=
  integral_mono (D_int hs hb hd) (rate_int hs hb hd)
    (fun p => rate_lower (mul_nonneg p.property.1 hs) hb (inside hs hd p))

end CQC.Cover.Vertical
