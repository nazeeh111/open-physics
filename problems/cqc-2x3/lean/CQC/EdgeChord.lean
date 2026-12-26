import CQC.EdgeProfile

/-! Convex interpolation up to the pure endpoint by continuity of the binary energy. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

theorem convex_reciprocal {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : a+b = 1) :
    1/(a*u+b*v) ≤ a*(1/u)+b*(1/v) := by
  have h : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with e|e
    · rw [← e] at hs ⊢
      have : b = 1 := by linarith
      simp [this,hv]
    exact add_pos_of_pos_of_nonneg (mul_pos e hu) (mul_nonneg hb hv.le)
  rw [div_le_iff₀ h]
  calc
    (1:ℝ) ≤ 1 + a*b*(u-v)^2/(u*v) := le_add_of_nonneg_right (by positivity)
    _ = _ := by
      rw [show (1:ℝ) + a*b*(u-v)^2/(u*v) =
        (a+b)^2+a*b*(u-v)^2/(u*v) by rw [hs,one_pow]]
      field_simp
      ring

theorem convex_radial {s t a b : ℝ} (hs : s < 1) (ht : t < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    moment 0 0 (a*s+b*t) ≤ a*moment 0 0 s + b*moment 0 0 t := by
  have hc : a*s+b*t < 1 := by
    have hmax := max_lt hs ht
    have h1 := mul_le_mul_of_nonneg_left (le_max_left s t) ha
    have h2 := mul_le_mul_of_nonneg_left (le_max_right s t) hb
    linarith only [hmax,h1,h2,congrArg (fun x => x*max s t) he]
  have hi := compact_int (value_cont 0 0 hs)
  have hj := compact_int (value_cont 0 0 ht)
  unfold moment
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul _) (hj.const_mul _)]
  apply integral_mono (compact_int (value_cont 0 0 hc)) ((hi.const_mul a).add (hj.const_mul b))
  intro q
  have e : 1 - (a*s+b*t)*q.val^2 = a*(1-s*q.val^2)+b*(1-t*q.val^2) := by linarith only [he]
  simp only [Pi.add_apply,value,Nat.zero_add,Nat.mul_zero,pow_zero,pow_one,e]
  exact convex_reciprocal (den_positive hs q) (den_positive ht q) ha hb he

theorem J_chord {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (htu : t < u) (hd : s+u < 1) :
    J s t ≤ (1-t/u)*f s + (t/u)*((energy (s+u)-energy s)/u) := by
  have hu := ht.trans_lt htu
  have hd' : s+t < 1 := by linarith
  have he : (energy (s+u)-energy s)/u = J s u := by
    rw [← J_scale hs hu.le hd,mul_div_cancel_left₀ _ hu.ne']
  rw [he,← J_start hs (show s < 1 by linarith),J_eq,J_eq,J_eq]
  have i := J_int (s := s) (t := 0) hs le_rfl (by linarith)
  have j := J_int hs hu.le hd
  rw [← integral_const_mul,← integral_const_mul,← integral_add (i.const_mul _) (j.const_mul _)]
  apply integral_mono (J_int hs ht hd') ((i.const_mul _).add (j.const_mul _))
  intro θ
  have e : arg s t θ = (1-t/u)*arg s 0 θ+(t/u)*arg s u θ := by
    unfold arg
    field_simp
    ring
  dsimp only [Pi.add_apply]
  rw [e]
  exact convex_radial (by simp only [arg,mul_zero,add_zero]; linarith)
    ((arg_up hu.le θ).trans_lt hd) (sub_nonneg.mpr ((div_le_one hu).mpr htu.le))
    (div_nonneg ht hu.le) (by ring)

theorem energy_cont : Continuous energy := by
  have q : Continuous g := by
    have a : Continuous (fun y : ℝ => (1+y)*Real.log (1+y)) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id')
    have b : Continuous (fun y : ℝ => (1-y)*Real.log (1-y)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
    exact (a.add b).div_const 2
  exact continuous_const.mul (q.comp Real.continuous_sqrt)

theorem J_top {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) :
    J s t ≤ (1-t/(1-s))*f s + (t/(1-s))*((energy 1-energy s)/(1-s)) := by
  let E (u : ℝ) := (1-t/u)*f s + (t/u)*((energy (s+u)-energy s)/u)
  have h : 0 < 1-s := by linarith
  have hc : ContinuousAt E (1-s) := by
    have l : ContinuousAt (fun u => energy (s+u)) (1-s) :=
      (energy_cont.comp (continuous_const.add continuous_id')).continuousAt
    have a : ContinuousAt (fun u => t/u) (1-s) :=
      continuousAt_const.div continuousAt_id h.ne'
    exact ((continuousAt_const.sub a).mul continuousAt_const).add (a.mul
      ((l.sub continuousAt_const).div continuousAt_id h.ne'))
  have he : J s t ≤ E (1-s) := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Iio (1-s))).tendsto
    filter_upwards [Ioo_mem_nhdsLT (show t < 1-s by linarith)] with u hu
    exact J_chord hs ht hu.1 (by linarith only [hu.2])
  simpa [E] using he

end CQC.Cover.Edge
