import CQC.TrinePolynomial

/-! A quantitative two-point comparison. The logarithmic estimate
retains the first nonzero term of the product difference and gives
the quartic improvement in the binary measurement bound. -/
open MeasureTheory Set Filter Topology CQC.MomentLift CQC.Hidden
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 3000000

theorem log_slope {x y : ℝ} (hy : 0 < y) (h : y ≤ x) (hx : x ≤ 1) :
    x-y ≤ Real.log x - Real.log y := by
  have hp := hy.trans_le h
  have u := Real.log_le_sub_one_of_pos (div_pos hy hp)
  rw [Real.log_div hy.ne' hp.ne'] at u
  have v : y/x ≤ 1-(x-y) := by
    rw [div_le_iff₀ hp]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)]
  linarith only [u,v]

theorem bend_point {a b c d t : ℝ}
    (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1)
    (hc : c ∈ Ico (0:ℝ) 1) (hd : d ∈ Ico (0:ℝ) 1)
    (hs : a+b=c+d) (hp : c*d ≤ a*b) (ht : t ∈ Icc (0:ℝ) 1) :
    (layerAt a t+layerAt b t)+(a*b-c*d)*t^2 ≤ layerAt c t+layerAt d t := by
  by_cases ht0 : t = 0
  · simp [ht0,layerAt]
  have hv : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  have pos (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : 0 < 1-t^2*x :=
    sub_pos.mpr ((mul_le_of_le_one_left hx.1 hv).trans_lt hx.2)
  have i := pos a ha
  have j := pos b hb
  have k := pos c hc
  have l := pos d hd
  have e : (1-t^2*a)*(1-t^2*b)-(1-t^2*c)*(1-t^2*d) = (a*b-c*d)*t^4 := by
    linear_combination -t^2*hs
  have m : (1-t^2*c)*(1-t^2*d) ≤ (1-t^2*a)*(1-t^2*b) := by
    rw [← sub_nonneg,e]
    exact mul_nonneg (sub_nonneg.mpr hp) (by positivity)
  have n : (1-t^2*a)*(1-t^2*b) ≤ 1 := by
    exact (mul_le_of_le_one_right i.le
      (sub_le_self _ (mul_nonneg (sq_nonneg _) hb.1))).trans
        (sub_le_self _ (mul_nonneg (sq_nonneg _) ha.1))
  have q := log_slope (mul_pos k l) m n
  rw [e,Real.log_mul i.ne' j.ne',Real.log_mul k.ne' l.ne'] at q
  unfold layerAt
  rw [← add_div,← add_div,add_comm,← le_sub_iff_add_le,← sub_div,
    le_div_iff₀ (sq_pos_of_ne_zero ht0)]
  linarith only [q]

theorem bend_open {a b c d : ℝ}
    (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1)
    (hc : c ∈ Ico (0:ℝ) 1) (hd : d ∈ Ico (0:ℝ) 1)
    (hs : a+b=c+d) (hp : c*d ≤ a*b) :
    energy a+energy b+(a*b-c*d)/3 ≤ energy c+energy d := by
  obtain ⟨i,hi⟩ := formula ha
  obtain ⟨j,hj⟩ := formula hb
  obtain ⟨k,hk⟩ := formula hc
  obtain ⟨l,hl⟩ := formula hd
  have ip : IntervalIntegrable (fun t : ℝ => (a*b-c*d)*t^2) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => (a*b-c*d)*t^2)).intervalIntegrable _ _
  have cmp := intervalIntegral.integral_mono_on zero_le_one ((i.add j).add ip) (k.add l)
    (fun _ ht => bend_point ha hb hc hd hs hp ht)
  rw [intervalIntegral.integral_add (i.add j) ip,intervalIntegral.integral_add i j,
      intervalIntegral.integral_add k l,hi,hj,hk,hl,intervalIntegral.integral_const_mul,
      integral_pow] at cmp
  norm_num at cmp
  linarith only [cmp]

theorem bend {a b c d : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hs : a+b=c+d) (hp : c*d ≤ a*b) :
    energy a+energy b+(a*b-c*d)/3 ≤ energy c+energy d := by
  let V := fun t : ℝ => energy (t*c)+energy (t*d)-
    (energy (t*a)+energy (t*b)+((t*a)*(t*b)-(t*c)*(t*d))/3)
  have hv : ContinuousAt V 1 := by
    have hh := energy_all
    unfold V
    fun_prop
  have lim : 0 ≤ V 1 := by
    refine ge_of_tendsto (hv.continuousWithinAt : ContinuousWithinAt V (Iio 1) 1) ?_
    filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht hu
    have bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : t*x ∈ Ico (0:ℝ) 1 :=
      ⟨mul_nonneg (le_of_lt hu) hx.1, (mul_le_of_le_one_right (le_of_lt hu) hx.2).trans_lt ht⟩
    apply sub_nonneg.mpr
    apply bend_open (bound ha) (bound hb) (bound hc) (bound hd)
    · rw [← mul_add,← mul_add,hs]
    · linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg t)]
  simpa only [V,one_mul,sub_nonneg] using lim

theorem bend_midpoint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ 1) :
    2*energy (a+b/2) + b^2/12 ≤ energy a+energy (a+b) := by
  have h : a+b/2 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  have p := bend h h (show a ∈ Icc (0:ℝ) 1 from ⟨ha,by linarith⟩)
    (show a+b ∈ Icc (0:ℝ) 1 from ⟨by positivity,hr⟩)
    (by ring) (by linarith only [sq_nonneg b])
  linarith only [p]

theorem bend_quarter {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ 1) :
    4*energy (a+b/4) + b^2/8 ≤ 3*energy a+energy (a+b) := by
  have p := bend_midpoint ha (show 0 ≤ b/2 by positivity) (by linarith)
  rw [show b/2/2=b/4 by ring] at p
  linarith only [p,bend_midpoint ha hb hr]

#print axioms log_slope
#print axioms bend_point
#print axioms bend
#print axioms bend_quarter
end CQC.Trine
