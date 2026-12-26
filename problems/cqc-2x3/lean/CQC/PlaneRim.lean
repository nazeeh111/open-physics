import CQC.PlaneCost
import CQC.PlaneLevel
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A minimizing point of the tilted entropy is interior if the two
slopes are positive and strictly ordered. A finite threshold for the
radial derivative avoids differentiating at a pure state. -/
noncomputable section
namespace CQC.Cover.Plane
open CQC.MomentLift CQC.Hidden Set Filter Topology

theorem cost_deriv {x z : ℝ} (hp : 0 < x^2+z^2) (hd : x^2+z^2 < 1) (p q : ℝ) :
    HasDerivAt (fun a => cost p q a z) (grad x z - p) x := by
  have hx : x^2 < 1 := by linarith only [hd,sq_nonneg z]
  have h := hasDerivAt_id' x
  have hr := (deriv_energy hp hd).comp x ((h.pow 2).add_const (z^2))
  apply (((((hr.div_const 2).sub (deriv_g hx)).sub_const (g z)).sub
    (h.const_mul p)).sub_const (q*z)).congr_deriv
  simp only [Function.comp_apply,grad,Nat.cast_ofNat]
  ring

theorem high_radius {c : ℝ} (hc : 0 < c) : ∃ r, 0 < r ∧ r < 1 ∧ c < f (r^2) := by
  let r := 1 - Real.exp (-2*c)
  have hr : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hu : r < 1 := sub_lt_self _ (Real.exp_pos _)
  refine ⟨r,hr,hu,?_⟩
  rw [f,Real.sqrt_sq hr.le,H,if_neg hr.ne',lt_div_iff₀ hr,A]
  rw [show 1-r = Real.exp (-2*c) by unfold r; ring,Real.log_exp]
  calc
    c*r < c*1 := mul_lt_mul_of_pos_left hu hc
    _ = (0- -2*c)/2 := by ring
    _ < _ := div_lt_div_of_pos_right
      (sub_lt_sub_right (Real.log_pos (lt_add_of_pos_right 1 hr)) _) (by norm_num)

theorem increasing_A {t x : ℝ} (ht : 0 < t) (hx : t < x) (h : x^2 < 1) :
    A t ≤ A x := by
  obtain ⟨u,hu,e⟩ := secant_value ht hx h
  apply sub_nonneg.mp
  rw [e]
  have h1 : 0 < 1-u^2 := by nlinarith only [ht,hu.1,hu.2,h]
  exact (mul_pos (sub_pos.mpr hx) (one_div_pos.mpr h1)).le

theorem rim_slope {x z t p r : ℝ} (hx : 0 < x) (hx1 : x^2 < 1)
    (hp : 0 < p) (hx' : x/2 < t) (ht : t < x) (htd : t^2+z^2 < 1)
    (htr : r^2 < t^2+z^2) (hrc : 2*(p+A x)/x < f (r^2)) :
    0 < grad t z - p := by
  have ht0 : 0 < t := by linarith only [hx,hx']
  have hf := hrc.trans (f_strict (sq_nonneg r) htr htd)
  have hA := increasing_A ht0 ht hx1
  have hc := hx.trans (A_gt hx (by nlinarith only [hx,hx1]))
  have hmul := mul_lt_mul_of_pos_left hf ht0
  have e : x/2*(2*(p+A x)/x) = p+A x := by field_simp; ring
  have gt := mul_lt_mul_of_pos_right hx' (by positivity : 0 < 2*(p+A x)/x)
  rw [e] at gt
  unfold grad
  linarith only [hA,hmul,gt]

theorem cost_slope {a x z : ℝ} (hz : 0 < z) (ha : 0 < a) (hx : a < x)
    (he : x^2+z^2 = 1) (p q : ℝ) :
    ∃ t ∈ Ioo a x, grad t z - p = (cost p q x z - cost p q a z)/(x-a) := by
  have cont : Continuous (fun t : ℝ => cost p q t z) := by
    have hg := g_all
    have he' := energy_all
    unfold cost phi
    fun_prop
  apply exists_hasDerivAt_eq_slope (fun t => cost p q t z)
    (fun t => grad t z - p) hx cont.continuousOn
  intro t ht
  exact cost_deriv (x := t) (z := z) (by positivity)
    (by nlinarith only [ha,ht.1,ht.2,he]) p q

theorem rim_excluded {x z p q : ℝ} (hp : 0 < p) (hx : 0 < x) (hz : 0 < z)
    (he : x^2+z^2 = 1) : ¬ Lowest p q x z := by
  intro h
  have hx1 : x^2 < 1 := by linarith only [he,sq_pos_of_pos hz]
  have ha := hx.trans (A_gt hx (by nlinarith))
  let c := 2*(p+A x)/x
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨r,hr,hr',hrc⟩ := high_radius hc
  let a := max (x/2) (Real.sqrt (r^2-z^2))
  have ax : a < x := max_lt (by linarith) ((Real.sqrt_lt' hx).mpr (by nlinarith))
  have ha0 : x/2 ≤ a := le_max_left _ _
  have hap : 0 < a := (half_pos hx).trans_le ha0
  obtain ⟨t,ht,hs⟩ := cost_slope hz hap ax he p q
  have htr : r^2 < t^2+z^2 := by
    have e : Real.sqrt (r^2-z^2) < t := (le_max_right _ _).trans_lt ht.1
    linarith only [Real.lt_sq_of_sqrt_lt e]
  have htd : t^2+z^2 < 1 := by nlinarith only [hap,ht.1,ht.2,he]
  have gt := rim_slope hx hx1 hp (ha0.trans_lt ht.1) ht.2 htd htr hrc
  rw [hs,lt_div_iff₀ (sub_pos.mpr ax),zero_mul] at gt
  have had : a^2+z^2 ≤ 1 := by nlinarith only [ax,hap,he]
  exact (not_le.mpr (sub_pos.mp gt)) (h a z had)

theorem stationarity {p q x z : ℝ} (h : Lowest p q x z) (hs : 0 < x^2+z^2)
    (hd : x^2+z^2 < 1) : grad x z = p := by
  have hl : IsLocalMin (fun a => cost p q a z) x := by
    have hc : Continuous (fun a : ℝ => a^2+z^2) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hd)] with a ha
    exact h a z (le_of_lt ha)
  exact sub_eq_zero.mp (hl.hasDerivAt_eq_zero (cost_deriv hs hd p q))

theorem interior_minimum {p q x z : ℝ} (hp : 0 < p) (hq : p < q)
    (hd : x^2+z^2 ≤ 1) (h : Lowest p q x z) :
    Sector x z ∧ grad x z = p ∧ grad z x = q := by
  have hx := h.nonneg hp hd
  have hle := ordered h hq hd
  have hz : 0 < z := by
    by_contra! hv
    have hz : z = 0 := le_antisymm hv (hx.trans hle)
    have hx : x = 0 := le_antisymm (hle.trans hv) hx
    have he := h 0 1 (by norm_num)
    norm_num [hx,hz,cost,phi,energy,g_zero] at he
    linarith
  have hi : x^2+z^2 < 1 := by
    rcases hd.eq_or_lt with he|he
    · rcases hx.eq_or_lt with h0|h0
      · have h1 : z = 1 := by nlinarith
        exact False.elim (corner_excluded hp (by rwa [← h0,h1] at h))
      exact False.elim (rim_excluded hp h0 hz he h)
    exact he
  have a := stationarity h (by positivity) hi
  have b := stationarity h.swap (by positivity) (by rwa [add_comm])
  have hlo : 0 < x := hx.lt_of_ne (by
    intro e
    rw [← e,grad,zero_mul,A_zero,sub_zero] at a
    exact hp.ne a)
  have ho := a.trans_lt (hq.trans_eq b.symm)
  exact ⟨⟨hlo,hle.lt_of_ne (by intro e; rw [e] at ho; exact lt_irrefl _ ho),hi,ho⟩,a,b⟩

end CQC.Cover.Plane
