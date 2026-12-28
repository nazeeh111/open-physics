import CQC.HiddenClosed
import Mathlib.Tactic.LinearCombination

/-! Three-point comparison of the entropy of a qubit as a function of
squared Bloch radius. All arguments may lie at either endpoint. -/
open MeasureTheory Set Filter Topology CQC.MomentLift CQC.Hidden
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 2800000

def layerAt (a t : ℝ) := -Real.log (1-t^2*a)/t^2

theorem formula {a : ℝ} (ha : a ∈ Ico (0:ℝ) 1) :
    IntervalIntegrable (layerAt a) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, layerAt a t) = energy a := by
  have e : (Real.sqrt a)^2 = a := Real.sq_sqrt ha.1
  have ht : (Real.sqrt a)^2 < 1 := e.symm ▸ ha.2
  have he : density (Real.sqrt a) = layerAt a := by
    funext t
    rw [density,circ,e,layerAt]
  rw [← he]
  exact ⟨density_integrable ht, integral_entropy ht⟩

def prod3 (a b c t : ℝ) := (1-t*a)*(1-t*b)*(1-t*c)

theorem row {a b c t : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1)
    (hc : c ∈ Ico (0:ℝ) 1) (ht : t^2 ≤ 1) :
    0 < prod3 a b c (t^2) ∧
    layerAt a t + layerAt b t + layerAt c t = -Real.log (prod3 a b c (t^2))/t^2 := by
  have h (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : 0 < 1-t^2*x :=
    sub_pos.mpr ((mul_le_of_le_one_left hx.1 ht).trans_lt hx.2)
  have i := h a ha
  have j := h b hb
  have k := h c hc
  unfold prod3 layerAt
  refine ⟨mul_pos (mul_pos i j) k,?_⟩
  rw [Real.log_mul (mul_pos i j).ne' k.ne', Real.log_mul i.ne' j.ne']
  ring

theorem integral3 {a b c : ℝ} (ha : a ∈ Ico (0:ℝ) 1)
    (hb : b ∈ Ico (0:ℝ) 1) (hc : c ∈ Ico (0:ℝ) 1) :
    IntervalIntegrable (fun t => layerAt a t+layerAt b t+layerAt c t) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, layerAt a t+layerAt b t+layerAt c t) = energy a+energy b+energy c := by
  obtain ⟨i,hi⟩ := formula ha
  obtain ⟨j,hj⟩ := formula hb
  obtain ⟨k,hk⟩ := formula hc
  refine ⟨(i.add j).add k,?_⟩
  rw [intervalIntegral.integral_add (i.add j) k,intervalIntegral.integral_add i j,hi,hj,hk]

theorem open_compare {a b c d e f : ℝ}
    (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1) (hc : c ∈ Ico (0:ℝ) 1)
    (hd : d ∈ Ico (0:ℝ) 1) (he : e ∈ Ico (0:ℝ) 1) (hf : f ∈ Ico (0:ℝ) 1)
    (h : ∀ t ∈ Icc (0:ℝ) 1, prod3 d e f t ≤ prod3 a b c t) :
    energy a+energy b+energy c ≤ energy d+energy e+energy f := by
  obtain ⟨i,hi⟩ := integral3 ha hb hc
  obtain ⟨j,hj⟩ := integral3 hd he hf
  rw [← hi,← hj]
  apply intervalIntegral.integral_mono_on zero_le_one i j
  intro t ht
  have hv : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  have p := row ha hb hc hv
  have q := row hd he hf hv
  rw [p.2,q.2]
  exact div_le_div_of_nonneg_right (neg_le_neg
    (Real.log_le_log q.1 (h _ ⟨sq_nonneg t,hv⟩))) (sq_nonneg _)

/-- Prove the entropy comparison by checking a polynomial on [0,1].
We only integrate strictly inside the domain, then use continuity. -/
theorem compare {a b c d e f : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hd : d ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1) (hf : f ∈ Icc (0:ℝ) 1)
    (h : ∀ t ∈ Icc (0:ℝ) 1, prod3 d e f t ≤ prod3 a b c t) :
    energy a+energy b+energy c ≤ energy d+energy e+energy f := by
  let V := fun t : ℝ => (energy (t*d)+energy (t*e)+energy (t*f)) -
    (energy (t*a)+energy (t*b)+energy (t*c))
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
    apply open_compare (bound ha) (bound hb) (bound hc) (bound hd) (bound he) (bound hf)
    intro u v
    have p := h (u*t) ⟨mul_nonneg v.1 (le_of_lt hu),
      (mul_le_of_le_one_left (le_of_lt hu) v.2).trans (le_of_lt ht)⟩
    simpa only [prod3,mul_assoc] using p
  simpa only [V,one_mul,sub_nonneg] using lim

theorem pair_compare {a b c d : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (h : ∀ t ∈ Icc (0:ℝ) 1, (1-t*c)*(1-t*d) ≤ (1-t*a)*(1-t*b)) :
    energy a+energy b ≤ energy c+energy d := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  exact le_of_add_le_add_right (compare ha hb hz hc hd hz
    (by intro t ht; simpa only [prod3,mul_zero,sub_zero,mul_one] using h t ht))

#print axioms formula
#print axioms open_compare
#print axioms compare
#print axioms pair_compare
end CQC.Trine
