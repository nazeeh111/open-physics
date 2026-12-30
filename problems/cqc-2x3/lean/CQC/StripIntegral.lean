import CQC.StripAverage

/-! Integrate in the endpoint displacement. We approach an endpoint of
squared radius one through smaller displacements, with fixed denominators.
No differentiability at radius one is needed. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.MomentLift CQC.Hidden MeasureTheory Set
set_option maxHeartbeats 3600000
variable {l r b d v p q : ℝ}

def incrementRatio (b d v : ℝ) := (1/(b*(b+d))) * (energy (b+v)-energy b)

def priced (b d v : ℝ) (t : UnitParam) := (1/(b*(b+d))) * Hidden.layer b v t

theorem priced_finite (hb : 0 < b) (d : ℝ) (hv : 0 ≤ v) (hs : b+v < 1) :
    Integrable (priced b d v) law :=
  ((cont_layer hb.le hv hs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _

theorem priced_val (hb : 0 < b) (d : ℝ) (hv : 0 ≤ v) (hs : b+v < 1) :
    (∫ t, priced b d v t ∂law) = incrementRatio b d v := by
  unfold priced incrementRatio
  rw [integral_const_mul,integral_layer hb.le hv hs]

theorem mix_inside (hl : 0 < l) (hr : 0 < r) (hb : 0 < b)
    (hd : 0 ≤ d) (hv : 0 ≤ v) (h₁ : l+v < 1) (h₂ : r+v < 1) (h₃ : b+v < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : p+q = 1) (he : b=p*l+q*r) :
    incrementRatio b d v ≤ p*incrementRatio l d v + q*incrementRatio r d v := by
  have mix (t : UnitParam) : priced b d v t ≤ p*priced l d v t + q*priced r d v t := by
    have h := slope_mix hl hr hb hd (mul_nonneg t.property.1 hv)
      (segment hl.le hv h₁ t.property).2 (segment hr.le hv h₂ t.property).2
      (segment hb.le hv h₃ t.property).2 hp hq hm he
    unfold priced Hidden.layer
    linarith only [mul_le_mul_of_nonneg_left h hv]
  have k := avg_pair (priced_finite hl d hv h₁) (priced_finite hr d hv h₂)
    (priced_finite hb d hv h₃) mix
  rw [priced_val hl d hv h₁,priced_val hr d hv h₂,priced_val hb d hv h₃] at k
  exact k

theorem mix_closed (hl : 0 < l) (hr : 0 < r) (hb : 0 < b)
    (hd : 0 ≤ d) (h₁ : l+d ≤ 1) (h₂ : r+d ≤ 1) (h₃ : b+d ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : p+q = 1) (he : b=p*l+q*r) :
    incrementRatio b d d ≤ p*incrementRatio l d d + q*incrementRatio r d d := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    simp [incrementRatio]
  have hc (x : ℝ) : Continuous (incrementRatio x d) := by
    have h := energy_all
    unfold incrementRatio
    fun_prop
  let S := {v | incrementRatio b d v ≤ p*incrementRatio l d v + q*incrementRatio r d v}
  have hs : IsClosed S :=
    isClosed_le (hc b) ((continuous_const.mul (hc l)).add (continuous_const.mul (hc r)))
  have hi : Ico (0:ℝ) d ⊆ S := by
    intro v hv
    exact mix_inside hl hr hb hd.le hv.1
      (by linarith only [h₁,hv.2]) (by linarith only [h₂,hv.2])
      (by linarith only [h₃,hv.2]) hp hq hm he
  have hm' : d ∈ closure (Ico (0:ℝ) d) := by
    rw [closure_Ico hd.ne]
    exact ⟨hd.le,le_rfl⟩
  exact (closure_minimal hi hs) hm'

theorem increment_ends (hl : 0 < l) (hlt : l < r) (hd : 0 ≤ d) (h₂ : r+d ≤ 1)
    (hu : l ≤ b) (hv : b ≤ r) :
    incrementRatio b d d ≤ max (incrementRatio l d d) (incrementRatio r d d) := by
  let t := (b-l)/(r-l)
  have h : 0 < r-l := sub_pos.mpr hlt
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) h.le
  have ht' : t ≤ 1 := (div_le_one h).mpr (sub_le_sub_right hv l)
  have e : b = (1-t)*l+t*r := by
    unfold t
    field_simp
    ring
  have k := mix_closed hl (hl.trans hlt) (hl.trans_le hu) hd
    (by linarith only [hlt,h₂]) h₂
    (by linarith only [hv,h₂]) (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t) e
  let m := max (incrementRatio l d d) (incrementRatio r d d)
  exact k.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)).trans_eq
      (show (1-t)*m+t*m=m by ring))

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.priced_finite
#print axioms CQC.Cover.Readout.priced_val
#print axioms CQC.Cover.Readout.mix_inside
#print axioms CQC.Cover.Readout.mix_closed
#print axioms CQC.Cover.Readout.increment_ends
