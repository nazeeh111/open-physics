import CQC.StripReciprocal

/-! Average the affine reciprocal inequality in the parameter of
the inverse hyperbolic tangent. All denominators are positive. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.MomentLift CQC.Hidden MeasureTheory
set_option maxHeartbeats 3400000

theorem avg_pair {a b c : UnitParam → ℝ} {p q : ℝ}
    (ha : Integrable a law) (hb : Integrable b law) (hc : Integrable c law)
    (h : ∀ t, c t ≤ p*a t + q*b t) :
    (∫ t, c t ∂law) ≤ p*(∫ t, a t ∂law)+q*(∫ t, b t ∂law) := by
  have l := ha.const_mul p
  have r := hb.const_mul q
  have v := integral_mono hc (l.add r) (show c ≤ (fun t => p*a t)+(fun t => q*b t) from h)
  change (∫ t, c t ∂law) ≤ (∫ t, p*a t + q*b t ∂law) at v
  rw [integral_add l r,integral_const_mul,integral_const_mul] at v
  exact v

def density (b d v : ℝ) (t : UnitParam) :=
  (1/(b*(b+d))) * (1/(1-t.val^2*(b+v)))

variable {l r b d v p q : ℝ}

theorem denom_pos (hb : 0 < b) (hv : 0 ≤ v) (hs : b+v < 1) (t : UnitParam) :
    0 < 1-t.val^2*(b+v) := by
  have h : t.val^2 ≤ 1 := by simpa using pow_le_pow_left₀ t.property.1 t.property.2 2
  exact sub_pos.mpr ((mul_le_of_le_one_left (by positivity : 0 ≤ b+v) h).trans_lt hs)

theorem density_finite (hb : 0 < b) (d : ℝ) (hv : 0 ≤ v) (hs : b+v < 1) :
    Integrable (density b d v) law := by
  have h : Continuous (fun t : UnitParam => 1/(1-t.val^2*(b+v))) :=
    continuous_const.div (by fun_prop) (fun t => (denom_pos hb hv hs t).ne')
  have g : Continuous (density b d v) := continuous_const.mul h
  exact g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem density_val (b d : ℝ) {v : ℝ} (hv : 0 ≤ b+v) (hs : b+v < 1) :
    (∫ t, density b d v t ∂law) = (1/(b*(b+d))) * f (b+v) := by
  have h := integral_H (s := Real.sqrt (b+v)) (by rwa [Real.sq_sqrt hv])
  rw [Real.sq_sqrt hv] at h
  unfold density f
  rw [integral_const_mul,unit_integral (fun t => 1/(1-t^2*(b+v))),h]

theorem density_mix (hl : 0 < l) (hr : 0 < r) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (h₁ : l+v < 1) (h₂ : r+v < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : p+q = 1) (he : b=p*l+q*r) (t : UnitParam) :
    density b d v t ≤ p*density l d v t + q*density r d v t := by
  have h := reciprocal_mix hl (show 0 < l+d by positivity) (denom_pos hl hv h₁ t)
    hr (show 0 < r+d by positivity) (denom_pos hr hv h₂ t) hp hq hm
  have e : p*(l+d)+q*(r+d) = b+d := by
    rw [he]
    linear_combination d*hm
  have g : p*(1-t.val^2*(l+v))+q*(1-t.val^2*(r+v)) = 1-t.val^2*(b+v) := by
    rw [he]
    linear_combination (1-t.val^2*v)*hm
  rw [← he,e,g] at h
  unfold density
  simp only [div_mul_div_comm,one_mul]
  exact h

theorem slope_mix (hl : 0 < l) (hr : 0 < r) (hb : 0 < b)
    (hd : 0 ≤ d) (hv : 0 ≤ v) (h₁ : l+v < 1) (h₂ : r+v < 1) (h₃ : b+v < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : p+q = 1) (he : b=p*l+q*r) :
    1/(b*(b+d))*f (b+v) ≤
    p*(1/(l*(l+d))*f (l+v)) + q*(1/(r*(r+d))*f (r+v)) := by
  have h := avg_pair (density_finite hl d hv h₁) (density_finite hr d hv h₂)
    (density_finite hb d hv h₃) (density_mix hl hr hd hv h₁ h₂ hp hq hm he)
  rw [density_val b d (by positivity) h₃,density_val l d (by positivity) h₁,
    density_val r d (by positivity) h₂] at h
  exact h

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.avg_pair
#print axioms CQC.Cover.Readout.denom_pos
#print axioms CQC.Cover.Readout.density_finite
#print axioms CQC.Cover.Readout.density_val
#print axioms CQC.Cover.Readout.density_mix
#print axioms CQC.Cover.Readout.slope_mix
