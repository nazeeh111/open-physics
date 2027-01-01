import CQC.EdgeLog
import CQC.PlaneCost
import CQC.TwoSignals

/-! A direct enclosure for the difference of the two endpoint values.
All displayed decimals are represented by ratios of integers. The two
logarithm bounds reduce to the finite series with remainder in CoverLog.
Only positive logarithm arguments occur in the four enclosures. -/
noncomputable section
namespace CQC.TwoSignals.Interval
open CQC.MomentLift CQC.Hidden CQC.Cover CQC.Cover.Numerics
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768

/-- The bounds on the product of the two radii used throughout. -/
def radiusBand (w : ℝ) : Prop :=
  4600878285718/10000000000000 < w ∧ w < 4600878285720/10000000000000

theorem radius {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u^2 = 2439/10000) (ht : v^2 = 8679/10000) : radiusBand (u*v) := by
  have sq : (u*v)^2 = 2439/10000 * (8679/10000) := by rw [mul_pow,hs,ht]
  have hn := mul_nonneg hu hv
  constructor <;> nlinarith only [sq,hn]

/-- Enclose the value at an unknown radius by two rational evaluations. -/
theorem enclose {s a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hlo : a^2 < s) (hhi : s < b^2) (hp : 0 ≤ b)
    (hc : c < 2*g a) (hd : 2*g b < d) :
    c < energy s ∧ energy s < d := by
  have hs : 0 ≤ s := (sq_nonneg a).trans hlo.le
  have he := Real.sq_sqrt hs
  have hroot := Real.sqrt_nonneg s
  have hl : a ≤ Real.sqrt s := by nlinarith only [he,hroot,hlo,ha]
  have hu : Real.sqrt s ≤ b := by nlinarith only [he,hroot,hhi,hp]
  exact ⟨hc.trans_le (mul_le_mul_of_nonneg_left (Plane.g_increases ha hl (hu.trans hb))
    (by norm_num)), lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Plane.g_increases hroot hu hb)
    (by norm_num)) hd⟩

theorem logarithm :
    693147180559/1000000000000 < Real.log 2 ∧
    Real.log 2 < 693147180560/1000000000000 := by
  have l := Edge.log_lower (x := ⟨1,3,by decide⟩) (k := 1)
    (y := ⟨693147180559,2000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
  have h := Edge.log_upper (x := ⟨1,3,by decide⟩) (k := 1)
    (y := ⟨693147180560,2000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at l h ⊢
  exact ⟨l,h⟩

theorem large {w : ℝ} (hw : radiusBand w) :
    72530527245/100000000000 < energy ((8041/10000 + w)/2) ∧
    energy ((8041/10000 + w)/2) < 72530527248/100000000000 := by
  apply enclose (a := 795043341134/1000000000000) (b := 795043341139/1000000000000)
    (by norm_num) (by norm_num) (by linarith only [hw.1,hw.2])
    (by linarith only [hw.1,hw.2]) (by norm_num)
  · have ha := Edge.log_lower (x := ⟨795043341134,2795043341134,by decide⟩) (k := 0)
      (y := ⟨5850291671269,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    have hb := Edge.log_upper (x := ⟨795043341134,1204956658866,by decide⟩) (k := 2)
      (y := ⟨15849567423623,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    norm_num [Fr.val] at ha hb
    unfold g
    rw [show (1-795043341134/1000000000000:ℝ) = (1000000000000/204956658866)⁻¹ by norm_num,Real.log_inv,
      show (1+795043341134/1000000000000:ℝ) = 1795043341134/1000000000000 by norm_num]
    linarith only [ha,hb]
  · have ha := Edge.log_upper (x := ⟨795043341139,2795043341139,by decide⟩) (k := 0)
      (y := ⟨5850291671304,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    have hb := Edge.log_lower (x := ⟨795043341139,1204956658861,by decide⟩) (k := 2)
      (y := ⟨15849567423860,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    norm_num [Fr.val] at ha hb
    unfold g
    rw [show (1-795043341139/1000000000000:ℝ) = (1000000000000/204956658861)⁻¹ by norm_num,Real.log_inv,
      show (1+795043341139/1000000000000:ℝ) = 1795043341139/1000000000000 by norm_num]
    linarith only [ha,hb]

theorem largeThird {w : ℝ} (hw : radiusBand w) :
    21880166734/100000000000 < energy ((8041/10000 + w)/6) ∧
    energy ((8041/10000 + w)/6) < 21880166737/100000000000 := by
  apply enclose (a := 459018487020/1000000000000) (b := 459018487025/1000000000000)
    (by norm_num) (by norm_num) (by linarith only [hw.1,hw.2])
    (by linarith only [hw.1,hw.2]) (by norm_num)
  · have ha := Edge.log_lower (x := ⟨459018487020,2459018487020,by decide⟩) (k := 0)
      (y := ⟨3777639404813,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    have hb := Edge.log_upper (x := ⟨459018487020,1540981512980,by decide⟩) (k := 0)
      (y := ⟨6143701726607,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    norm_num [Fr.val] at ha hb
    unfold g
    rw [show (1-459018487020/1000000000000:ℝ) = (1000000000000/540981512980)⁻¹ by norm_num,Real.log_inv,
      show (1+459018487020/1000000000000:ℝ) = 1459018487020/1000000000000 by norm_num]
    linarith only [ha,hb]
  · have ha := Edge.log_upper (x := ⟨459018487025,2459018487025,by decide⟩) (k := 0)
      (y := ⟨3777639404854,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    have hb := Edge.log_lower (x := ⟨459018487025,1540981512975,by decide⟩) (k := 0)
      (y := ⟨6143701726693,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    norm_num [Fr.val] at ha hb
    unfold g
    rw [show (1-459018487025/1000000000000:ℝ) = (1000000000000/540981512975)⁻¹ by norm_num,Real.log_inv,
      show (1+459018487025/1000000000000:ℝ) = 1459018487025/1000000000000 by norm_num]
    linarith only [ha,hb]

theorem small {w : ℝ} (hw : radiusBand w) :
    17731142377/100000000000 < energy ((8041/10000 - w)/2) ∧
    energy ((8041/10000 - w)/2) < 17731142380/100000000000 := by
  apply enclose (a := 414736163979/1000000000000) (b := 414736163984/1000000000000)
    (by norm_num) (by norm_num) (by linarith only [hw.1,hw.2])
    (by linarith only [hw.1,hw.2]) (by norm_num)
  · have ha := Edge.log_lower (x := ⟨414736163979,2414736163979,by decide⟩) (k := 0)
      (y := ⟨3469430571577,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    have hb := Edge.log_upper (x := ⟨414736163979,1585263836021,by decide⟩) (k := 0)
      (y := ⟨5356925316761,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    norm_num [Fr.val] at ha hb
    unfold g
    rw [show (1-414736163979/1000000000000:ℝ) = (1000000000000/585263836021)⁻¹ by norm_num,Real.log_inv,
      show (1+414736163979/1000000000000:ℝ) = 1414736163979/1000000000000 by norm_num]
    linarith only [ha,hb]
  · have ha := Edge.log_upper (x := ⟨414736163984,2414736163984,by decide⟩) (k := 0)
      (y := ⟨3469430571620,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    have hb := Edge.log_lower (x := ⟨414736163984,1585263836016,by decide⟩) (k := 0)
      (y := ⟨5356925316839,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    norm_num [Fr.val] at ha hb
    unfold g
    rw [show (1-414736163984/1000000000000:ℝ) = (1000000000000/585263836016)⁻¹ by norm_num,Real.log_inv,
      show (1+414736163984/1000000000000:ℝ) = 1414736163984/1000000000000 by norm_num]
    linarith only [ha,hb]

theorem smallThird {w : ℝ} (hw : radiusBand w) :
    5789621819/100000000000 < energy ((8041/10000 - w)/6) ∧
    energy ((8041/10000 - w)/6) < 5789621822/100000000000 := by
  apply enclose (a := 239448035915/1000000000000) (b := 239448035920/1000000000000)
    (by norm_num) (by norm_num) (by linarith only [hw.1,hw.2])
    (by linarith only [hw.1,hw.2]) (by norm_num)
  · have ha := Edge.log_lower (x := ⟨239448035915,2239448035915,by decide⟩) (k := 0)
      (y := ⟨2146661481892,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    have hb := Edge.log_upper (x := ⟨239448035915,1760551964085,by decide⟩) (k := 0)
      (y := ⟨2737108407746,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    norm_num [Fr.val] at ha hb
    unfold g
    rw [show (1-239448035915/1000000000000:ℝ) = (1000000000000/760551964085)⁻¹ by norm_num,Real.log_inv,
      show (1+239448035915/1000000000000:ℝ) = 1239448035915/1000000000000 by norm_num]
    linarith only [ha,hb]
  · have ha := Edge.log_upper (x := ⟨239448035920,2239448035920,by decide⟩) (k := 0)
      (y := ⟨2146661481939,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    have hb := Edge.log_lower (x := ⟨239448035920,1760551964080,by decide⟩) (k := 0)
      (y := ⟨2737108407805,20000000000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
    norm_num [Fr.val] at ha hb
    unfold g
    rw [show (1-239448035920/1000000000000:ℝ) = (1000000000000/760551964080)⁻¹ by norm_num,Real.log_inv,
      show (1+239448035920/1000000000000:ℝ) = 1239448035920/1000000000000 by norm_num]
    linarith only [ha,hb]

/-- The endpoints have different qubit overlaps. The common label and
the two measured informations cancel before the bounds are used. -/
theorem comparison {w : ℝ} (hw : radiusBand w) :
    279225257/1000000000 <
      information (1/2) ((8041/10000-w)/2) - information (1/2) ((8041/10000+w)/2) ∧
      information (1/2) ((8041/10000-w)/2) - information (1/2) ((8041/10000+w)/2) <
        279225258/1000000000 := by
  rw [difference,lt_div_iff₀ (by positivity : (0:ℝ)<2*Real.log 2),
    div_lt_iff₀ (by positivity : (0:ℝ)<2*Real.log 2)]
  rw [show (2*(1/2:ℝ)-1)^2 = 0 by norm_num, show 4*(1/2:ℝ)*(1-1/2) = 1 by norm_num]
  unfold change
  simp only [one_mul,zero_add]
  rw [show (8041/10000+w)/2/3 = (8041/10000+w)/6 by ring,
      show (8041/10000-w)/2/3 = (8041/10000-w)/6 by ring]
  obtain ⟨l₁,l₂⟩ := large hw
  obtain ⟨r₁,r₂⟩ := largeThird hw
  obtain ⟨s₁,s₂⟩ := small hw
  obtain ⟨t₁,t₂⟩ := smallThird hw
  constructor
  · linarith only [l₁,r₂,s₂,t₁,logarithm.2]
  · linarith only [l₂,r₁,s₁,t₂,logarithm.1]

end CQC.TwoSignals.Interval
#print axioms CQC.TwoSignals.Interval.radius
#print axioms CQC.TwoSignals.Interval.enclose
#print axioms CQC.TwoSignals.Interval.logarithm
#print axioms CQC.TwoSignals.Interval.large
#print axioms CQC.TwoSignals.Interval.largeThird
#print axioms CQC.TwoSignals.Interval.small
#print axioms CQC.TwoSignals.Interval.smallThird
#print axioms CQC.TwoSignals.Interval.comparison
