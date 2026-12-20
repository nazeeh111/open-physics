import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Entropy at zero, the leading coefficient and its matching family.
All information quantities in these lemmas use natural logarithms. -/
noncomputable section
namespace CQC.Lift
open Real

def phi (t : ℝ) := -t * log t

def entropy (t : ℝ) := phi t + phi (1-t)

theorem phi_zero : phi 0 = 0 := by simp [phi]

theorem phi_le {x : ℝ} (h : 0 < x) : phi x ≤ 1-x := by
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ h.ne'] at h₁
  unfold phi
  linarith

theorem entropy_diff {e d : ℝ} (he : 0 ≤ e) (h : e ≤ d) (hd : d < 1) :
    entropy d - entropy e ≤ -(d-e)*log d + d := by
  have ht : 0 ≤ phi (1-e) := by
    unfold phi
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (log_nonpos (by linarith) (by linarith))
  have hu := phi_le (show 0 < 1-d by linarith)
  have hv : -e*log d ≤ phi e := by
    rcases he.eq_or_lt with he|he
    · rw [← he,phi_zero]
      simp
    · exact mul_le_mul_of_nonpos_left (log_le_log he h) (neg_nonpos.mpr he.le)
  unfold entropy
  rw [show phi d = -d*log d from rfl]
  linarith only [hu,ht,hv]

theorem uniform_lower {e d q G : ℝ}
    (he : 0 ≤ e) (h : e ≤ d) (hd : 0 < d) (hs : d < 1)
    (hq : 0 < q) (hu : q ≤ 1) (hg : (d-e)*log (q/d)-d*log 6 ≤ G) :
    entropy d - entropy e - G ≤ d*(1+log (6/q)) := by
  have h₀ := entropy_diff he h hs
  have h₁ := mul_nonpos_of_nonneg_of_nonpos he (log_nonpos hq.le hu)
  rw [log_div hq.ne' hd.ne'] at hg
  rw [log_div (by norm_num) hq.ne']
  linarith only [h₀,h₁,hg]

theorem matching_order {q d e : ℝ} (hq : q ≤ 1/2)
    (hd : d ≤ q/2) (he : e ≤ d) (hp : 0 ≤ e) :
    0 ≤ d-e ∧ e ≤ 1-q-d ∧ e ≤ q+(d-e) ∧
    d-e ≤ 1-d ∧ e ≤ 1-d ∧ (1-q-d)+(q+(d-e))+e = 1 := by
  constructor
  · exact sub_nonneg.mpr he
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · ring

theorem split_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    phi a + phi b - phi (a+b) = a*log ((a+b)/a)+b*log ((a+b)/b) := by
  unfold phi
  rw [log_div (add_pos ha hb).ne' ha.ne',log_div (add_pos ha hb).ne' hb.ne']
  ring

theorem ratio_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a*log ((a+b)/a) ≤ b := by
  have h := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (add_pos ha hb) ha)) ha.le
  rwa [mul_sub,mul_div_cancel₀ _ ha.ne',mul_one,add_sub_cancel_left] at h

theorem remainder {v d : ℝ} (hv : 0 < v) (hd : v ≤ d) :
    v*(1+log (3*d/(2*v))) ≤ d*(1+log (3/2)) := by
  have hp : 0 < d := hv.trans_le hd
  have hg := log_le_sub_one_of_pos (div_pos (hv.trans_le hd) hv)
  have h₁ := mul_le_mul_of_nonneg_left hg hv.le
  rw [mul_sub,mul_div_cancel₀ _ hv.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hd (log_nonneg (by norm_num : (1:ℝ) ≤ 3/2))
  rw [show 3*d/(2*v) = (3/2)*(d/v) by ring,log_mul (by norm_num) (by positivity)]
  linarith only [h₁,h₂]

theorem matching_small {v d q : ℝ} (hv : 0 ≤ v) (hd : v ≤ d)
    (hs : d ≤ q/2) (hp : 0 < d) :
    phi q + phi v - phi (q+v) ≤ v*log (q/d)+d*(1+log (3/2)) := by
  have hq : 0 < q := by linarith
  rcases hv.eq_or_lt with he|he
  · rw [← he,phi_zero,add_zero,add_zero,sub_self,zero_mul,zero_add]
    exact mul_nonneg hp.le (add_nonneg zero_le_one (log_nonneg (by norm_num)))
  rw [split_log hq he]
  have h₁ := ratio_le hq he
  have h₂ := mul_le_mul_of_nonneg_left
    (log_le_log (div_pos (add_pos hq he) he)
      (show (q+v)/v ≤ 3*q/(2*v) by
        apply (div_le_div_iff₀ he (by positivity)).mpr
        linarith only [mul_le_mul_of_nonneg_right (show 2*(q+v) ≤ 3*q by linarith) he.le])) he.le
  rw [show 3*q/(2*v)=q/d*(3*d/(2*v)) by field_simp; ring,
      log_mul (by positivity) (by positivity)] at h₂
  linarith only [h₁,h₂,remainder he hd]

theorem matching_bound {q d e G : ℝ}
    (hd : 0 < d) (he : 0 ≤ e) (hs : e ≤ d) (hq : d ≤ q/2)
    (hg : G ≤ phi q + phi (d-e) - phi (q+(d-e)) + d*log 3) :
    G ≤ (d-e)*log (q/d)+d*(1+log (9/2)) := by
  have hu := matching_small (sub_nonneg.mpr hs) (show d-e ≤ d by linarith) hq hd
  rw [show (9:ℝ)/2=(3/2)*3 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith only [hg,hu]

end CQC.Lift
