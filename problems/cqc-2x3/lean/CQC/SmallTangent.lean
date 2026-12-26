import CQC.SmallPrice
import CQC.SmallControl
import CQC.SmallMargin
import CQC.HiddenSupport

/-! The reciprocal support, with the four sign choices handled
without changing either measurement frame. A product inequality
suffices and avoids division at a zero mean. -/
noncomputable section
namespace CQC.Small
open CQC.Hidden

theorem support_pos {x z u v : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hx1 : x ≤ 1/5) (hz1 : z ≤ 1/5) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u^2+v^2 < 1) :
    M (17/20) x z ^ 2 ≤
    M (17/20) u v * (M (17/20) x z - (m x z*(u-x)+n x z*(v-z))) := by
  have hd : x^2+z^2 < 1 := by
    linarith only [pow_le_pow_left₀ hx hx1 2,pow_le_pow_left₀ hz hz1 2]
  have h := estimates hx hz hx1 hz1 hu
  have hp := strict_margin h hu hv he (lower_base hx hz hd)
  have ht := integrated hx hz hu hv hd he
  have hc := price_eta h (u-x) (v-z)
    (E := M (17/20) u v-M (17/20) x z-(m x z*(u-x)+n x z*(v-z)))
    (by linarith only [ht])
  exact product_support rfl hc.1 hc.2 hp

def signed (x b : ℝ) := if x < 0 then -b else b

theorem signed_bound (x u : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    signed x b*(u-x) ≤ b*(|u|-|x|) := by
  unfold signed
  split
  next h =>
    rw [abs_of_neg h]
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs u) hb]
  next h =>
    rw [abs_of_nonneg (le_of_not_gt h)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (le_abs_self u) le_rfl) hb

theorem M_abs (x z : ℝ) : M (17/20) |x| |z| = M (17/20) x z := by simp only [M,sq_abs]

theorem local_support {x z : ℝ} (hx : |x| ≤ 1/5) (hz : |z| ≤ 1/5) :
    ∃ a b : ℝ, ∀ u v : ℝ, u^2+v^2 < 1 →
      M (17/20) x z ^ 2 ≤ M (17/20) u v * (M (17/20) x z - (a*(u-x)+b*(v-z))) := by
  have h := estimates (abs_nonneg x) (abs_nonneg z) hx hz (le_rfl : (0:ℝ) ≤ 0)
  have hm : 0 ≤ m |x| |z| := by linarith only [h.loX,abs_nonneg x]
  have hn : 0 ≤ n |x| |z| := by linarith only [h.loZ,abs_nonneg z]
  refine ⟨signed x (m |x| |z|),signed z (n |x| |z|),fun u v he => ?_⟩
  have ha := support_pos (abs_nonneg x) (abs_nonneg z) hx hz (abs_nonneg u) (abs_nonneg v)
    (by simpa only [sq_abs] using he)
  rw [M_abs,M_abs] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (add_le_add (signed_bound x u hm) (signed_bound z v hn)) _)
    (M_pos (by norm_num) he).le)

end CQC.Small
