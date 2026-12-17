import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Scalar identities for the covariance test with a flag.
The geometric and interpolation inequalities are separate inputs. -/

noncomputable section
namespace CQC.Flag

/-- The proportions of the two atoms in the complement are 1−k and k.
A weighted sum of two quadratic remainders gives the average with the
two weights exchanged. -/
theorem extra_term (a b u v m k w : ℝ) (hk : k ≠ 0)
    (hk' : 1-k ≠ 0) (hw : w ≠ 0) (hm : m=(1-k)*u+k*v) :
    w*((1-k)*a*(u-m)^2 + k*b*(v-m)^2) =
    (k*a+(1-k)*b)*(w*(1-k)*(u-m))^2 / (w*k*(1-k)) := by
  rw [hm]
  field_simp
  ring

theorem psd {a b c : ℝ} (ha : 0 < a) (h : 0 ≤ a*b-c^2) (x y : ℝ) :
    0 ≤ a*x^2+2*c*x*y+b*y^2 := by
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [sq_nonneg (a*x+c*y),mul_nonneg h (sq_nonneg y)]

/-- The one-sided test uses a nonnegative multiplier for the extra
penalty. The assumptions here concern a single direction. -/
theorem nonnegative_multiplier {B k d e t c x y : ℝ}
    (hB : 0 ≤ B) (hk : 0 ≤ k) (hd : 0 < d)
    (he : 0 ≤ e) (ht : c ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ B*k*(e*x+(t-c)*y)/d := by
  have h := sub_nonneg.mpr ht
  positivity

theorem positive_part {B w h : ℝ} (y : ℝ)
    (hB : 0 < B) (hw : 0 < w) (hh : 0 ≤ h) :
    2*h*y - w*h^2/B ≤ B*(max y 0)^2/w := by
  have l := mul_le_mul_of_nonneg_left (le_max_left y 0)
    (show 0 ≤ 2*h by positivity)
  apply le_trans (sub_le_sub_right l _)
  rw [le_div_iff₀ hw, sub_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ hB]
  linarith only [sq_nonneg (B*max y 0-w*h)]

def det (p t s e f c A B : ℝ) :=
  let W := 1-s*p
  let U := p*W
  let r := c-s*p*t
  let a := (1-p)*U*f
  let b := a+(1-s)*p*((t-c)^2-e*f)
  let d := (1-p)*(U*f+r^2-e*f)
  let g := d+b-a-(1-s)*e*W*t^2
  a+B*b-A*(d+B*g)

/-- The rank-one update leaves the determinant affine in its coefficient. -/
theorem rank_one (a f c e v R : ℝ) :
    (a+R*e^2)*(f+R*v^2)-(-c+R*e*v)^2 =
    a*f-c^2+R*(a*v^2+f*e^2+2*c*e*v) := by
  ring

private theorem expanded (p t s e f c A B k : ℝ)
    (hk : k*(1-s*p)=1-s) :
    let U := p*(1-s*p)
    let r := c-s*p*t
    let d := (1-p)*(1+B)-B*k*e
    let a := U-A*U+A*e
    d*(a*f-A*r^2)+B*k*(a*(t-c)^2+A*f*e^2+2*A*r*e*(t-c)) =
      det p t s e f c A B := by
  dsimp [det]
  linear_combination B*((1-A)*p*((t-c)^2-e*f)+A*e*(1-s*p)*t^2) * hk

/-- A direct identity with the determinant of the two-by-two difference
in the paper. All divisions require the nonvanishing hypotheses. -/
theorem determinant {p t s e f c A B k d R : ℝ}
    (hA : A ≠ 0) (hd : d ≠ 0) (hk : k*(1-s*p)=1-s)
    (hD : (1-p)*(1+B)-B*k*e = d) (hR : B*k/d=R) :
    let U := p*(1-s*p)
    let r := c-s*p*t
    A*d*((U/A-(U-e)+R*e^2)*(f+R*(t-c)^2)-(-r+R*e*(t-c))^2) =
      det p t s e f c A B := by
  intro U r
  rw [rank_one (U/A-(U-e)) f r e (t-c) R, ← hR, ← expanded p t s e f c A B k hk]
  rw [hD]
  change _ = d*((U-A*U+A*e)*f-A*r^2) +
    B*k*((U-A*U+A*e)*(t-c)^2+A*f*e^2+2*A*r*e*(t-c))
  field_simp
  ring

end CQC.Flag
