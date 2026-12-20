import CQC.TwinPencil
import Mathlib.Tactic.FieldSimp

/-! Real algebra of the compressed pair and the angular calculation. -/
noncomputable section
namespace CQC.Flag.Angle

def k (t : ℝ) := 3/(3+t)
def l (t : ℝ) := t/(1+t)
def d (t : ℝ) := 3/((3+t)*(1+t))

theorem gap_parameter {t : ℝ} (ht : 0 ≤ t) :
    (2-k t-l t) = d t*(1+t^2/3+2*t/3) := by
  have a : 0 < 1+t := by linarith
  have b : 0 < 3+t := by linarith
  unfold k l d
  field_simp
  ring

theorem ray_equations {t : ℝ} (ht : 0 ≤ t) :
    k t*(1+t/3)=1 ∧ l t*(1+t)=t ∧ k t*l t*(2/3)=k t+l t-1 := by
  have a : 0 < 1+t := by linarith
  have b : 0 < 3+t := by linarith
  unfold k l
  constructor
  · field_simp
  · constructor <;> field_simp
    ring

theorem reverse_square {u v w : ℝ} (hw : u-v ≤ w) (hw' : v-u ≤ w) :
    (u-v)^2 ≤ w^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hw')]

theorem projection_bound {sq eig top loss n : ℝ}
    (he : eig ≤ 1) (ht : top ≤ eig+(1-eig)*(1-sq))
    (hs : loss ≤ sq*n) (hn : 0 < n) :
    top+(1-eig)/n*loss ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mpr hs) (sub_nonneg.mpr he)
  rw [show (1-eig)/n*loss=(1-eig)*(loss/n) by ring]
  linarith

theorem pair_bound {r s u v : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : u^2/r+v^2/s < 1) : (u+v)^2 < r+s := by
  have h1 : (u+v)^2 ≤ (u^2/r+v^2/s)*(r+s) := by
    field_simp
    rw [le_div_iff₀ (mul_pos hr hs)]
    nlinarith [sq_nonneg (u*s-v*r)]
  have h2 := mul_lt_mul_of_pos_right h (add_pos hr hs)
  rw [one_mul] at h2
  exact h1.trans_lt h2

def form (A C B u v : ℝ) := A+C*(u+v)+B*u*v

theorem bernstein (A C B x y r : ℝ) :
    form A C B ((1-r)*x+r*y) ((1-r)*x+r*y) =
      (1-r)^2*form A C B x x+2*r*(1-r)*form A C B x y+r^2*form A C B y y := by
  unfold form
  ring

theorem throughout {A C B x y t : ℝ} (hx : x ≤ t) (hy : t ≤ y)
    (h0 : 0 ≤ form A C B x x) (h1 : 0 ≤ form A C B x y) (h2 : 0 ≤ form A C B y y) :
    0 ≤ form A C B t t := by
  rcases (hx.trans hy).eq_or_lt with e|h
  · have et : t = x := by linarith
    rwa [et]
  let r := (t-x)/(y-x)
  have hxy : 0 < y-x := by linarith
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hx) hxy.le
  have hs : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hxy).mpr (by linarith))
  have ea : (1-r)*x+r*y=t := by
    dsimp [r]
    field_simp
    ring
  have E := bernstein A C B x y r
  rw [ea] at E
  rw [E]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h0)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) hs) h1))
    (mul_nonneg (sq_nonneg _) h2)

theorem radial {A C B p q t s : ℝ} (hs : 0 ≤ s)
    (hc : 0 ≤ form (A-p^2) (C-p*q) (B-q^2) t t)
    (hf : s*form A C B t t < 1) :
    s*(p+q*t)^2 < 1 := by
  unfold form at *
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hs) hf

theorem square_lift {a b c : ℝ} (hb : 0 ≤ b)
    (hc : c < a ∨ (c-a)^2 < b^2) : c ≤ a+b := by
  rcases hc with h|h
  · linarith
  · by_contra! H
    nlinarith [mul_pos (show 0 < c-a-b by linarith) (show 0 < c-a+b by linarith)]

theorem volume {r b : ℝ} (hr : 54*r < (1:ℝ)/5) (hb : b ≤ 9*3*(2*r)) :
    4/5 < 1-b := by linarith

end CQC.Flag.Angle
