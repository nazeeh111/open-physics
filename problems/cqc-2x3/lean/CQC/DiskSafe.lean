import CQC.DiskFrame

/-! Rational sufficient tests for a quadratic on the disk. The signs
are recomputed even when the proof input suggests an endpoint or a
multiplier. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid

def one := J.point unit

theorem one_ok (w : Point) : one.Has w 1 := by
  simpa only [val_unit] using J.exact_point unit w

inductive Rule where
  | schur (m : ℤ)
  | length
  | right
  | left
  | constant

namespace Rule

def check (p a u v : J) : Rule → Bool
  | .schur m =>
    let t := J.point m
    let z := v-t*(one-p)
    decide (0 ≤ m) && certified (a+t) && certified z && certified ((a+t)*z-square u)
  | .length => certified a && certified v && certified (square v-square two*square u*(one-p))
  | .right => certified a && certified (u-a) && certified (v+a-two*u)
  | .left => certified a && certified (one-one-(u+a)) && certified (v+a+two*u)
  | .constant => certified a && certified (v-two*u) && certified (v+two*u)

variable {p a u v : J} {w : Point} {x y z t : ℝ} {r : Rule}

theorem sound (hw : w.Inside) (hp : p.Has w x) (ha : a.Has w y)
    (hu : u.Has w z) (hv : v.Has w t) (h : check p a u v r = true) :
    Safe x y z t := by
  have d := (one_ok w).sub hp
  have e := (two_ok w).mul hw hu
  cases r <;> simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  case schur m =>
    have k := J.exact_point m w
    have l := ha.add k
    have g := hv.sub (k.mul hw d)
    exact .schur (val m) (val_nonneg h.1.1.1) (nn hw l h.1.1.2)
      (nn hw g h.1.2) (compare hw (square_ok hw hu) (l.mul hw g) h.2)
  case length =>
    have k := compare hw (((square_ok hw (two_ok _)).mul hw (square_ok hw hu)).mul hw d)
      (square_ok hw hv) h.2
    rw [show (2:ℝ)^2 = 4 by norm_num] at k
    exact .length (nn hw ha h.1.1) (nn hw hv h.1.2) k
  case right =>
    have a₀ := nn hw ha h.1.1
    have e₀ := compare hw ha hu h.1.2
    apply Safe.endpoint a₀
    · exact e₀.trans (le_abs_self _)
    rw [abs_of_nonneg (a₀.trans e₀)]
    exact compare hw e (hv.add ha) h.2
  case left =>
    have a₀ := nn hw ha h.1.1
    have b₀ := nn hw (((one_ok w).sub (one_ok w)).sub (hu.add ha)) h.1.2
    have c₀ := nn hw ((hv.add ha).add e) h.2
    have hz : z ≤ 0 := by linarith only [a₀,b₀]
    apply Safe.endpoint a₀ <;> rw [abs_of_nonpos hz] <;> linarith only [b₀,c₀]
  case constant =>
    have he := compare hw e hv h.1.2
    have hf := nn hw (hv.add e) h.2
    apply Safe.constant (nn hw ha h.1.1)
    rcases le_total 0 z with hz|hz
    · rwa [abs_of_nonneg hz]
    rw [abs_of_nonpos hz]
    linarith only [hf]

end Rule
end CQC.Cover.Vertical.Arithmetic
