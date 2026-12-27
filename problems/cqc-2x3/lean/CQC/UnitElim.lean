import CQC.UnitFirst
import CQC.UnitScale

/-! Eliminate all divisions by x from the trial matrices and
the three bordered rows. The equations use x > 0 only when
cancelling a common factor against its inverse. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Raw
open CQC.Cover.MomentBlock CQC.Testing.Trial

def backForm (m : Data ℝ) (x μ ν P Y U : ℝ) :=
  initial (Layout.flip coord) m m.h μ (x*ν) P Y U x 1

def backRow (m : Data ℝ) (x z b μ ν : ℝ) :=
  direction (Layout.flip coord) m m.h μ (x*ν)
    (z*(b+m.h*Vertical.W (z^2) (x^2))) b z 1 (d x) (e x) x

theorem cancel {E : Type} [AddCommGroup E] [Module ℝ E] {x : ℝ} (hx : 0 < x)
    (v : E) : x⁻¹ • x • v = v := by
  rw [smul_smul,inv_mul_cancel₀ hx.ne',one_smul]

variable {x : ℝ} (hx : 0 < x) {p : Params}
include hx

theorem t_form (p : Params) (z : ℝ) (a : Atom) :
    (tailCase p x z a).A =
    backForm (tailMoment p) x (p 19) 0 (p 21) (p 22) (p 23) -
    (tailWeight x z a.θ (p 2) (p 1)*(107/500)) • squareForm (coord 0) := by
  have hp : 0 < (tailMoment p).h := zero_lt_one
  have he := reverse_initial (Layout.flip coord) hp x z (p 20) (p 19) 0 (p 21) (p 22) (p 23)
  change (tailTrial p x z).initialForm (Layout.flip coord) 1 x x =
    x^2 • backForm (tailMoment p) x (p 19) 0 (p 21) (p 22) (p 23) at he
  dsimp only [tailCase]
  rw [he,mul_comm (_*(107/500)) (x^2),mul_smul,← smul_sub,cancel (sq_pos_of_pos hx)]

theorem t_row (p : Params) (z : ℝ) (a : Atom) :
    (tailCase p x z a).H = backRow (tailMoment p) x z (p 20) (p 19) 0 := by
  have hp : 0 < (tailMoment p).h := zero_lt_one
  have he := reverse_direction (Layout.flip coord) hp x z (p 20) (p 19) 0 (p 21) (p 22) (p 23)
  change (tailTrial p x z).trialRow (Layout.flip coord) 1 x z x =
    x • backRow (tailMoment p) x z (p 20) (p 19) 0 at he
  dsimp only [tailCase,reverseVector]
  rw [he,cancel hx]

theorem u_form (hp : 0 < p 0) (hk : 0 < 2-p 0) (z : ℝ) (a : Atom) :
    (freeCase p x z a).A = frontForm p a x z +
      backForm (secondMoment p) x (p 42) (Vertical.c*p 38/2) (p 44) (p 45) (p 46) := by
  have ht : 0 < (secondMoment p).h := hk
  have he := reverse_initial (Layout.flip coord) ht x z (p 43) (p 42)
    (Vertical.c*p 38/2) (p 44) (p 45) (p 46)
  change (secondTrial p x z).initialForm (Layout.flip coord) 1 x x =
    x^2 • backForm (secondMoment p) x (p 42) (Vertical.c*p 38/2) (p 44) (p 45) (p 46) at he
  dsimp only [freeCase]
  rw [front_initial hp,he,show (firstTrial p x z a).h = p 0 by rfl,add_assoc,
    add_sub_cancel_left,← smul_add,cancel (sq_pos_of_pos hx)]

theorem u_first (hp : 0 < p 0) (z : ℝ) (a : Atom) :
    firstVector (firstTrial p x z a) x z = frontRow p a x z := by
  rw [firstVector,front_direction hp,show (firstTrial p x z a).h = p 0 by rfl,
    add_sub_cancel_left,cancel (sq_pos_of_pos hx)]

theorem u_second (hk : 0 < 2-p 0) (z : ℝ) :
    reverseVector (secondTrial p x z) x z =
      backRow (secondMoment p) x z (p 43) (p 42) (Vertical.c*p 38/2) := by
  have ht : 0 < (secondMoment p).h := hk
  have he := reverse_direction (Layout.flip coord) ht x z (p 43) (p 42)
    (Vertical.c*p 38/2) (p 44) (p 45) (p 46)
  change (secondTrial p x z).trialRow (Layout.flip coord) 1 x z x =
    x • backRow (secondMoment p) x z (p 43) (p 42) (Vertical.c*p 38/2) at he
  rw [reverseVector,he,cancel hx]

end CQC.Cover.Boxes.Recorded.Raw
