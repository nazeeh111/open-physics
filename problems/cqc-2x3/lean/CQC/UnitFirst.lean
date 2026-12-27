import CQC.RawPlan
import CQC.UnitPlan

/-! Subtract the leading square and leading row before removing
the two powers of the smaller qubit mean in the forward trial. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Raw
open CQC.Cover.MomentBlock CQC.Testing.Trial

def front (p : Params) (m : Atom) :=
  (p 20+2*p 8/3)*Vertical.c/2 - m.D 1 2

def frontForm (p : Params) (m : Atom) (x z : ℝ) :=
  initial coord (firstMoment p m) 0 (p 39) (p 40) (p 41) (x*(Vertical.c*p 38)) 0 z z

def frontRow (p : Params) (m : Atom) (x z : ℝ) :=
  direction coord (firstMoment p m) 0 (p 39) (p 40)
    (front p m+p 0*z*Vertical.W (x^2) (z^2)) (front p m) 1 z (d z) (e z) 1

variable {p : Params} (hp : 0 < p 0)
include hp

theorem front_initial (m : Atom) (x z : ℝ) :
    (firstTrial p x z m).initialForm coord x 1 z =
    p 0 • squareForm (coord 1) + x^2 • frontForm p m x z := by
  have ph : 0 < (firstMoment p m).h := hp
  rw [firstTrial,start_eq _ ph]
  simp only [frontForm,start,initial,firstScores,twist,scale0,scale1,scale2,scale3,
    square_scale,cross_first,cross_scale,show (firstMoment p m).h = p 0 by rfl]
  module

theorem front_direction (m : Atom) (x z : ℝ) :
    (firstTrial p x z m).trialRow coord x 1 x z =
    p 0 • coord 1 + x^2 • frontRow p m x z := by
  have ph : 0 < (firstMoment p m).h := hp
  rw [firstTrial,part_eq _ ph]
  simp only [frontRow,front,part,direction,firstScores,odd,scale0,scale1,scale2,scale3,
    show (firstMoment p m).h = p 0 by rfl]
  module

end CQC.Cover.Boxes.Recorded.Raw
