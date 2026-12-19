import CQC.HiddenPade

/-! Polynomial inputs to two weighted qubit comparisons.
The variable d is one minus the squared Bloch radius. -/

noncomputable section
namespace CQC.Hidden.Weights

def left (a b d : ℝ) := d*(1-a)*(pl d-b*ql d)
def slope (a b d : ℝ) :=
  (1-d)*((a+b)*(ql d-d*pl d)-(1-d)*pl d)
def h (a b d : ℝ) := left a b d + left b a d - slope a b d
def g (a b d : ℝ) := 4*left a b d*left b a d - h a b d^2

def Good (a b : ℝ) : Prop :=
  ∀ d : ℝ, 0 ≤ d → d ≤ 1 → 0 ≤ h a b d ∨ 0 ≤ g a b d

end CQC.Hidden.Weights
