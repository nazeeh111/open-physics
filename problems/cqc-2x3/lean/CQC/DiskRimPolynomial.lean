import CQC.VerticalCertified

/-! Denominator-free arithmetic for the high-coordinate tangent.
The determinant test permits a vanishing slope increment or vanishing
trial score. All expressions here are polynomial. -/
noncomputable section
namespace CQC.Cover.Vertical.Rim
open CQC.Cover

def score (X x m q : ℝ) := X*m+q*(x-X)
def price (s w m d h y : ℝ) := s*m-(d-m)*(w-s)-s*(h-m)*(y^2-1)

def lower (X x m d q p : ℝ) :=
  let b := score X x m q
  X^2*(m^2*(2*q-p)-m*q^2)+(d-m)*(b^2+2*X*q*(b+X*m))

def cross (X x m q : ℝ) :=
  -X*m^2+q*(score X x m q+X*m)

def Test (X x m d h q p : ℝ) :=
  0 ≤ lower X x m d q p ∧
    X^2*(h-m)*(cross X x m q)^2 ≤ lower X x m d q p*(score X x m q)^2

set_option maxHeartbeats 1200000 in
theorem polynomial (X x y m d h q p : ℝ) :
    let b := score X x m q
    let a := x-X
    let T := x*(X*h+q*a)
    let V := 2*T-X^2*m-2*X*d*a-a^2*p
    X^2*m^2*(2*x*y*b-2*T*y+V)-b^2*price (X^2) (x^2) m d h y =
      lower X x m d q p*a^2 + 2*(X^2*(h-m)*cross X x m q)*a*(y-1) +
        (X^2*(h-m)*b^2)*(y-1)^2 := by
  dsimp only [price,lower,cross,score]
  ring

theorem checked {X x m d h q p : ℝ} (hh : m ≤ h) (ok : Test X x m d h q p) (y : ℝ) :
    let b := score X x m q
    let a := x-X
    let T := x*(X*h+q*a)
    let V := 2*T-X^2*m-2*X*d*a-a^2*p
    0 ≤ X^2*m^2*(2*x*y*b-2*T*y+V)-b^2*price (X^2) (x^2) m d h y := by
  dsimp only
  rw [polynomial]
  have e := mul_nonneg (sq_nonneg X) (sub_nonneg.mpr hh)
  have hdet := mul_le_mul_of_nonneg_left ok.2 e
  apply determinant ok.1 (mul_nonneg e (sq_nonneg _))
  linarith only [hdet]

end CQC.Cover.Vertical.Rim
