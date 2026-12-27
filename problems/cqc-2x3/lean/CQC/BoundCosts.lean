import CQC.BoundTrial

/-! The polynomial cost expressions. The large unrestricted
test has an exact cancellation of the credit term. The small
test will use its numerator after diagonal congruence. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded
variable {V : Zone}

def reserve (V : Zone) : Block V := square (standard V 0) + square (standard V 1)
def band (L : Frame V) (x : Bound V) :=
  (1-sq x) • square (L 0) - (two*x) • cross (L 0) (L 2) - square (L 2)
def charge (x z : Bound V) := Bound.fraction 9 4*sq (1+x)*sq (1+z)
def spend (L : Frame V) (x z : Bound V) :=
  square (L 4) + charge x z • square (L 0)
def recover (L : Frame V) (x z : Bound V) :=
  charge x z • square (L 0) + square (x • L 4 + L 5)
def expense (L : Frame V) (z β ξ τ : Bound V) :=
  (Bound.fraction 3 2*ξ) • square (L 1) - β • square (L 4) - τ • band (flip L) z
def refund (L : Frame V) (z β ξ : Bound V) :=
  β • square (z • L 4 + L 6) - (Bound.fraction 3 2*ξ) • square (L 1)
def upper (a f g : Bound V) :=
  a • standard V 0 + f • standard V 1 + g • standard V 4
def shifted (a f g : Bound V) :=
  upper a f g + (a • standard V 2 + f • standard V 4 + g • standard V 5)
def trace (x : Bound V) := 1+third (two*x)+sq x
def budget (x z h θ β : Bound V) :=
  third (two*h) - θ*trace x - Bound.fraction 3 2*β*sq ((1+x)*(1+z))
def weight (x z θ β ξ : Bound V) :=
  (θ*trace x+Bound.fraction 3 2*β*sq ((1+x)*(1+z))+sq x*ξ)*Bound.fraction 3 2

variable (t : V.Domain)

@[simp] theorem standard_row_at (i : Fin 7) : vec t (standard V i) = coord i := by
  rw [row_at,standard_at]

@[simp] theorem reserve_at : mat t (reserve V) = reserveForm := by
  rw [reserve,mat_add,square_at,square_at,row_at,row_at,standard_at]
  rfl

@[simp] theorem band_at (L : Frame V) (x : Bound V) :
    mat t (band L x) = Layout.bandCost (mat t L) (x.real t) := by
  simp only [band,mat_sub,mat_scale,square_at,cross_at,row_at,Bound.real_sub,
    Bound.real_one,Bound.real_mul,sq_at,two_at_real]
  rfl

@[simp] theorem charge_at (x z : Bound V) :
    (charge x z).real t = allowance (x.real t) (z.real t) := by
  simp only [charge,allowance,Bound.real_mul,sq_at,Bound.real_add,Bound.real_one,
    Bound.real_fraction,Int.cast_ofNat]

@[simp] theorem spend_at (L : Frame V) (x z : Bound V) :
    mat t (spend L x z) = Layout.spentForm (mat t L) (x.real t) (z.real t) := by
  simp only [spend,mat_add,mat_scale,square_at,row_at,charge_at]
  rfl

@[simp] theorem recover_at (L : Frame V) (x z : Bound V) :
    mat t (recover L x z) = Layout.recoveredForm (mat t L) (x.real t) (z.real t) := by
  simp only [recover,mat_add,mat_scale,square_at,charge_at,vec_add,vec_scale,row_at]
  rfl

@[simp] theorem expense_at (L : Frame V) (z β ξ τ : Bound V) :
    mat t (expense L z β ξ τ) =
    Layout.expenseForm (mat t L) (z.real t) (β.real t) (ξ.real t) (τ.real t) := by
  simp only [expense,mat_sub,mat_scale,square_at,row_at,band_at,flip_at,
    Bound.real_mul,Bound.real_fraction,Int.cast_ofNat]
  rfl

@[simp] theorem refund_at (L : Frame V) (z β ξ : Bound V) :
    mat t (refund L z β ξ) =
    Layout.refundForm (mat t L) (z.real t) (β.real t) (ξ.real t) := by
  simp only [refund,mat_sub,mat_scale,square_at,vec_add,vec_scale,row_at,
    Bound.real_mul,Bound.real_fraction,Int.cast_ofNat]
  rfl

@[simp] theorem upper_at (a f g : Bound V) :
    vec t (upper a f g) = topRow (a.real t) (f.real t) (g.real t) := by
  simp only [upper,vec_add,vec_scale,row_at,standard_at]
  rfl

@[simp] theorem shifted_at (a f g : Bound V) :
    vec t (shifted a f g) = upperRow (a.real t) (f.real t) (g.real t) := by
  rw [shifted,vec_add,upper_at]
  simp only [vec_add,vec_scale,row_at,standard_at]
  rfl

@[simp] theorem trace_at (x : Bound V) : (trace x).real t = traceLimit (x.real t) := by
  simp only [trace,traceLimit,Bound.real_add,Bound.real_one,third_at,Bound.real_mul,two_at_real,sq_at]

@[simp] theorem budget_at (x z h θ β : Bound V) :
    (budget x z h θ β).real t = 2*h.real t/3-θ.real t*traceLimit (x.real t)-
    3/2*β.real t*((1+x.real t)*(1+z.real t))^2 := by
  simp only [budget,Bound.real_sub,Bound.real_mul,third_at,two_at_real,trace_at,
    Bound.real_add,Bound.real_one,sq_at,Bound.real_fraction,Int.cast_ofNat]

@[simp] theorem weight_at (x z θ β ξ : Bound V) :
    (weight x z θ β ξ).real t =
    tailWeight (x.real t) (z.real t) (θ.real t) (β.real t) (ξ.real t) := by
  simp only [weight,tailWeight,Bound.real_mul,trace_at,Bound.real_add,Bound.real_one,
    sq_at,Bound.real_fraction,Int.cast_ofNat]
  ring

end CQC.Cover.Boxes.Enclose
