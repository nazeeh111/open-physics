import CQC.SmallOdd
import CQC.SmallGamma

/-! The trace polynomial tested by the ten small-square Gram forms.
In this file U and V are the centered scores. The symbol x denotes
the uncentered mean in the first setting and z in the second. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

def testJ (U V : Mat B) (x z : ℝ) :=
  (94/1000:ℝ) • symmProd U V + (193/1000:ℝ) • (z • U) +
    (204/1000:ℝ) • (x • V)

theorem test_star {U V : Mat B} (hu : U.IsHermitian) (hv : V.IsHermitian)
    (x z : ℝ) : (testJ U V x z).IsHermitian :=
  ((scale_herm (prod_star hu hv) _).add (scale_herm (scale_herm hu _) _)).add
    (scale_herm (scale_herm hv _) _)

def smallPhi (C U V : Mat B) (x z l g : ℝ) :=
  let E := z • U
  let P := x • V
  let J := testJ U V x z
  2*bil C V (symmProd U J) + 2*l*bil C P J + 2*expect C (symmProd E J) +
    2*MomentCost.c l g * bil C P E - 7/5*square C J - MomentCost.fee g*square C E -
    60/17*square C (J-g • E)

def entries (C U V : Mat B) (x z : ℝ) (hc : C.PosSemidef)
    (hu : U.IsHermitian) : MomentCost.Data where
  fixed := 2*bil C V (symmProd U (testJ U V x z)) +
    2*expect C (symmProd (z • U) (testJ U V x z))
  pj := bil C (x • V) (testJ U V x z)
  pe := bil C (x • V) (z • U)
  jj := square C (testJ U V x z)
  ej := expect C (symmProd (z • U) (testJ U V x z))
  ee := square C (z • U)
  ee_nonneg := square_nonneg hc (scale_herm hu z)

theorem square_difference (C E J : Mat B) (g : ℝ) :
    square C (J-g • E) = square C J - 2*g*expect C (symmProd E J)+g^2*square C E := by
  simp only [square,symmProd,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    exp_add,exp_sub,exp_scale]
  ring

theorem small_phi_eq (C U V : Mat B) (x z l g : ℝ) (hc : C.PosSemidef) (hu : U.IsHermitian) :
    MomentCost.phi (entries C U V x z hc hu) l g = smallPhi C U V x z l g := by
  simp only [MomentCost.phi,entries,smallPhi,square_difference]
  ring

theorem test_expansion (H K : Mat B) (x z : ℝ) :
    testJ (H-x • 1) (K-z • 1) x z =
    (94/1000:ℝ) • symmProd H K + (99/1000*z) • H + (110/1000*x) • K +
      (-303/1000*x*z) • (1:Mat B) := by
  simp only [testJ,symmProd,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one]
  module

end CQC.Cover.Physical.Bloch
