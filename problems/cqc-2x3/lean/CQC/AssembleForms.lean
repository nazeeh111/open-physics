import CQC.BoxCertificate
import CQC.PriceMatrix

/-! Coefficient matrices for a finite list of Hermitian features.
Every construction here commutes with evaluation for both pairings.
The off-diagonal convention counts each symmetric entry twice. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing
open scoped Matrix ComplexOrder

abbrev Row := Fin 7 → ℝ
def coord (i : Fin 7) : Row := fun j => if i = j then 1 else 0

variable (Z : Fin 7 → Mat B) (v w : Row) (r : ℝ)

theorem at_coord (i : Fin 7) : Price.linear Z (coord i) = Z i := by
  simp [Price.linear,coord,ite_smul]

theorem lin_scale : Price.linear Z (r • v) = r • Price.linear Z v := by
  simp only [Price.linear,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem lin_plus : Price.linear Z (v+w) = Price.linear Z v + Price.linear Z w :=
  Price.linear_add Z v w

theorem lin_sub : Price.linear Z (v-w) = Price.linear Z v - Price.linear Z w := by
  simp only [Price.linear,Pi.sub_apply,sub_smul,sum_sub_distrib]

def dyad (v w : Row) : Coeff := fun i j => v i*w j

def crossForm (v w : Row) : Coeff := (1/2:ℝ) • (dyad v w + dyad w v)

def squareForm (v : Row) : Coeff := dyad v v

variable (F : Mat B → Mat B → ℝ) (A D : Coeff)

theorem pair_plus : Price.pairSum F Z (A+D) = Price.pairSum F Z A + Price.pairSum F Z D := by
  simp only [Price.pairSum,Pi.add_apply,add_mul,sum_add_distrib]

theorem pair_minus : Price.pairSum F Z (A-D) = Price.pairSum F Z A - Price.pairSum F Z D := by
  simp only [Price.pairSum,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem pair_scale : Price.pairSum F Z (r • A) = r * Price.pairSum F Z A := by
  simp only [Price.pairSum,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

variable {F}

theorem pair_dyad (hf : Price.Pairing F) :
    Price.pairSum F Z (dyad v w) = F (Price.linear Z v) (Price.linear Z w) := by
  rw [Price.pairSum,Price.linear,Price.linear,hf.swap,hf.sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [hf.scale,hf.swap,hf.sum,mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [dyad,hf.scale,mul_assoc]

theorem pair_cross (hf : Price.Pairing F) :
    Price.pairSum F Z (crossForm v w) = F (Price.linear Z v) (Price.linear Z w) := by
  rw [crossForm,pair_scale,pair_plus,pair_dyad _ _ _ hf,pair_dyad _ _ _ hf,
    hf.swap (Price.linear Z w)]
  ring

theorem pair_square (hf : Price.Pairing F) :
    Price.pairSum F Z (squareForm v) = F (Price.linear Z v) (Price.linear Z v) :=
  pair_dyad _ _ _ hf

end CQC.Cover.Boxes
