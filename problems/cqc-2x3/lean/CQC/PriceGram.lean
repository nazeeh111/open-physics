import CQC.SmallGamma
import CQC.SmallOdd
import CQC.CoverGram

/-! Real Gram coordinates for the two physical quadratic forms used
in the comparison rule. We first record the bilinear algebra. -/
noncomputable section
namespace CQC.Cover.Price
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

def second (C U V : Mat B) := expect C (symmProd U V)
def residual (C U V : Mat B) := second C U V - bil C U V

structure Pairing (F : Mat B → Mat B → ℝ) : Prop where
  swap : ∀ U V, F U V = F V U
  add : ∀ U V W, F U (V+W) = F U V + F U W
  scale : ∀ U V (s : ℝ), F U (s • V) = s*F U V

theorem gamma_form (C : Mat B) : Pairing (bil C) := ⟨bil_comm C,bil_add C,bil_scale C⟩

theorem second_form (C : Mat B) : Pairing (second C) where
  swap U V := by rw [second,second,symmProd,symmProd,add_comm]
  add U V W := by
    simp only [second,symmProd,Matrix.mul_add,Matrix.add_mul,exp_scale,exp_add]
    ring
  scale U V s := by
    simp only [second,symmProd,Matrix.mul_smul,Matrix.smul_mul,exp_scale,exp_add]
    ring

theorem residual_form (C : Mat B) : Pairing (residual C) where
  swap U V := by rw [residual,residual,(second_form C).swap U V,bil_comm]
  add U V W := by
    rw [residual,residual,residual,(second_form C).add,bil_add]
    ring
  scale U V s := by
    rw [residual,residual,(second_form C).scale,bil_scale,mul_sub]

theorem gamma_diag (C H : Mat B) : bil C H H = pricing C H := by
  have he : H+H=(2:ℝ) • H := (two_smul _ _).symm
  rw [bil,he,price_scale]
  ring

theorem second_diag (C H : Mat B) : second C H H = square C H := by
  rw [second,symmProd,exp_scale,exp_add,square]
  ring

theorem residual_diag (C H : Mat B) : residual C H H = square C H - pricing C H := by
  rw [residual,second_diag,gamma_diag]

variable {ι : Type} [Fintype ι]

def linear (Z : ι → Mat B) (v : ι → ℝ) : Mat B := ∑ i, v i • Z i

theorem linear_star {Z : ι → Mat B} (hz : ∀ i, (Z i).IsHermitian) (v : ι → ℝ) :
    (linear Z v).IsHermitian := by
  unfold linear IsHermitian
  rw [conjTranspose_sum]
  exact sum_congr rfl fun i _ => (scale_herm (hz i) (v i)).eq

theorem Pairing.zero {F : Mat B → Mat B → ℝ} (hf : Pairing F) (H : Mat B) :
    F H 0 = 0 := by simpa using hf.scale H H 0

omit [Fintype ι] in
theorem Pairing.sum {F : Mat B → Mat B → ℝ} (hf : Pairing F) (H : Mat B)
    (Z : ι → Mat B) (u : Finset ι) : F H (∑ i ∈ u, Z i) = ∑ i ∈ u, F H (Z i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [hf.zero]
  | @insert i u hi ih => rw [sum_insert hi,sum_insert hi,hf.add,ih]

theorem Pairing.eval {F : Mat B → Mat B → ℝ} (hf : Pairing F)
    (Z : ι → Mat B) (v : ι → ℝ) :
    F (linear Z v) (linear Z v) = Rotation.quadratic (fun i j => F (Z i) (Z j)) v := by
  rw [linear,hf.sum,Rotation.quadratic]
  refine sum_congr rfl fun i _ => ?_
  rw [hf.scale _ _ (v i),hf.swap,hf.sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hf.scale]
  ring

end CQC.Cover.Price
