import CQC.PriceFactor

/-! Evaluate the symmetrized coefficient matrix and its mixed
row on the actual tuple of self-adjoint matrices. -/
noncomputable section
namespace CQC.Cover.Price
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

variable {ι : Type} [Fintype ι]

def sym (Z : ι → Mat B) (W : ι → ι → ℝ) :=
  ∑ i, ∑ j, W i j • symmProd (Z i) (Z j)

theorem sym_star {Z : ι → Mat B} (hz : ∀ i, (Z i).IsHermitian) (W : ι → ι → ℝ) :
    (sym Z W).IsHermitian := by
  unfold sym IsHermitian
  rw [conjTranspose_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_sum]
  exact sum_congr rfl fun j _ => (scale_herm (prod_star (hz i) (hz j)) _).eq

theorem exp_total (C : Mat B) (K : ι → Mat B) :
    expect C (∑ i, K i) = ∑ i, expect C (K i) := by
  simp only [Testing.expect,Finset.mul_sum,trace_sum,Complex.re_sum]

theorem sym_eval (C : Mat B) (Z : ι → Mat B) (W : ι → ι → ℝ) :
    expect C (sym Z W) = pairSum (second C) Z W := by
  simp only [sym,exp_total,exp_scale,pairSum,second]

theorem linear_add (Z : ι → Mat B) (j l : ι → ℝ) :
    linear Z (fun i => j i+l i) = linear Z j + linear Z l := by
  simp only [linear,add_smul,sum_add_distrib]

theorem Representation.cross {F : Mat B → Mat B → ℝ} {Z : ι → Mat B}
    {g : ι → ι → ℝ} (hr : Representation F Z g) (hf : Pairing F) (j l : ι → ℝ) :
    F (linear Z j) (linear Z l) = ∑ a, row j (g a)*row l (g a) := by
  have he := hr.row_square hf (fun i => j i+l i)
  have e (a : ι) : row (fun i => j i+l i) (g a)^2 =
      row j (g a)^2+row l (g a)^2+2*(row j (g a)*row l (g a)) := by
    simp only [row,add_mul,sum_add_distrib]
    ring
  simp only [linear_add,e,sum_add_distrib,← mul_sum] at he
  have aux (X Y : Mat B) : F (X+Y) (X+Y) = F X X+F Y Y+2*F X Y := by
    rw [hf.add,hf.swap _ X,hf.swap _ Y,hf.add,hf.add,hf.swap Y X]
    ring
  rw [aux,hr.row_square hf j,hr.row_square hf l] at he
  linarith only [he]

end CQC.Cover.Price
