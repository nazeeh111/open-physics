import CQC.AssembleLayout
import CQC.PriceMoments

/-! Three lifted coordinates inside a seven-feature certificate.
The even moment matrix can be dense. The odd one has a zero in
its bottom-right corner so that no fourth-degree feature is needed. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

abbrev Vec3 := Fin 3 → ℝ
abbrev Sym3 := Fin 3 → Fin 3 → ℝ

theorem lin_total {ι : Type} [Fintype ι] (Z : Fin 7 → Mat B) (v : ι → Row) :
    Price.linear Z (∑ i, v i) = ∑ i, Price.linear Z (v i) := by
  simp only [Price.linear,Finset.sum_apply,Finset.sum_smul]
  rw [sum_comm]

theorem pair_total {ι : Type} [Fintype ι] (F : Mat B → Mat B → ℝ) (Z : Fin 7 → Mat B)
    (v : ι → Coeff) :
    Price.pairSum F Z (∑ i, v i) = ∑ i, Price.pairSum F Z (v i) := by
  classical
  have h (t : Finset ι) :
      Price.pairSum F Z (∑ i ∈ t, v i) = ∑ i ∈ t, Price.pairSum F Z (v i) := by
    induction t using Finset.induction_on with
    | empty => simp [Price.pairSum]
    | @insert i t ht ih => rw [sum_insert ht,sum_insert ht,pair_plus,ih]
  exact h _

namespace Layout

def liftRow (L : Layout) (j : Vec3) : Row := ∑ i, j i • L (pick i)
def liftForm (L : Layout) (W : Sym3) : Coeff :=
  ∑ i, ∑ j, W i j • crossForm (L (pick i)) (L (pick j))
def prodRow (L : Layout) (W : Sym3) : Row := ∑ i, ∑ j, W i j • L (cell i j)
def firstRow (L : Layout) (j : Vec3) : Row := ∑ i, j i • L (cell 0 i)

def oddRow (L : Layout) (W : Sym3) (j : Vec3) (a : ℝ) :=
  prodRow L W + (2*a/3) • firstRow L j
def oddForm (L : Layout) (W : Sym3) (j : Vec3) (a : ℝ) :=
  liftForm L W + (2*a/3) • crossForm (L 0) (liftRow L j)

variable {L : Layout} {Z : Fin 7 → Mat B} {U V : Mat B}
variable (h : Reads L Z U V)
include h

theorem Reads.lift (j : Vec3) :
    Price.linear Z (liftRow L j) = Price.linear (triple U V) j := by
  simp only [liftRow,lin_total,lin_scale,h.pick]
  rfl

theorem Reads.cost (C : Mat B) (W : Sym3) :
    Price.pairSum (Price.second C) Z (liftForm L W) =
    expect C (Price.sym (triple U V) W) := by
  rw [Price.sym_eval]
  simp only [liftForm,pair_total,pair_scale,pair_cross _ _ _ (Price.second_form C),h.pick]
  rfl

theorem Reads.prod (W : Sym3) (w : W 2 2 = 0) :
    Price.linear Z (prodRow L W) = Price.sym (triple U V) W := by
  simp only [prodRow,lin_total,lin_scale,Price.sym]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  by_cases hi : i = 2
  · by_cases hj : j = 2
    · subst i; subst j; rw [w,zero_smul,zero_smul]
    exact congrArg (W i j • ·) (h.cell i j (Or.inr hj))
  exact congrArg (W i j • ·) (h.cell i j (Or.inl hi))

theorem Reads.firstProduct (j : Vec3) :
    Price.linear Z (firstRow L j) = symmProd U (Price.linear (triple U V) j) := by
  have he (i : Fin 3) : Price.linear Z (L (Layout.cell 0 i)) =
      symmProd U (triple U V i) := h.cell 0 i (Or.inl (by decide))
  simp only [firstRow,lin_total,lin_scale,he]
  simp only [symmProd,Price.linear,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,Finset.smul_sum,smul_add,Finset.sum_add_distrib,smul_smul,
    mul_comm (1/2:ℝ)]

theorem Reads.odd (W : Sym3) (j : Vec3) (a : ℝ) (w : W 2 2 = 0) :
    Price.linear Z (oddRow L W j a) = Price.oddMatrix (triple U V) W (a • U) j := by
  rw [oddRow,lin_plus,lin_scale,h.prod W w,h.firstProduct,Price.oddMatrix,symmProd,
    Matrix.smul_mul,Matrix.mul_smul]
  module

theorem Reads.oddCost (C : Mat B) (W : Sym3) (j : Vec3) (a : ℝ) :
    Price.pairSum (Price.second C) Z (oddForm L W j a) =
    expect C (Price.oddMatrix (triple U V) W (a • U) j) := by
  rw [oddForm,pair_plus,pair_scale,h.cost,pair_cross _ _ _ (Price.second_form C),
    h.first,h.lift,Price.second,symmProd,Price.oddMatrix,Matrix.smul_mul,Matrix.mul_smul]
  simp only [exp_add,exp_scale]
  ring

end Layout
end CQC.Cover.Boxes
