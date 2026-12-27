import CQC.TileRead

/-! Cancel the positive trial height before interval evaluation.
The normalized three-dimensional directions carry one power of
r in a column and two powers of r in a moment matrix. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Raw
open CQC.Cover.MomentBlock Finset

variable (L : Layout) {h : ℝ} (hh : 0 < h) (r : ℝ)

include hh in
theorem lift_row (j : Vec3) :
    h • Layout.liftRow L (fun i => r*(j i/h)) = r • Layout.liftRow L j := by
  rw [Layout.liftRow,Layout.liftRow,smul_sum,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul,smul_smul,show h*(r*(j i/h)) = r*j i by field_simp]

include hh in
theorem first_row (j : Vec3) :
    h • Layout.firstRow L (fun i => r*(j i/h)) = r • Layout.firstRow L j := by
  rw [Layout.firstRow,Layout.firstRow,smul_sum,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul,smul_smul,show h*(r*(j i/h)) = r*j i by field_simp]

include hh in
theorem lift_form (U : Sym3) :
    h • Layout.liftForm L (fun i j => r*(U i j/h)) = r • Layout.liftForm L U := by
  rw [Layout.liftForm,Layout.liftForm,smul_sum,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul,smul_smul,show h*(r*(U i j/h)) = r*U i j by field_simp]

include hh in
theorem product_row (U : Sym3) :
    h • Layout.prodRow L (fun i j => r*(U i j/h)) = r • Layout.prodRow L U := by
  rw [Layout.prodRow,Layout.prodRow,smul_sum,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul,smul_smul,show h*(r*(U i j/h)) = r*U i j by field_simp]

theorem cross_scale (u v : Row) (a : ℝ) :
    crossForm u (a • v) = a • crossForm u v := by
  funext i j
  simp only [crossForm,dyad,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem cross_first (u v : Row) (a : ℝ) :
    crossForm (a • u) v = a • crossForm u v := by
  funext i j
  simp only [crossForm,dyad,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem square_scale (u : Row) (a : ℝ) : squareForm (a • u) = a^2 • squareForm u := by
  funext i j
  simp only [squareForm,dyad,Pi.smul_apply,smul_eq_mul]
  ring

def twist (m : Data ℝ) (r a : ℝ) :=
  r^2 • Layout.liftForm L m.V + (2*a*r/3) • crossForm (L 0) (Layout.liftRow L m.j)

def odd (m : Data ℝ) (r a : ℝ) :=
  r^2 • Layout.prodRow L m.V + (2*a*r/3) • Layout.firstRow L m.j

theorem twist_identity {m : Data ℝ} (hp : 0 < m.h) (a : ℝ) (f : Scores) :
    let t := create m r f
    t.h • Layout.oddForm L t.W₁ t.j a = twist L m r a := by
  dsimp only [create,Layout.oddForm,twist]
  rw [smul_add,lift_form L hp,smul_comm m.h,← cross_scale,lift_row L hp,cross_scale,smul_smul]
  rw [show 2*a/3*r = 2*a*r/3 by ring]

theorem odd_identity {m : Data ℝ} (hp : 0 < m.h) (a : ℝ) (f : Scores) :
    let t := create m r f
    t.h • Layout.oddRow L t.W₁ t.j a = odd L m r a := by
  dsimp only [create,Layout.oddRow,odd]
  rw [smul_add,product_row L hp,smul_comm m.h,first_row L hp,smul_smul]
  rw [show 2*a/3*r = 2*a*r/3 by ring]

end CQC.Cover.Boxes.Recorded.Raw
