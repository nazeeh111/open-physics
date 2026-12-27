import CQC.MatrixSpan

/-! Values at the two columns omitted in the large unbounded
tests. These formulas do not use interval enclosures. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open Layout

theorem forward_odd2 (W : Sym3) (j : Vec3) (a : ℝ) :
    oddRow coord W j a 2 = W 0 0 + 2*a/3*j 0 := by
  simp [oddRow,prodRow,firstRow,Fin.sum_univ_three,coord,cell]

theorem forward_odd5 (W : Sym3) (j : Vec3) (a : ℝ) :
    oddRow coord W j a 5 = W 0 2+W 2 0+2*a/3*j 2 := by
  simp [oddRow,prodRow,firstRow,Fin.sum_univ_three,coord,cell]

theorem reverse_odd2 (W : Sym3) (j : Vec3) (a : ℝ) :
    oddRow (Layout.flip coord) W j a 2 = W 1 1 := by
  simp [oddRow,prodRow,firstRow,Fin.sum_univ_three,Layout.flip,exchange,exchangeIndex,coord,cell]

theorem reverse_odd5 (W : Sym3) (j : Vec3) (a : ℝ) :
    oddRow (Layout.flip coord) W j a 5 = W 1 2+W 2 1 := by
  simp [oddRow,prodRow,firstRow,Fin.sum_univ_three,Layout.flip,exchange,exchangeIndex,coord,cell]

theorem row_f2 (t : Plan) (x z : ℝ) :
    t.trialRow coord x 1 x z 2 =
      -(t.p₂*x^2)+t.h*(79/100)/2*(t.W₁ 0 0+2*x/3*t.j 0) := by
  have ha : Absent coord 2 := ⟨rfl,rfl,rfl⟩
  simp only [Plan.trialRow,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    ha.row t.j,ha.row t.l,forward_odd2]
  simp [Layout.scale,scaleAt,degU,degV,coord]

theorem row_f5 (t : Plan) (x z : ℝ) :
    t.trialRow coord x 1 x z 5 =
      t.h*(79/100)/2*(t.W₁ 0 2+t.W₁ 2 0+2*x/3*t.j 2) := by
  have ha : Absent coord 5 := ⟨rfl,rfl,rfl⟩
  simp only [Plan.trialRow,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    ha.row t.j,ha.row t.l,forward_odd5]
  simp [Layout.scale,coord]

theorem row_r2 (t : Plan) (x z : ℝ) :
    t.trialRow (Layout.flip coord) 1 x z x 2 =
      -(t.ν*x^2)+t.h*(79/100)/2*t.W₁ 1 1 := by
  have ha : Absent (Layout.flip coord) 2 := ⟨rfl,rfl,rfl⟩
  simp only [Plan.trialRow,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    ha.row t.j,ha.row t.l,reverse_odd2]
  simp [Layout.scale,scaleAt,degU,degV,Layout.flip,exchange,exchangeIndex,coord]

theorem row_r5 (t : Plan) (x z : ℝ) :
    t.trialRow (Layout.flip coord) 1 x z x 5 =
      t.h*(79/100)/2*(t.W₁ 1 2+t.W₁ 2 1) := by
  have ha : Absent (Layout.flip coord) 5 := ⟨rfl,rfl,rfl⟩
  simp only [Plan.trialRow,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    ha.row t.j,ha.row t.l,reverse_odd5]
  simp [Layout.scale,Layout.flip,exchange,exchangeIndex,coord]

end CQC.Cover.Boxes.Recorded
