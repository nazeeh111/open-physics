import CQC.RawLifts

/-! The trial formulas in terms of the unnormalized columns.
The scalar normalization cancels before products of enclosures
are taken, including when the height varies across a cell. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Raw
open CQC.Cover.MomentBlock CQC.Testing.Trial

def start (L : Layout) (m : Data ℝ) (r : ℝ) (f : Scores) (a b z : ℝ) :=
  let S := Layout.scale L a b
  m.h • squareForm (S 1) -
    (2:ℝ) • (f.μ • squareForm (S 1) + f.ν • crossForm (S 1) (S 3)) +
    (f.P₂ • squareForm (S 0) + f.P₃ • crossForm (S 0) (S 2) + f.P₄ • squareForm (S 2)) -
    (79/100:ℝ) • (r^2 • Layout.liftForm L m.U + z • twist L m r a)

def part (L : Layout) (m : Data ℝ) (r : ℝ) (f : Scores) (a b x z : ℝ) :=
  let S := Layout.scale L a b
  m.h • S 1 - (f.μ • S 1 + f.ν • S 3) - (f.p₁ • S 0 + f.p₂ • S 2) +
    (79/100*x) • ((-z*d z*m.h) • S 0 + (d z*r) • Layout.liftRow L m.j +
      (e z*r) • Layout.liftRow L m.l) + (79/100/2:ℝ) • odd L m r a

theorem start_eq (L : Layout) {m : Data ℝ} (hm : 0 < m.h)
    (r : ℝ) (f : Scores) (a b z : ℝ) :
    (create m r f).initialForm L a b z = start L m r f a b z := by
  let t := create m r f
  have hu : t.h • Layout.liftForm L t.W₀ = r^2 • Layout.liftForm L m.U :=
    lift_form L hm _ _
  have hv : t.h • Layout.oddForm L t.W₁ t.j a = twist L m r a :=
    twist_identity L r hm a f
  have he : (t.h*(79/100)) • (Layout.liftForm L t.W₀+z • Layout.oddForm L t.W₁ t.j a) =
      (79/100:ℝ) • (r^2 • Layout.liftForm L m.U + z • twist L m r a) := by
    rw [mul_comm t.h,mul_smul,smul_add t.h,hu,smul_comm t.h,hv]
  change t.initialForm L a b z = _
  rw [Plan.initialForm]
  rw [he]
  rfl

theorem part_eq (L : Layout) {m : Data ℝ} (hm : 0 < m.h)
    (r : ℝ) (f : Scores) (a b x z : ℝ) :
    (create m r f).trialRow L a b x z = part L m r f a b x z := by
  let t := create m r f
  let S := Layout.scale L a b
  have hj : t.h • Layout.liftRow L t.j = r • Layout.liftRow L m.j :=
    lift_row L hm _ _
  have hl : t.h • Layout.liftRow L t.l = r • Layout.liftRow L m.l :=
    lift_row L hm _ _
  have he : (t.h*(79/100)*x) • ((-z*d z) • S 0 + d z • Layout.liftRow L t.j +
      e z • Layout.liftRow L t.l) =
      (79/100*x) • ((-z*d z*m.h) • S 0 + (d z*r) • Layout.liftRow L m.j +
      (e z*r) • Layout.liftRow L m.l) := by
    rw [show t.h*(79/100)*x = (79/100*x)*t.h by ring,mul_smul,smul_add t.h,
      smul_add t.h,smul_comm t.h (-z*d z),smul_comm t.h (d z),smul_comm t.h (e z),
      hj,hl,smul_smul (-z*d z),smul_smul (d z),smul_smul (e z)]
    rfl
  have ho : (t.h*(79/100)/2) • Layout.oddRow L t.W₁ t.j a =
      (79/100/2:ℝ) • odd L m r a := by
    rw [show t.h*(79/100)/2 = 79/100/2*t.h by ring,mul_smul,
      show t.h • Layout.oddRow L t.W₁ t.j a = odd L m r a from odd_identity L r hm a f]
  change t.trialRow L a b x z = _
  rw [Plan.trialRow]
  rw [he,ho]
  rfl

theorem scale_one (L : Layout) : Layout.scale L 1 1 = L := by
  funext i
  simp [Layout.scale,scaleAt]

end CQC.Cover.Boxes.Recorded.Raw
