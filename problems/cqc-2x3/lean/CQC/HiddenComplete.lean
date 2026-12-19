import CQC.HiddenDyadic
import CQC.HiddenRefine
import CQC.HiddenCover
import CQC.HiddenClosed

/-! The two discarded-coordinate comparisons, for a finite law on
the closed qubit ball. The coefficient is specified by a unique root.
No interval inequalities remain as hypotheses. -/

noncomputable section
namespace CQC.Hidden

def sStar : ℝ := Classical.choose root_exists
def cStar : ℝ := optimal sStar

theorem root_spec : 0 < sStar ∧ sStar < 1 ∧ D sStar = 3/8 ∧ ca ≤ cStar ∧ cStar ≤ cb :=
  Classical.choose_spec root_exists

theorem cStar_pos : 0 < cStar := ca_pos.trans_le root_spec.2.2.2.1

theorem cStar_lt : cStar < 1 := root_spec.2.2.2.2.trans_lt cb_lt

theorem disk_checked : DiskTest cStar := by
  intro p b s hp hp' hb hb' he
  change s = rad2 p b at he
  rw [he]
  obtain ⟨W,hW,hw⟩ := Cert.check_yields hp' hb hb' Cert.complete
    (Cert.hit_unit hp hp') (Cert.hit_unit hb.le hb')
  exact hW.yields root_spec.2.2.2.1 root_spec.2.2.2.2
    (minimum root_spec.1 root_spec.2.1 root_spec.2.2.1 hW.sP hW.sH) hw

theorem upper_checked : Upper cStar :=
  root_upper root_spec.1 root_spec.2.1 root_spec.2.2.1 cStar_lt (minor_of_disk disk_checked)

variable {ι : Type*} [Fintype ι] {x z y : ℝ}

theorem discarded_coordinate (Q : ClosedLaw ι x z y) :
    cStar * (holevo Q.p (fun i => Q.v i^2+Q.w i^2) (z^2+y^2) -
         holevo Q.p (fun i => Q.v i^2) (z^2)) ≤
    holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+z^2+y^2) -
    holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+z^2) :=
  closed_gain Q upper_checked

theorem weighted_coordinate (Q : ClosedLaw ι x z y) :
    cStar*((∑ i, Q.p i*(Q.w i^2*f (Q.v i^2))) - y^2*f (z^2)) ≤
      2*(holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+z^2+y^2) -
        holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+z^2)) :=
  closed_quadratic Q cStar_pos.le upper_checked

theorem weighted_convex (Q : Ensemble ι x z y) :
    y^2*(f (x^2+z^2)-cStar*f (z^2)) ≤
      ∑ i, Q.p i * (Q.w i^2*(f (Q.u i^2+Q.v i^2)-cStar*f (Q.v i^2))) :=
  hidden_quadratic Q upper_checked

end CQC.Hidden
