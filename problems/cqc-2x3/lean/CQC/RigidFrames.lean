import CQC.RigidMatrix
import CQC.RigidReadout
import CQC.CoverThree

/-! Coordinates of the square root of the qutrit marginal. The
squared column lengths are the Born weights. This identification
does not discard columns of zero probability. -/
noncomputable section
namespace CQC.Cover.Columns
open Finset Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch
open CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary CQC.CentralMatrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1800000

def rootIn (Q : Setting) (M : Mat AB) : M3 := coordinates Q.second (qroot (redB M))

theorem resolve (Q : Setting) (M : Mat AB) :
    Resolves (centeredScore Q M) Q.second (Bloch.center Q M) := by
  rw [← mapped_id,mapped]
  exact likelihood_resolves _ _

theorem resolve_sq {U : Frame B} {H : Mat B} {a : B → ℝ} (r : Resolves H U a) :
    Resolves (H*H) U (fun i => a i ^ 2) := by
  change coordinates U (H*H) = _
  rw [coordinates_mul,show coordinates U H = diagR a from r]
  simp [diagR,diagonal_mul_diagonal,pow_two]

theorem hs_in (X : Frame B) (H : M3) : hs (coordinates X H) = hs H := by
  rw [hs,hs,← star_eq_conjTranspose,← star_eq_conjTranspose,← coordinates_star,
      ← coordinates_mul,trace_coordinates]

theorem root_trace {M : Mat AB} (s : State M) :
    hs (qroot (redB M)) = 1 := by
  have h := redB_psd s.1
  rw [hs,(qroot_star h).eq,qroot_square h,redB_trace,s.2,Complex.one_re]

theorem normalized (Q : Setting) {M : Mat AB} (s : State M) :
    ∑ i, Columns.mass (rootIn Q M) i = 1 := by
  change (∑ i, ∑ j, ‖coordinates Q.second (qroot (redB M)) j i‖^2) = 1
  rw [← hs_columns,hs_in,root_trace s]

theorem average {Q : Setting} {M : Mat AB} (s : State M)
    {H : Mat B} {a : B → ℝ} (r : Resolves H Q.second a) :
    ∑ i, Columns.mass (rootIn Q M) i * a i = CQC.Testing.expect (redB M) H := by
  have e := col_price r (qroot (redB M))
  have h := redB_psd s.1
  rw [star_eq_conjTranspose,(qroot_star h).eq,qroot_square h,CQC.Testing.expect,trace_mul_comm H,
    sum_comm] at e
  rw [CQC.Testing.expect,e]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,mul_comm]
  rfl

theorem centered (Q : Setting) {M : Mat AB} (s : State M) :
    ∑ i, Columns.mass (rootIn Q M) i * Bloch.center Q M i = 0 := by
  rw [average s (resolve Q M),score_centered Q s]

theorem second (Q : Setting) {M : Mat AB} (s : State M) :
    ∑ i, Columns.mass (rootIn Q M) i * Bloch.center Q M i ^ 2 =
    Boundary.variance (bornTable Q M) := by
  rw [average s (resolve_sq (resolve Q M)),score_variance Q s]

theorem spread_eq (Q : Setting) {M : Mat AB} (s : State M) :
    spread (rootIn Q M) (Bloch.center Q M) = Boundary.variance (bornTable Q M) := by
  rw [spread,centered Q s,second Q s]
  ring

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.resolve
#print axioms CQC.Cover.Columns.resolve_sq
#print axioms CQC.Cover.Columns.hs_in
#print axioms CQC.Cover.Columns.root_trace
#print axioms CQC.Cover.Columns.normalized
#print axioms CQC.Cover.Columns.average
#print axioms CQC.Cover.Columns.centered
#print axioms CQC.Cover.Columns.second
#print axioms CQC.Cover.Columns.spread_eq
