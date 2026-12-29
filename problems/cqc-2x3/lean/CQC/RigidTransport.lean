import CQC.RigidFrames
import CQC.RigidJordan

/-! Transport both bounds through the same unitary conjugation.
The two transformed matrices are a commutator and the product
of an anticommutator with the marginal square root. -/
noncomputable section
namespace CQC.Cover.Columns
open Finset Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch
open CQC.Cover.Physical.Bloch.Near CQC.Cover.Boundary CQC.CentralMatrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2500000

theorem entry_of_hs {Y : M3} {b : ℝ} (hb : 0 ≤ b) (h : hs Y ≤ b^2)
    (i j : Fin 3) : ‖Y i j‖ ≤ b := by
  rw [hs_columns] at h
  apply le_of_sq_le_sq _ hb
  have e : ‖Y i j‖^2 ≤ ∑ k, ‖Y k j‖^2 :=
    single_le_sum (f := fun k => ‖Y k j‖^2) (fun k _ => sq_nonneg _) (mem_univ i)
  refine e.trans (le_trans ?_ h)
  exact single_le_sum (f := fun l => ∑ k, ‖Y k l‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)

theorem own (Q : Setting) (M : Mat AB) :
    score (Bloch.center Q M) = coordinates Q.second (centeredScore Q M) :=
  Eq.symm (show coordinates Q.second (centeredScore Q M) =
    diagR (Bloch.center Q M) from resolve Q M)

theorem comm_in (Q : Setting) (M : Mat AB) :
    hs (comm (Bloch.center Q M) (rootIn Q M)) =
      Near.motion (redB M) (centeredScore Q M) := by
  rw [comm,rootIn,own,← coordinates_mul,← coordinates_mul,Near.motion,← hs_in Q.second
    (centeredScore Q M*qroot (redB M)-qroot (redB M)*centeredScore Q M)]
  simp only [coordinates,Matrix.mul_sub,Matrix.sub_mul]

theorem anti_in (Q R : Setting) (M : Mat AB) :
    hs (anti (Bloch.center Q M) (coordinates Q.second (centeredScore R M))*rootIn Q M) =
      hs ((centeredScore Q M*centeredScore R M +
        centeredScore R M*centeredScore Q M)*qroot (redB M)) := by
  have e (F : Frame B) (H K : M3) :
      coordinates F (H+K) = coordinates F H + coordinates F K := view_add F H K
  rw [anti,own,rootIn,← coordinates_mul,← coordinates_mul,← e,← coordinates_mul,hs_in]

theorem transformed {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    let D := Real.sqrt (total Q R M)
    (∀ i j, ‖comm (Bloch.center Q M) (rootIn Q M) i j‖ ≤ 3*D) ∧
      ∀ i j, ‖(anti (Bloch.center Q M) (coordinates Q.second (centeredScore R M))*
        rootIn Q M) i j‖ ≤ 2*(20*D) := by
  obtain ⟨h0,_,_,ha,_⟩ := total_bounds hp hi hx hz
  dsimp only
  constructor
  · apply entry_of_hs (by positivity)
    rw [comm_in,mul_pow,Real.sq_sqrt h0]
    linarith only [ha]
  apply entry_of_hs (by positivity)
  rw [anti_in,mul_pow,mul_pow,Real.sq_sqrt h0]
  linarith only [product_hs hp hi hx hz]

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.entry_of_hs
#print axioms CQC.Cover.Columns.own
#print axioms CQC.Cover.Columns.comm_in
#print axioms CQC.Cover.Columns.anti_in
#print axioms CQC.Cover.Columns.transformed
