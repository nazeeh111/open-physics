import CQC.RigidReadout
import CQC.RigidAssociator
import CQC.SmallLabel

/-! Turn the two cost bounds into estimates on the actual qubit
data and the qutrit commutators. The only measured means in these
estimates are the signed means in the two given settings. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch.Near
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2200000

def total (Q R : Setting) (M : Mat AB) := Real.log 2 * defect Q R M + reserve Q R M
def motion (C U : Mat B) := CentralMatrix.hs (U*qroot C-qroot C*U)

theorem slope {z : ℝ} (hz : |z| ≤ 1/5) : |3*d z| ≤ 2 := by
  obtain ⟨a,b⟩ := Small.priced_slope (Rigidity.square_le hz)
  rw [abs_le]
  constructor <;> linarith only [a,b]

theorem movement (R : Setting) {M : Mat AB} (hi : Interior M) :
    motion (redB M) (centeredScore R M) ≤ 3*labelCost R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have hh := centered_star R M
  have h := centered_label R hi hh
  rw [residual_read R hs,gamma,score_variance R hs] at h
  have hc := redB_psd hs.1
  have k := skew_central hh (qroot_star hc)
  rw [qroot_square hc,CentralMatrix.skew] at k
  unfold motion
  linarith only [h,k]

theorem size_centered (Q : Setting) {M : Mat AB} (hm : M.PosSemidef)
    (hx : |mean (bornTable Q M)| ≤ 1/5) : Size (centeredScore Q M) (6/5) := by
  have h := (read_size Q hm).add (Size.one.scale (-mean (bornTable Q M)))
  rw [neg_smul,← sub_eq_add_neg,abs_neg] at h
  exact h.weaken (by linarith only [hx])

theorem size_jordan {U V : Mat B} (hu : Size U (6/5)) (hv : Size V (6/5)) :
    Size (symmProd U V) (3/2) :=
  (((hu.mul hv).add (hv.mul hu)).scale (1/2)).weaken (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; norm_num)

theorem size_shift {U : Mat B} (hu : Size U (6/5)) {x l : ℝ}
    (hx : |x| ≤ 1/5) (hl : |l| ≤ 2) : Size (shiftScore U x l) 2 := by
  apply (hu.add (Size.one.scale (l*x))).weaken
  rw [abs_mul]
  linarith only [hx,mul_le_mul_of_nonneg_right hl (abs_nonneg x)]

theorem total_bounds {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    0 ≤ total Q R M ∧ reserve Q R M ≤ 2 * total Q R M ∧
    labelCost R M + rest Q R M ≤ 3*total Q R M ∧
    motion (redB M) (centeredScore Q M) ≤ 9*total Q R M ∧
    motion (redB M) (centeredScore R M) ≤ 9*total Q R M := by
  obtain ⟨c,f⟩ := rigid_costs hp hi hx hz
  have a := rigid_label R hi
  have b := rigid_residual hp hi
  unfold total
  refine ⟨?_,?_,c,?_,?_⟩
  · linarith only [c,a,b]
  · linarith only [rigid_budget hp hi hx hz,a,b,
      reserve_nonnegative Q R (M := M) ⟨hi.1.posSemidef,hi.2.1⟩]
  · linarith only [f,movement Q hi,rigid_residual (unbiased_reverse hp) hi]
  linarith only [c,movement R hi,b]

end CQC.Cover.Physical.Bloch.Near
#print axioms CQC.Cover.Physical.Bloch.Near.slope
#print axioms CQC.Cover.Physical.Bloch.Near.movement
#print axioms CQC.Cover.Physical.Bloch.Near.size_centered
#print axioms CQC.Cover.Physical.Bloch.Near.size_jordan
#print axioms CQC.Cover.Physical.Bloch.Near.size_shift
#print axioms CQC.Cover.Physical.Bloch.Near.total_bounds
