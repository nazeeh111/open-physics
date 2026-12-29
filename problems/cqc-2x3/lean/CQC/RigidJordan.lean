import CQC.RigidSelected
import CQC.RigidWeighted

/-! A Hilbert--Schmidt estimate on the physical score operators.
The two qutrit bases can be arbitrary in this step. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch.Near
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2800000

theorem product_square {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    square (redB M) (symmProd (centeredScore Q M) (centeredScore R M)) ≤
    400*total Q R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have hc := redB_psd hs.1
  have hu := centered_star Q M
  have hv := centered_star R M
  have su := size_centered Q hs.1 hx
  have sv := size_centered R hs.1 hz
  have hj := prod_star hu hv
  have sj := size_jordan su sv
  obtain ⟨h0,hr,hd,ha,hb⟩ := total_bounds hp hi hx hz
  rw [← score_reserve Q R hs] at hr
  have t := selected hp hi
  dsimp only at t
  have e := t.trans (add_le_add (mul_le_mul_of_nonneg_left hd
    (by norm_num : (0:ℝ) ≤ 20)) le_rfl)
  exact eliminate h0 (square_nonneg hc hu) (square_nonneg hc hv) ha hb (slope hz)
    hr (weighted_cost hc hu hj su sj hx (slope hz)) e (lower_weighted hc hu hv su sv)
    (lower_cross hc hv hj _) (lower_cross hc hu hj _)

theorem product_hs {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    CentralMatrix.hs ((centeredScore Q M*centeredScore R M +
        centeredScore R M*centeredScore Q M)*qroot (redB M)) ≤ 1600*total Q R M := by
  have t := product_square hp hi hx hz
  rw [← square_form (redB_psd hi.1.posSemidef)
    (prod_star (centered_star Q M) (centered_star R M)),symmProd,
    Matrix.smul_mul,CentralMatrix.hs_scale] at t
  linarith only [t]

end CQC.Cover.Physical.Bloch.Near
#print axioms CQC.Cover.Physical.Bloch.Near.product_square
#print axioms CQC.Cover.Physical.Bloch.Near.product_hs
