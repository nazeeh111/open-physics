import CQC.RigidDistance
import CQC.CoverBasis

/-! The six edges occurring in the second derivative are matched
to the three columns of the actual binary table. No division by
a positive column mass is assumed. -/
noncomputable section
namespace CQC.Cover.Rigidity
open CQC.Cover.Boundary CQC.Cover.Physical Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1200000

def price (x y : ℝ) := (x+y)/2 - Fisher.logMean x y

theorem tri_price {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tri x y ≤ 6 * price x y := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have h1 : x = 0 := by linarith
    have h2 : y = 0 := by linarith
    simp [tri,price,h1,h2,Fisher.logMean]
  unfold tri price
  rw [div_le_iff₀ h]
  linarith only [Fisher.logMean_deficit hx hy]

def sixPrice (x y : Fin 3 → ℝ) :=
  price (x 0) (y 1)+price (x 0) (y 2)+price (x 1) (y 0)+
  price (x 1) (y 2)+price (x 2) (y 0)+price (x 2) (y 1)

theorem six_edges {x y : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    matching x y ≤ 12 * sixPrice x y := by
  have h := tri_cycle hx hy
  unfold across at h
  unfold sixPrice
  linarith only [h,tri_price (hx 0) (hy 1),tri_price (hx 0) (hy 2),
    tri_price (hx 1) (hy 0),tri_price (hx 1) (hy 2),
    tri_price (hx 2) (hy 0),tri_price (hx 2) (hy 1)]

theorem signed_moment (p : Table) :
    variance p + mean p ^ 2 = matching (p 0) (p 1) := by
  rw [variance, sub_add_cancel, Fin.sum_univ_three]
  rfl

theorem second_bound {p : Table} (hp : ∀ i j, 0 ≤ p i j)
    {w : ℝ} (hw : 0 ≤ w) :
    w * (variance p + mean p ^ 2)/24 ≤ w/2 * sixPrice (p 0) (p 1) := by
  rw [signed_moment]
  linarith only [mul_le_mul_of_nonneg_left (six_edges (hp 0) (hp 1)) hw]

/-- The remaining analytic input to this implication is a bound
on the entropy gap by the coefficient of the second derivative. -/
theorem aligned_from_curvature (Q R : Setting) {M : Mat AB} (hs : State M)
    (h : variance (bornTable Q M)/2 *
      sixPrice (bornTable R M 0) (bornTable R M 1) ≤ Real.log 2 * defect Q R M) :
    variance (bornTable Q M) * (variance (bornTable R M) + mean (bornTable R M) ^ 2)/24 ≤
      Real.log 2 * defect Q R M := by
  have hv := variance_nonnegative (born_nonnegative Q hs.1)
    (by rw [born_total,hs.2,Complex.one_re])
  exact (second_bound (born_nonnegative R hs.1) hv).trans h

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.tri_price
#print axioms CQC.Cover.Rigidity.six_edges
#print axioms CQC.Cover.Rigidity.signed_moment
#print axioms CQC.Cover.Rigidity.second_bound
#print axioms CQC.Cover.Rigidity.aligned_from_curvature
