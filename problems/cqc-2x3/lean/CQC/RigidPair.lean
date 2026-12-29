import CQC.RigidBudget

/-! A scalar form of the two-column argument in dimension three.
The variable e bounds products of the form |a+b| times a matrix
entry. The two prices on the left correspond to columns i and j. -/
noncomputable section
namespace CQC.Cover.Columns
set_option maxHeartbeats 800000

theorem transfer {d w u e : ℝ} (hw : 0 ≤ w)
    (h : d ≤ 4*|u|) (he : |u| * w ≤ e) : d*w ≤ 4*e := by
  linarith only [mul_le_mul_of_nonneg_right h hw, he]

theorem opposite {a b c : ℝ} (h₁ : 4*|a+b| < |a-b|)
    (h₂ : 4*|a+c| < |a-b|) :
    |a-b| ≤ 4/3*|a+a| ∧ |a-b| ≤ 4/3*|b+b| ∧ |a-b| ≤ 4/3*|c+b| := by
  have h (z : ℝ) : |a-b| ≤ |a+z| + |z+b| := by
    have k := abs_sub (a+z) (z+b)
    rwa [show (a+z)-(z+b) = a-b by ring] at k
  refine ⟨?_,?_,?_⟩
  · linarith only [h a,h₁]
  · linarith only [h b,h₁]
  linarith only [h c,h₂]

theorem band {d w u e : ℝ} (hw : 0 ≤ w)
    (h : d ≤ 4/3*|u|) (he : |u| * w ≤ e) : d*w ≤ 4/3*e := by
  linarith only [mul_le_mul_of_nonneg_right h hw, he]

theorem price {a b c q h d e I J x y z u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (h₁ : |a+b| * x ≤ e) (h₂ : |a+c| * y ≤ e) (h₃ : |a+a| * z ≤ e)
    (h₄ : |b+b| * u ≤ e) (h₅ : |c+b| * v ≤ e)
    (m₁ : I ≤ |a-b| * x + 9*d) (m₂ : I ≤ |a-b| * y + 9*d)
    (m₃ : q/2 ≤ h → I ≤ 2*(|a-b| * z) + 9*d)
    (m₄ : h ≤ q/2 → J ≤ 2*(|a-b| * u + |a-b| * v) + 5*d) :
    I ≤ 6*e + 9*d ∨ J ≤ 6*e + 9*d := by
  rcases le_or_gt |a-b| (4*|a+b|) with p|p
  · left
    linarith only [m₁,transfer hx p h₁,he]
  rcases le_or_gt |a-b| (4*|a+c|) with s|s
  · left
    linarith only [m₂,transfer hy s h₂,he]
  obtain ⟨ha,hb,hc⟩ := opposite p s
  rcases le_total (q/2) h with t|t
  · left
    linarith only [m₃ t,band hz ha h₃,he]
  right
  linarith only [m₄ t,band hu hb h₄,band hv hc h₅,hd,he]

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.transfer
#print axioms CQC.Cover.Columns.opposite
#print axioms CQC.Cover.Columns.band
#print axioms CQC.Cover.Columns.price
