import CQC.SmallTangent
import CQC.SmallRadial

/-! The local price of the discarded coordinate. Only the two
retained means are restricted. The conditional scores range throughout
the open ball and the third mean is unrestricted. -/
noncomputable section
namespace CQC.Small
open CQC.Hidden Finset

variable {ι : Type*} [Fintype ι] {x z y : ℝ}

theorem squared_average (Q : Ensemble ι x z y) (hx : |x| ≤ 1/5) (hz : |z| ≤ 1/5) :
    M (17/20) x z*y^2 ≤ ∑ i, Q.p i*(M (17/20) (Q.u i) (Q.v i)*Q.w i^2) := by
  obtain ⟨a,b,h⟩ := local_support hx hz
  let F := M (17/20) x z
  have hi (i : ι) : Q.u i^2+Q.v i^2 < 1 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans_lt (Q.ball i)
  have ht (i : ι) :
      2*F*y*Q.w i-(F-((Q.u i-x)*a+(Q.v i-z)*b))*y^2 ≤
        M (17/20) (Q.u i) (Q.v i)*Q.w i^2 := by
    rw [mul_comm _ a,mul_comm _ b]
    exact quadratic_support (M_pos (by norm_num) (hi i)) (h _ _ (hi i)) _ _
  calc
    _ = ∑ i, Q.p i*(2*F*y*Q.w i-(F-((Q.u i-x)*a+(Q.v i-z)*b))*y^2) := by
      conv_rhs =>
        arg 2; ext i; rw [mul_comm (2*F*y)]
      simp only [mul_sub,mul_add,← mul_assoc,
        sum_add_distrib,sum_sub_distrib,← sum_mul,Q.first,Q.second,Q.third,Q.mass]
      dsimp [F]
      ring
    _ ≤ _ := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ht i) (Q.pos i))

theorem local_gain (Q : Ensemble ι x z y) (hx : |x| ≤ 1/5) (hz : |z| ≤ 1/5) :
    17/20*((∑ i, Q.p i*(Q.w i^2*f (Q.v i^2))) - y^2*f (z^2)) ≤
      2*(holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+z^2+y^2) -
        holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+z^2)) := by
  have h := squared_average Q hx hz
  have b := radius_excess Q
  simp only [excess4,increment,radius_sq,mul_sub,sum_sub_distrib] at b
  have he (u v w p : ℝ) : p*(M (17/20) u v*w^2) =
      p*(w^2*f (u^2+v^2)) - 17/20*(p*(w^2*f (v^2))) := by
    unfold M; ring
  simp only [he,sum_sub_distrib,← mul_sum] at h
  unfold M at h
  unfold holevo
  linarith only [h,b]

end CQC.Small
