import CQC.EdgeComparison

/-! Connection to signed scores of actual density matrices. -/

noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

variable {Q R : Setting} {M : Mat AB}

theorem cost_agrees (u v : ℝ) :
    corrected (79/100) u v = Edge.diskCost u v := by
  rw [corrected,Plane.phi,Edge.diskCost,scalar u,scalar v,Edge.c]
  ring

theorem d_agrees {z : ℝ} (hz : z^2 < 1) : d z = Edge.h (z^2) := by
  by_cases e : z = 0
  · subst z
    norm_num [d,Edge.h,Edge.moment,Edge.value,MomentLift.unit_power]
  rw [d,if_neg e,← slope_abs,Edge.f_decomp (sq_nonneg z) hz,
    add_sub_cancel_left,mul_div_cancel_left₀ _ (pow_ne_zero 2 e)]

theorem cap_score_bound (hp : unbiased Q.first R.first) (hm : M.PosSemidef) (j : B) :
    |scores Q.first Q.second M j| ≤ 1 := by
  let W := condA Q.second M j
  have e := ball hp (condA_psd Q.second hm j)
  unfold scores
  rw [abs_le]
  constructor <;> nlinarith only [e,sq_nonneg (u R.first W),sq_nonneg (w Q.first R.first W)]

theorem cap_trace_bound (hp : unbiased Q.first R.first) (hm : M.PosSemidef)
    (hz : |mean (bornTable Q M)| ≤ 32/1000) :
    squareTrace (centeredScore Q M) ≤ (1+32/1000)^2 := by
  have h (j : B) : (center Q M j)^2 ≤ (1+32/1000)^2 := by
    have e := (abs_sub (scores Q.first Q.second M j) (mean (bornTable Q M))).trans
      (add_le_add (cap_score_bound hp hm j) hz)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [squareTrace,← mapped_id,mapped_product,← observed_total Q.second]
  have hs : observed Q.second (mapped Q M (fun t => id t*id t)) =
      fun j => (center Q M j)^2 := by
    unfold mapped
    simp only [id_eq,← sq]
    exact observed_spectrum (likelihood_resolves _ _)
  rw [hs,Fin.sum_univ_three]
  linarith only [h 0,h 1,h 2]

theorem cap_resolve (Q : Setting) (M : Mat AB) (r : ℝ) :
    Resolves (r • centeredScore Q M) Q.second (fun i => r*center Q M i) := by
  have h : Resolves (centeredScore Q M) Q.second (center Q M) := by
    rw [← mapped_id]
    exact likelihood_resolves Q.second _
  unfold Resolves at h ⊢
  rw [Matrix.mul_smul,Matrix.smul_mul,h]
  ext i j : 1
  simp only [diagR,Matrix.smul_apply,diagonal_apply]
  split <;> simp [Complex.real_smul]

theorem orient_band {x u : ℝ} (hx : 1999/2000 ≤ |x|) (hx' : |x| ≤ 1) (hu : |u| ≤ 1) :
    -2 ≤ Edge.orient x*(u-x) ∧ Edge.orient x*(u-x) ≤ 1/100 := by
  have ho : |Edge.orient x| = 1 := by unfold Edge.orient;split <;>norm_num
  have e : |Edge.orient x*u| ≤ 1 := by rwa [abs_mul,ho,one_mul]
  rw [mul_sub,(Edge.orient_id x).1]
  exact ⟨by linarith only [(abs_le.mp e).1,hx'],by linarith only [(abs_le.mp e).2,hx]⟩

theorem cap_admissible (hp : paired Q R) (hs : State M)
    (p : Edge.Biased (mean (bornTable Q M)) (mean (bornTable R M))) (r : ℝ) :
    admissible (qroot (redB M)) (r • centeredScore R M)
      (Edge.orient (mean (bornTable Q M)) • centeredScore Q M) := by
  have hb := redB_psd hs.1
  refine ⟨qroot_star hb,?_,?_,?_,R.second,Q.second,_,_,unbiased_reverse hp.2,
    cap_resolve _ _ _,cap_resolve _ _ _,fun i => ?_⟩
  · rw [qroot_square hb,redB_trace,hs.2,Complex.one_re]
  · rw [qroot_square hb,exp_scale,score_centered R hs,mul_zero]
  · rw [qroot_square hb,exp_scale,score_centered Q hs,mul_zero]
  exact orient_band p.large p.tall.lt.le (cap_score_bound hp.1 hs.1 i)

end CQC.Cover.Physical.Bloch
