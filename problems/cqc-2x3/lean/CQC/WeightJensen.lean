import CQC.WeightSupport

/-! The two-axis test yields a three-axis inequality for all finite
Bloch ensembles, including pure states and zero weights. -/

open CQC.MomentLift Finset
noncomputable section
namespace CQC.Hidden.Weights

variable {ι : Type*} [Fintype ι] {a b x y z : ℝ}

theorem pot_jensen (Q : Ensemble ι x y z) (hb : 0 ≤ b)
    (ha : b ≤ a) (ha' : a ≤ 1) (test : PairTest a b) :
    ∑ i, Q.p i*pot a b (Q.u i) (Q.v i) (Q.w i) ≤ pot a b x y z := by
  have h₀ := mean_ball Q
  let c := coeff a (x^2+y^2+z^2) x
  let d := coeff b (x^2+y^2+z^2) y
  let e := coeff b (x^2+y^2+z^2) z
  calc
    _ ≤ ∑ i, Q.p i*(pot a b x y z+(Q.u i-x)*c+(Q.v i-y)*d+(Q.w i-z)*e) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (Weights.support hb ha ha' test h₀ (Q.ball i)) (Q.pos i)
    _ = _ := by
      simp only [mul_add,← mul_assoc,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,
        Q.first,Q.second,Q.third,Q.mass]
      ring

theorem g_cont : Continuous MomentLift.g := by
  have hp : Continuous (fun t : ℝ => (1+t)*Real.log (1+t)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id')
  have hm : Continuous (fun t : ℝ => (1-t)*Real.log (1-t)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
  exact (hp.add hm).div_const 2

theorem pot_closed (Q : ClosedLaw ι x y z) (hb : 0 ≤ b)
    (ha : b ≤ a) (ha' : a ≤ 1) (test : PairTest a b) :
    ∑ i, Q.p i*pot a b (Q.u i) (Q.v i) (Q.w i) ≤ pot a b x y z := by
  let F := fun x y z => -pot a b x y z
  have hc : ∀ u v w : ℝ, u^2+v^2+w^2 ≤ 1 →
      ContinuousAt (fun t : ℝ => F (t*u) (t*v) (t*w)) 1 := by
    intro u v w _
    have hg := g_cont
    unfold F pot
    fun_prop
  have h0 : ∀ t ∈ Set.Ioo (0:ℝ) 1,
       F (t*x) (t*y) (t*z) ≤ ∑ i, Q.p i*F (t*Q.u i) (t*Q.v i) (t*Q.w i) := by
    intro t ht
    simp only [F,mul_neg,sum_neg_distrib,neg_le_neg_iff]
    exact pot_jensen (shrink Q ht) hb ha ha' test
  simpa only [F,mul_neg,sum_neg_distrib,neg_le_neg_iff] using radial_limit Q F hc h0

def single (p u : ι → ℝ) (x : ℝ) :=
  (∑ i, p i*MomentLift.g (u i))-MomentLift.g x

def chi (Q : ClosedLaw ι x y z) :=
  holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+y^2+z^2)

theorem single_eq (p u : ι → ℝ) (x : ℝ) :
    single p u x = holevo p (fun i => u i^2) (x^2) := by
  simp only [single,holevo,energy,Real.sqrt_sq_eq_abs,g_abs,mul_left_comm (p _) 2,← mul_sum]
  ring

theorem weights (Q : ClosedLaw ι x y z) (hb : 0 ≤ b)
    (ha : b ≤ a) (ha' : a ≤ 1) (test : Good a b) :
    a*single Q.p Q.u x+b*single Q.p Q.v y+b*single Q.p Q.w z ≤ chi Q := by
  have ht := two_axes (hb.trans ha) hb ha' (ha.trans ha') test
  have hh := pot_closed Q hb ha ha' ht
  unfold pot at hh
  simp only [mul_sub,mul_add,mul_left_comm (Q.p _) a,mul_left_comm (Q.p _) b,
    sum_add_distrib,sum_sub_distrib,← mul_sum] at hh
  simp only [chi,holevo,energy,single,mul_left_comm (Q.p _) 2,← mul_sum]
  linarith only [hh]

end CQC.Hidden.Weights
