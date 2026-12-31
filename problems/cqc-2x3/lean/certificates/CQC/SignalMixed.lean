import CQC.SignalCoefficients
import CQC.SignalDet
import CQC.SignalFiber

/-! A sign comparison on the entire rectangle. The qubit signals can
both be mixed. The constant is best possible already at pure corners. -/
noncomputable section
namespace CQC.TwoSignals
open CQC.Cover.Physical CQC.Entropy Blocks
open scoped Matrix ComplexOrder
set_option maxHeartbeats 9000000

variable {a b c d y z p : ℝ}

theorem in_ball (ha : a^2+b^2+y^2 ≤ 1) :
    ∃ u : ℝ, a^2+b^2+u^2 = 1 ∧ |y| ≤ u := by
  have h : 0 ≤ 1-a^2-b^2 := by linarith only [ha,sq_nonneg y]
  have e : a^2+b^2+(Real.sqrt (1-a^2-b^2))^2 = 1 := by
    rw [Real.sq_sqrt h]
    ring
  exact ⟨_,e,(ball_section (Real.sqrt_nonneg _) e).mp ha⟩

theorem shifted_pair (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : a^2+b^2+y^2 ≤ 1) (hb : c^2+d^2+z^2 ≤ 1) {t : ℝ} (ht : 0 < t) :
    let S := prepare a b c d p (y,z)
    let T := prepare a b c d p (y,-z)
    let δ := p*(1-p)*(y*z)
    ∃ A B U V : ℝ,
      Shift.shifted (redA S) t = (A : ℂ) ∧ Shift.shifted (redA T) t = (B : ℂ) ∧
      Shift.shifted S t = (U : ℂ) ∧ Shift.shifted T t = (V : ℂ) ∧
      B = A+δ ∧ V = U+t^4*δ/3 ∧ t^4*A ≤ U ∧ B ≤ (t+1/2)^2 := by
  have hu : 0 ≤ volume a b y p :=
    mul_nonneg (sq_nonneg _) (div_nonneg (by linarith only [ha]) (by norm_num))
  have hv : 0 ≤ volume c d z (1-p) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (by linarith only [hb]) (by norm_num))
  have hw : 0 ≤ coupling a b c d y z p := by
    apply mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
    unfold overlap
    linarith only [ha,hb,sq_nonneg (a+c),sq_nonneg (b+d),sq_nonneg (y+z)]
  have l := preparation a b c d y z ha hp ht
  have r := preparation a b c d y (-z) ha hp ht
  refine ⟨_,_,_,_,l.1,r.1,l.2,r.2,?_,?_,Blocks.lower hp hp' hu hv hw ht,
    Blocks.upper a b c d y (-z) p t⟩
  · dsimp only [small,volume,coupling,overlap]
    ring
  dsimp only [large,volume,coupling,overlap]
  ring

/-- Actual gaps in bits. Either hidden coordinate can vanish. The two
signals may have unequal purities and the two fixed Bob labels have
squared overlap one third. -/
theorem mixed_signs (hp : 0 ≤ p) (hp' : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : a^2+b^2+y^2 ≤ 1) (hb : c^2+d^2+z^2 ≤ 1) :
    constant*p*(1-p)*(y*z) ≤
      gaps first second a b c d p (y,-z) - gaps first second a b c d p (y,z) := by
  obtain ⟨u,hu,mu⟩ := in_ball ha
  obtain ⟨v,hv,mv⟩ := in_ball hb
  have hm : State (prepare a b c d p (y,z)) := prepare_state hu hv ⟨hp,hp'⟩ ⟨mu,mv⟩
  have hn : State (prepare a b c d p (y,-z)) :=
    prepare_state hu hv ⟨hp,hp'⟩ ⟨mu,by simpa only [abs_neg] using mv⟩
  have he := (marginals a b c d p (y,-z)).2.trans (marginals a b c d p (y,z)).2.symm
  have hδ := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) (mul_nonneg hy hz)
  have e := Shift.matrices hm hn he hδ (fun _ ht => shifted_pair hp hp' ha hb ht)
  unfold gaps defect
  simp only [(tables _ _ _ _ _ _).1,(tables _ _ _ _ _ _).2,sub_sub_sub_cancel_right]
  exact le_trans (le_of_eq (by ring)) e

theorem mixed_best {K : ℝ}
    (claim : ∀ a b c d y z p : ℝ, 0 < p → p < 1 → 0 ≤ y → 0 ≤ z →
      a^2+b^2+y^2 ≤ 1 → c^2+d^2+z^2 ≤ 1 →
      K*p*(1-p)*(y*z) ≤ gaps first second a b c d p (y,-z) -
        gaps first second a b c d p (y,z)) :
    K ≤ constant := by
  apply best_for_data
  exact fun a b c d y z p hp hp' hy hz ha hb => claim a b c d y z p hp hp' hy hz ha.le hb.le

end CQC.TwoSignals
#print axioms CQC.TwoSignals.in_ball
#print axioms CQC.TwoSignals.shifted_pair
#print axioms CQC.TwoSignals.mixed_signs
#print axioms CQC.TwoSignals.mixed_best
