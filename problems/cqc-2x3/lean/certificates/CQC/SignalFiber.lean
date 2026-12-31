import CQC.SignalResult

/-! Describe compatibility by the data themselves. A candidate may use
any interior mixing weight and any two vectors in the closed Bloch ball.
The conclusion identifies all possible joint states and all their gaps. -/
noncomputable section
namespace CQC.TwoSignals
open CQC.Cover.Physical Set
open scoped Matrix ComplexOrder
set_option maxHeartbeats 4200000

def compatible (a b c d p : ℝ) : Set (Mat AB) :=
  {M | bornTable first M = qTable b d p ∧ bornTable second M = rTable a c p ∧
    ∃ (s t l r k : ℝ) (w : ℝ × ℝ), 0 < k ∧ k < 1 ∧
      s^2+t^2+w.1^2 ≤ 1 ∧ l^2+r^2+w.2^2 ≤ 1 ∧ M = prepare s t l r k w}

variable {a b c d p u v : ℝ}

theorem ball_section {a b u y : ℝ} (hu : 0 ≤ u) (ha : a^2+b^2+u^2 = 1) :
    a^2+b^2+y^2 ≤ 1 ↔ |y| ≤ u := by
  rw [← sq_le_sq₀ (abs_nonneg y) hu,sq_abs]
  constructor <;> intro h <;> linarith only [h,ha]

theorem possible_states (hp : 0 < p) (hp' : p < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : a^2+b^2+u^2 = 1) (hs : c^2+d^2+v^2 = 1) :
    compatible a b c d p = prepare a b c d p '' rectangle u v := by
  apply Subset.antisymm
  · rintro _ ⟨q,r,s,t,l,f,k,w,_,_,hy,hz,rfl⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := recover_parameters hp hp'
      (q.symm.trans (tables s t l f k w).1) (r.symm.trans (tables s t l f k w).2)
    exact ⟨w,⟨(ball_section hu ht).mp hy,(ball_section hv hs).mp hz⟩,rfl⟩
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨(tables _ _ _ _ _ w).1,(tables _ _ _ _ _ w).2,
    a,b,c,d,p,w,hp,hp',(ball_section hu ht).mpr hw.1,(ball_section hv hs).mpr hw.2,rfl⟩

/-- Equality of sets proves both the two bounds and attainability of
every intermediate gap by a normalized positive semidefinite matrix. -/
theorem gap_range (hp : 0 < p) (hp' : p < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : a^2+b^2+u^2 = 1) (hs : c^2+d^2+v^2 = 1) :
    (∀ M ∈ compatible a b c d p, State M) ∧
    defect first second '' compatible a b c d p =
      Icc (defect first second (prepare a b c d p (0,0)))
        (defect first second (prepare a b c d p (u,-v))) := by
  rw [possible_states hp hp' hu hv ht hs]
  constructor
  · rintro _ ⟨w,hw,rfl⟩
    exact prepare_state ht hs ⟨hp.le,hp'.le⟩ hw
  rw [image_image]
  exact (at_fixed_data hp hp' hu hv ht hs).1

theorem strict_signs (hp : 0 < p) (hp' : p < 1)
    (hu : 0 < u) (hv : 0 < v) (ht : a^2+b^2+u^2 = 1) (hs : c^2+d^2+v^2 = 1) :
    defect first second (prepare a b c d p (u,v)) <
      defect first second (prepare a b c d p (u,-v)) := by
  apply sub_pos.mp
  refine lt_of_lt_of_le ?_ (at_fixed_data hp hp' hu.le hv.le ht hs).2
  have hk := sub_pos.mpr hp'
  unfold constant
  positivity

end CQC.TwoSignals
#print axioms CQC.TwoSignals.ball_section
#print axioms CQC.TwoSignals.possible_states
#print axioms CQC.TwoSignals.gap_range
#print axioms CQC.TwoSignals.strict_signs
