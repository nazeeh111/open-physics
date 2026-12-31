import CQC.SignalModel
import CQC.SignalReflect
import CQC.FiberContinuity

/-! The scalar interval theorem applied to the actual joint matrices.
A pair of fixed tables is sufficient. The next application will identify
both tables explicitly in the standard and Fourier settings. -/
noncomputable section
namespace CQC.TwoSignals
open Matrix CQC.Signals CQC.Cover.Physical CQC.Entropy CQC.Lift
open Set
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 5600000

theorem convex_box (u v : ℝ) : Convex ℝ (rectangle u v) := by
  intro x hx y hy r s hr hs h
  have bound {a b w : ℝ} (ha : |a| ≤ w) (hb : |b| ≤ w) : |r*a+s*b| ≤ w := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha hr)
      (mul_le_mul_of_nonneg_left hb hs)).trans_eq
      (by rw [← add_mul,h,one_mul])
  exact ⟨bound hx.1 hy.1,bound hx.2 hy.2⟩

theorem continuous_spin (a b : ℝ) (i j : Fin 2) :
    Continuous (fun y : ℝ => spin a b y i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [spin,Complex.mk_eq_add_mul_I] <;> fun_prop

theorem continuous_prepare (a b c d p : ℝ) (i j : AB) :
    Continuous (fun w : ℝ × ℝ => prepare a b c d p w i j) := by
  simp only [prepare,mixture,Matrix.add_apply,Matrix.smul_apply,kronecker_apply]
  exact (((continuous_spin a b _ _).comp continuous_fst).mul
    continuous_const).const_smul p |>.add
      (((continuous_spin c d _ _).comp continuous_snd).mul continuous_const |>.const_smul (1-p))

theorem continuous_quantum (a b c d p : ℝ) :
    Continuous (fun w : ℝ × ℝ => quantum (prepare a b c d p w)) := by
  have h := continuous_prepare a b c d p
  have l := prepare_hermitian a b c d p
  have g : Continuous (fun w => vonNeumann (redA (prepare a b c d p w))) := by
    refine spectral_continuous (M := fun w => redA (prepare a b c d p w)) ?_ ?_
    · intro i j
      simp only [redA,Fin.sum_univ_three,add_apply,submatrix_apply]
      exact ((h _ _).add (h _ _)).add (h _ _)
    intro w
    change (redA (prepare a b c d p w)).IsHermitian
    rw [redA,Fin.sum_univ_three]
    exact (((l w).submatrix _).add ((l w).submatrix _)).add ((l w).submatrix _)
  have k : Continuous (fun w => vonNeumann (redB (prepare a b c d p w))) := by
    simp only [(marginals _ _ _ _ _ _).2]
    exact continuous_const
  exact (g.add k).sub (spectral_continuous h l)

def gaps (Q R : Setting) (a b c d p : ℝ) (w : ℝ × ℝ) :=
  defect Q R (prepare a b c d p w)

variable {a b c d p u v : ℝ} {Q R : Setting}

theorem interval_of_tables (hp : 0 < p) (hp' : p < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : a^2+b^2+u^2 = 1) (hs : c^2+d^2+v^2 = 1)
    (frames : paired Q R)
    (tq : ∀ w, bornTable Q (prepare a b c d p w) = bornTable Q (prepare a b c d p (0,0)))
    (tr : ∀ w, bornTable R (prepare a b c d p w) = bornTable R (prepare a b c d p (0,0))) :
    gaps Q R a b c d p '' rectangle u v =
      Icc (gaps Q R a b c d p (0,0)) (gaps Q R a b c d p (u,-v)) ∧
    constant*p*(1-p)*(u*v) ≤ gaps Q R a b c d p (u,-v) - gaps Q R a b c d p (u,v) := by
  let meas := mutualBits (bornTable Q (prepare a b c d p (0,0))) +
              mutualBits (bornTable R (prepare a b c d p (0,0)))
  have eq (w : ℝ × ℝ) : gaps Q R a b c d p w = quantum (prepare a b c d p w) - meas := by
    unfold gaps defect meas
    rw [tq w,tr w]
  have conv : ConvexOn ℝ (rectangle u v) (gaps Q R a b c d p) := by
    refine ⟨convex_box u v,?_⟩
    intro x hx y hy t s t0 s0 one
    have f (w : ℝ × ℝ) (hw : w ∈ rectangle u v) :=
      prepare_state ht hs (show p ∈ Icc (0:ℝ) 1 from ⟨hp.le,hp'.le⟩) hw
    have same := (marginals a b c d p y).2.trans (marginals a b c d p x).2.symm
    rw [gaps,prepare_affine _ _ _ _ _ _ _ one]
    exact fixed_gap frames (f x hx) (f y hy) same ((tq y).trans (tq x).symm)
      ((tr y).trans (tr x).symm) t0 s0 one
  have cont : Continuous (gaps Q R a b c d p) := by
    rw [funext eq]
    exact (continuous_quantum a b c d p).sub continuous_const
  apply phase_range (measured := meas) hp hp' hu hv ht hs conv cont.continuousOn
  · intro y z
    rw [eq,eq,← show (prepare a b c d p (y,z))ᵀ =
      prepare a b c d p (-y,-z) from prepare_transpose _ _ _ _ _ _,
      transpose_quantum (prepare_hermitian _ _ _ _ _ _)]
  · rw [eq,corner_info hp.le hp'.le ht (show c^2+d^2+(-v)^2 = 1 by rwa [neg_sq])]
  rw [eq,corner_info hp.le hp'.le ht hs]

end CQC.TwoSignals
#print axioms CQC.TwoSignals.convex_box
#print axioms CQC.TwoSignals.continuous_spin
#print axioms CQC.TwoSignals.continuous_prepare
#print axioms CQC.TwoSignals.continuous_quantum
#print axioms CQC.TwoSignals.interval_of_tables
