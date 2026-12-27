import CQC.StateLimit
import CQC.FixedInterior

/-! Convergence of the reserve and defect under mixing with any
fixed interior state. The interpolated qubit means are exact.
All three entropy limits include singular endpoints. -/
noncomputable section
namespace CQC.Cover.Physical.Limits
open Matrix CQC.Entropy CQC.Cover.Boundary Filter Topology
open scoped Matrix ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def blend (X Y : Mat ι) (t : ℝ) := (1-t) • X + t • Y

omit [DecidableEq ι] in
theorem blend_full {X Y : Mat ι} (hx : X.PosSemidef) (hy : Y.PosDef)
    {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : (blend X Y t).PosDef := by
  have h : ((1-t) • X).PosSemidef := by
    refine ⟨?_,fun v => ?_⟩
    · rw [IsHermitian,conjTranspose_smul,star_trivial,hx.1.eq]
    rw [smul_mulVec_assoc,dotProduct_smul,Complex.real_smul]
    have hp : 0 ≤ ((1-t : ℝ) : ℂ) := by
      simp only [Complex.le_def,Complex.zero_re,Complex.zero_im,Complex.ofReal_re,
        Complex.ofReal_im,and_true]
      exact sub_nonneg.mpr h1
    exact mul_nonneg hp (hx.2 v)
  exact (definite_scale hy ht).posSemidef_add h

theorem left_blend (M N : Mat AB) (t : ℝ) :
    redA (blend M N t) = blend (redA M) (redA N) t := by
  ext i j : 1
  simp only [redA,blend,Matrix.sum_apply,submatrix_apply,Matrix.add_apply,
    smul_apply,Finset.sum_add_distrib,Finset.smul_sum]

theorem right_blend (M N : Mat AB) (t : ℝ) :
    redB (blend M N t) = blend (redB M) (redB N) t := by
  ext i j : 1
  simp only [redB,blend,Matrix.sum_apply,submatrix_apply,Matrix.add_apply,
    smul_apply,Finset.sum_add_distrib,Finset.smul_sum]

theorem blend_interior {M N : Mat AB} (hm : State M) (hn : Interior N)
    {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : Interior (blend M N t) := by
  refine ⟨blend_full hm.1 hn.1 ht h1,?_,?_,?_⟩
  · rw [blend,trace_add,trace_smul,trace_smul,hm.2,hn.2.1,← add_smul,sub_add_cancel,
      one_smul]
  · rw [left_blend]
    exact blend_full (redA_psd hm.1) hn.2.2.1 ht h1
  rw [right_blend]
  exact blend_full (redB_psd hm.1) hn.2.2.2 ht h1

theorem mean_blend (Q : Setting) (M N : Mat AB) (t : ℝ)
    (he : mean (bornTable Q N) = mean (bornTable Q M)) :
    mean (bornTable Q (blend M N t)) = mean (bornTable Q M) := by
  rw [born_mean,born_mean] at he
  rw [born_mean,born_mean,left_blend,blend]
  simp only [bias,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,Complex.add_re,
    Complex.smul_re,smul_eq_mul]
  unfold bias at he
  rw [he]
  ring

def path (M N : Mat AB) (n : ℕ) := blend M N (1/((n:ℝ)+1))

theorem interior {M N : Mat AB} (hm : State M) (hn : Interior N) (n : ℕ) :
    Interior (path M N n) := by
  apply blend_interior hm hn (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  simp

theorem limit (M N : Mat AB) : Tendsto (path M N) atTop (𝓝 M) := by
  have hc : Continuous (blend M N) := by unfold blend; fun_prop
  simpa only [Function.comp_def,path,blend,sub_zero,one_smul,zero_smul,add_zero] using
    (hc.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)

theorem left_continuous : Continuous redA := by
  unfold redA
  exact continuous_finset_sum _ fun _ _ => continuous_id.matrix_submatrix _ _

theorem right_continuous : Continuous redB := by
  unfold redB
  exact continuous_finset_sum _ fun _ _ => continuous_id.matrix_submatrix _ _

theorem table_continuous (Q : Setting) : Continuous (bornTable Q) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact Complex.continuous_re.comp
    (((continuous_const.mul continuous_id).mul continuous_const).matrix_elem (i,j) (i,j))

variable {M N : Mat AB}

theorem quantum_limit (hm : State M) (hn : Interior N) :
    Tendsto (fun n => quantum (path M N n)) atTop (𝓝 (quantum M)) := by
  have hi := interior hm hn
  have hj := limit M N
  exact ((entropy_limit (redA_psd hm.1).1 (fun n => (hi n).2.2.1.posSemidef)
    (fun n => (redA_trace _).trans (hi n).2.1)
    (left_continuous.continuousAt.tendsto.comp hj)).add
    (entropy_limit (redB_psd hm.1).1 (fun n => (hi n).2.2.2.posSemidef)
    (fun n => (redB_trace _).trans (hi n).2.1)
    (right_continuous.continuousAt.tendsto.comp hj))).sub
    (entropy_limit hm.1.1 (fun n => (hi n).1.posSemidef) (fun n => (hi n).2.1) hj)

theorem defect_limit (hm : State M) (hn : Interior N) (Q R : Setting) :
    Tendsto (fun n => defect Q R (path M N n)) atTop (𝓝 (defect Q R M)) := by
  have hi (S : Setting) := (information_continuous.comp (table_continuous S)).continuousAt.tendsto.comp
    (limit M N)
  exact (quantum_limit hm hn).sub ((hi Q).add (hi R))

theorem reserve_limit (hm : State M) (hn : Interior N) (Q R : Setting) :
    Tendsto (fun n => reserve Q R (path M N n)) atTop (𝓝 (reserve Q R M)) := by
  have c : Continuous mean := by unfold mean; fun_prop
  have table (S : Setting) : Tendsto (fun n => bornTable S (path M N n))
      atTop (𝓝 (bornTable S M)) := (table_continuous S).continuousAt.tendsto.comp (limit M N)
  have avg (S : Setting) := c.continuousAt.tendsto.comp (table S)
  have var (S : Setting) := variance_limit
    (fun n => born_nonnegative S (interior hm hn n).1.posSemidef) (table S)
  exact (((avg Q).pow 2).mul (var R)).add (((avg R).pow 2).mul (var Q))

end CQC.Cover.Physical.Limits
