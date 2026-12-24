import CQC.CoverGibbs
import CQC.CoverMarginals
import CQC.CoverTransition
import CQC.CoverReduction

/-! Mutual information vanishes exactly on product states. The
subadditivity and product statements have no regional hypotheses.
Only for the final strict estimate do we use the four regional inputs. -/

noncomputable section
namespace CQC.Cover.Physical
open CQC.Entropy CQC.Cover.Gibbs CQC.Cover.Boundary CQC.Cover.Relative
open Matrix Finset Filter Topology
open scoped Matrix ComplexOrder Kronecker

theorem tensor_resolution {M : Mat AB} {S : Setting} {a : A → ℝ} {b : B → ℝ}
    (ha : Resolves (redA M) S.first a) (hb : Resolves (redB M) S.second b) :
    star (tensor S) * productOfMarginals M * tensor S =
      diagR (fun r => a r.1 * b r.2) := by
  unfold Resolves at ha hb
  rw [product_measurement, ha, hb]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [diagR, kronecker_apply, diagonal_apply, Prod.mk.injEq, Complex.ofReal_mul]
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi,hj]

theorem spectral_coupling {M : Mat AB} {S : Setting} {V : Frame AB} {u : AB → ℝ}
    {a : A → ℝ} {b : B → ℝ} (hs : State M) (hu : ∀ k, 0 ≤ u k) (h : Resolves M V u)
    (ha : Resolves (redA M) S.first a) (hb : Resolves (redB M) S.second b) :
    Coupling (weights S V) u a b := by
  refine ⟨(fun _ _ => Complex.normSq_nonneg _), hu, ?_,
    rows_total S V, columns_total S V, ?_, ?_⟩
  · have e : trace (diagR u) = 1 := by
      unfold Resolves at h
      rw [← h, trace_mul_cycle, onto, one_mul, hs.2]
    apply Complex.ofReal_injective
    simpa only [diagR, trace_diagonal, Complex.ofReal_sum, Complex.ofReal_one] using e
  · intro i
    simp_rw [diagonal_transport S h]
    show firstMarg (bornTable S M) i = a i
    unfold Resolves at ha
    rw [first_table, ha, diagR, diagonal_apply_eq, Complex.ofReal_re]
  · intro j
    simp_rw [diagonal_transport S h]
    show secondMarg (bornTable S M) j = b j
    unfold Resolves at hb
    rw [second_table, hb, diagR, diagonal_apply_eq, Complex.ofReal_re]

theorem subadditivity {M : Mat AB} (hs : State M) :
    0 ≤ quantum M ∧ (quantum M = 0 ↔ M = productOfMarginals M) := by
  let h := hs.1.isHermitian
  let ha := (redA_psd hs.1).isHermitian
  let hb := (redB_psd hs.1).isHermitian
  let S : Setting := ⟨ha.eigenvectorUnitary,hb.eigenvectorUnitary⟩
  have e := spectral_coupling (S := S) hs hs.1.eigenvalues_nonneg
    (canonical h) (canonical ha) (canonical hb)
  have t := tensor_resolution (S := S) (canonical ha) (canonical hb)
  rw [quantum, entropy_eq ha (canonical ha), entropy_eq hb (canonical hb),
    entropy_eq h (canonical h)]
  exact ⟨(entropy_difference e).1,
    (entropy_difference e).2.trans (matches_spectrum (canonical h) t)⟩

theorem product_zero {M : Mat AB} (hs : State M) (he : M = productOfMarginals M)
    (Q R : Setting) : defect Q R M = 0 := by
  have z (S : Setting) : mutualBits (bornTable S M) = 0 :=
    (independent_table (born_nonnegative S hs.1)
      (by rw [born_total, hs.2, Complex.one_re])).2.mpr (product_table hs he S)
  rw [defect, (subadditivity hs).2.mpr he, z Q, z R, add_zero, sub_zero]

theorem closed_disk {M : Mat AB} (hs : State M) {Q R : Setting} (hp : paired Q R) :
    smallMean Q R M ^ 2 + largeMean Q R M ^ 2 ≤ 1 := by
  have hq := (path_mean Q M).abs
  have hr := (path_mean R M).abs
  exact le_of_tendsto' (((hq.min hr).pow 2).add ((hq.max hr).pow 2))
    (fun n => (mean_disk hp (path_full hs n)).le)

theorem strict_if_biased (h : Application.Inputs)
    {Q R : Setting} (hp : paired Q R) {M : Mat AB} (hs : State M)
    (hb : 0 < smallMean Q R M) (hn : M ≠ productOfMarginals M) :
    0 < defect Q R M := by
  have hpos := pow_pos hb 2
  have h1 : 0 < 1 - largeMean Q R M ^ 2 := by linarith only [hpos,closed_disk hs hp]
  have hr : 0 < rate Q R M := mul_pos (mul_pos (by norm_num) hpos) h1
  have he : 0 < quantum M :=
    (subadditivity hs).1.lt_of_ne (Ne.symm (mt (subadditivity hs).2.mp hn))
  exact lt_of_lt_of_le (mul_pos (div_pos hr (by positivity)) he)
    (Application.relative_from_regions h hp hs)

theorem biased_equality (h : Application.Inputs)
    {Q R : Setting} (hp : paired Q R) {M : Mat AB} (hs : State M)
    (hb : 0 < smallMean Q R M) :
    defect Q R M = 0 ↔ M = productOfMarginals M := by
  refine ⟨fun hz => ?_, fun e => product_zero hs e Q R⟩
  by_contra hn
  exact (strict_if_biased h hp hs hb hn).ne' hz

end CQC.Cover.Physical
