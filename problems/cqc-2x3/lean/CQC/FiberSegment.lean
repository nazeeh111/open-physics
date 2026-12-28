import CQC.FiberRank
import CQC.FiberContinuity
import Mathlib.Topology.Order.IntermediateValue

/-! A rank-preserving intermediate value theorem for two quantum tables.
Only the endpoints are inputs. The intermediate matrices, their rank,
the two complete Born distributions and the exact gap are conclusions. -/
noncomputable section
namespace CQC.Lift
open CQC.Cover CQC.Cover.Physical CQC.Entropy Matrix
open scoped Matrix ComplexOrder

variable {Q R : Setting} {M N : Mat AB}

theorem quantum_path (hm : M.IsHermitian) (hn : N.IsHermitian) :
    Continuous (fun t : ℝ => quantum (line M N t)) := by
  have hc (i j : AB) : Continuous (fun t : ℝ => line M N t i j) := by
    simp only [line, add_apply, smul_apply]
    fun_prop
  have a : Continuous (fun t : ℝ => vonNeumann (redA (line M N t))) := by
    refine spectral_continuous (M := fun t => redA (line M N t)) ?_ ?_
    · intro i j
      simp only [redA, Fin.sum_univ_three, add_apply, submatrix_apply]
      exact ((hc _ _).add (hc _ _)).add (hc _ _)
    · intro t
      change (redA (line M N t)).IsHermitian
      rw [redA, Fin.sum_univ_three]
      have h := line_hermitian hm hn t
      exact ((h.submatrix _).add (h.submatrix _)).add (h.submatrix _)
  have b : Continuous (fun t : ℝ => vonNeumann (redB (line M N t))) := by
    refine spectral_continuous (M := fun t => redB (line M N t)) ?_ ?_
    · intro i j
      simp only [redB, Fin.sum_univ_two, add_apply, submatrix_apply]
      exact (hc _ _).add (hc _ _)
    · intro t
      change (redB (line M N t)).IsHermitian
      rw [redB, Fin.sum_univ_two]
      have h := line_hermitian hm hn t
      exact (h.submatrix _).add (h.submatrix _)
  exact (a.add b).sub (spectral_continuous (M := line M N) hc (line_hermitian hm hn))

theorem path (hm : State M) (hn : State N)
    (hq : bornTable Q N = bornTable Q M) (hr : bornTable R N = bornTable R M) :
    Continuous (fun t : ℝ => defect Q R (line M N t)) := by
  simp only [defect, line_table Q hq, line_table R hr]
  exact (quantum_path hm.1.1 hn.1.1).sub continuous_const

theorem attain (hm : State M) (hn : State N)
    (hq : bornTable Q N = bornTable Q M) (hr : bornTable R N = bornTable R M)
    {g : ℝ} (lo : defect Q R M < g) (hi : g < defect Q R N) :
    ∃ D : Mat AB, State D ∧ D.rank = (M+N).rank ∧
      bornTable Q D = bornTable Q M ∧ bornTable R D = bornTable R M ∧ defect Q R D = g := by
  have low : line M N 0 = M := by simp [line]
  have high : line M N 1 = N := by simp [line]
  have inside : g ∈ Set.Ioo (defect Q R (line M N 0)) (defect Q R (line M N 1)) := by
    rw [low, high]
    exact ⟨lo,hi⟩
  obtain ⟨t, ht, e⟩ := intermediate_value_Ioo zero_le_one
    (path hm hn hq hr).continuousOn inside
  exact ⟨line M N t, line_state hm hn ⟨ht.1.le, ht.2.le⟩, line_rank hm.1 hn.1 ht,
    line_table Q hq t, line_table R hr t, e⟩

theorem closed_interval (hm : State M) (hn : State N)
    (hq : bornTable Q N = bornTable Q M) (hr : bornTable R N = bornTable R M)
    (lo : defect Q R M < 1/5000) (hi : 49/25 < defect Q R N)
    {g : ℝ} (hg : g ∈ Set.Icc (1/5000 : ℝ) (49/25)) :
    ∃ D : Mat AB, State D ∧ D.rank = (M+N).rank ∧
      bornTable Q D = bornTable Q M ∧ bornTable R D = bornTable R M ∧ defect Q R D = g :=
  attain hm hn hq hr (lo.trans_le hg.1) (hg.2.trans_lt hi)

end CQC.Lift
#print axioms CQC.Lift.quantum_path
#print axioms CQC.Lift.path
#print axioms CQC.Lift.attain
#print axioms CQC.Lift.closed_interval
