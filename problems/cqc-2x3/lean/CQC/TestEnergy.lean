import CQC.TestFrenkel
import CQC.CoverScores

/-! The testing formula identifies the quadratic energy without a
preferred eigenbasis. The binary entropy calculation is homogeneous,
with a trace term for each of the subnormalized label states. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset Filter Topology CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def quadratic (C L : Mat ι) :=
  if h : C.IsHermitian then Fisher.energy h.eigenvalues (coordinates h.eigenvectorUnitary L)
  else 0

theorem quadratic_eq {C L : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (hc : C.PosDef) (hp : (C+L).PosDef) (hm : (C+ -L).PosDef)
    (hl : L.IsHermitian) (h : Resolves C U d) :
    quadratic C L = Fisher.energy d (coordinates U L) := by
  have eq := tendsto_nhds_unique (representation hc hp hm hl (canonical hc.isHermitian))
    (representation hc hp hm hl h)
  rw [quadratic,dif_pos hc.isHermitian]
  unfold loss at eq
  linarith only [eq]

theorem entropy_twice {P : Mat ι} (h : P.IsHermitian) :
    vonNeumann (P+P) = 2*vonNeumann P - 2*(trace P).re := by
  let d := h.eigenvalues
  let U := h.eigenvectorUnitary
  have e : Resolves P U d := canonical h
  have e' : Resolves (P+P) U (fun i => 2*d i) := by
    unfold Resolves at e ⊢
    rw [Matrix.mul_add,Matrix.add_mul,e]
    ext i j : 1
    by_cases he : i = j
    · subst j
      simp [diagR,two_mul]
    simp [diagR,diagonal_apply,he]
  have l (a : ℝ) : 2*a*Real.log (2*a) = a*(2*Real.log 2) + 2*(a*Real.log a) :=
    multiply_log _ _
  rw [entropy_eq (h.add h) e',entropy_eq h e]
  simp only [bits,entropy,l,sum_add_distrib,← sum_mul,← mul_sum,resolved_trace e]
  have ht := Real.log_pos (by norm_num : (1:ℝ)<2)
  field_simp
  ring

theorem loss_pair {P T : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (hp : P.IsHermitian) (ht : T.IsHermitian) :
    loss (P+T) (P-T) U d =
      Real.log 2 * (vonNeumann (P+T) - vonNeumann P - vonNeumann T + (trace (P+T)).re)
       - Fisher.energy d (coordinates U (P-T))/2 := by
  rw [loss,show P+T+(P-T) = P+P by abel, show P+T+ -(P-T) = T+T by abel,
    entropy_twice hp,entropy_twice ht,trace_add,Complex.add_re]
  ring

theorem diagonal_energy (d l : ι → ℝ) :
    Fisher.energy d (coordinates 1 (diagR l)) = ∑ i, l i^2/d i := by
  have h : coordinates 1 (diagR l) = diagR l := by
    change star (1:Mat ι)*diagR l*1 = diagR l
    simp
  rw [h,Fisher.energy]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · have e : Fisher.logMean (d i) (d i) = d i := by
      by_cases hi : d i = 0 <;> simp [Fisher.logMean,hi]
    rw [e,diagR,diagonal_apply_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · intro j _ h
    simp [diagR,diagonal_apply,Ne.symm h]
  simp

omit [DecidableEq ι] in
theorem pair_positive {P T : Mat ι} (hp : P.PosDef) (ht : T.PosDef) :
    (P+T+(P-T)).PosDef ∧ (P+T+ -(P-T)).PosDef := by
  rw [show P+T+(P-T) = P+P by abel,show P+T+ -(P-T) = T+T by abel]
  exact ⟨hp.add hp,ht.add ht⟩

end CQC.Testing
