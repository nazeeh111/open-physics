import CQC.TestQuadratic
import CQC.TestDeterminant

/-! Integrable scalar subtractions for the spectral entropies. The
trace and dimension terms are kept until after the two label blocks
are combined. The formula is homogeneous in the traces of the blocks. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset MeasureTheory CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def total (d : ι → ℝ) (s : ℝ) := ∑ i, compensation (d i) s

def loss (C L : Mat ι) (U : Frame ι) (d : ι → ℝ) :=
  Real.log 2 * (vonNeumann C - (vonNeumann (C+L) + vonNeumann (C+ -L))/2)
    - Fisher.energy d (coordinates U L)/2

def density (d a b : ι → ℝ) (N : Mat ι) (s : ℝ) :=
  (total a s + total b s - 2*total d s - qdensity d N s)/2

theorem resolved_trace {M : Mat ι} {U : Frame ι} {d : ι → ℝ} (h : Resolves M U d) :
    ∑ i, d i = (trace M).re := by
  rw [← observed_total U,observed_spectrum h]

theorem total_integral {M : Mat ι} {U : Frame ι} {d : ι → ℝ} (h : Resolves M U d)
    (hm : M.PosDef) :
    IntegrableOn (total d) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi 0, total d s) =
      -(Real.log 2 * vonNeumann M) - (trace M).re + Fintype.card ι := by
  have hd := strict_spectrum hm h
  have hi (i : ι) (_ : i ∈ univ) :
      Integrable (compensation (d i)) (volume.restrict (Set.Ioi 0)) :=
    (compensation_integral (hd i)).1
  refine ⟨integrable_finset_sum univ hi,?_⟩
  unfold total
  rw [integral_finset_sum univ hi, entropy_eq hm.isHermitian h,bits,
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  simp only [fun i => (compensation_integral (hd i)).2, sum_add_distrib,
    sum_sub_distrib, resolved_trace h, entropy,neg_neg,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem density_integral {C L : Mat ι} {U V W : Frame ι} {d a b : ι → ℝ}
    (h : Resolves C U d) (h1 : Resolves (C+L) V a) (h2 : Resolves (C+ -L) W b)
    (hc : C.PosDef) (hp : (C+L).PosDef) (hm : (C+ -L).PosDef) :
    IntegrableOn (density d a b (coordinates U L)) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi 0, density d a b (coordinates U L) s) = loss C L U d := by
  obtain ⟨i,e⟩ := total_integral h hc
  obtain ⟨j,g⟩ := total_integral h1 hp
  obtain ⟨k,r⟩ := total_integral h2 hm
  obtain ⟨m,u⟩ := qdensity_integral (strict_spectrum hc h) (coordinates U L)
  unfold IntegrableOn at i j k m
  have h0 : Integrable (fun s => total a s + total b s) (volume.restrict (Set.Ioi 0)) := j.add k
  have h3 : Integrable (fun s => total a s + total b s - 2*total d s)
      (volume.restrict (Set.Ioi 0)) := h0.sub (i.const_mul 2)
  refine ⟨(h3.sub m).div_const 2,?_⟩
  unfold density
  rw [integral_div,integral_sub h3 m]
  rw [integral_sub h0 (i.const_mul 2),integral_const_mul,
    integral_add j k,e,g,r,u,trace_add,trace_add,trace_neg,Complex.add_re,Complex.add_re,
    Complex.neg_re,loss]
  ring

end CQC.Testing
