import CQC.TestScale
import CQC.TestLog

/-! The second moment of the normalized pencil integrates to the
inverse logarithmic-mean form used by the variational estimates. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset MeasureTheory Set CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_coordinates (U : Frame ι) (X : Mat ι) : trace (coordinates U X) = trace X := by
  rw [coordinates,trace_mul_cycle,onto,one_mul]

omit [DecidableEq ι] in
theorem norm_trace {X : Mat ι} (h : X.IsHermitian) :
    (trace (X*X)).re = ∑ i, ∑ j, ‖X i j‖^2 := by
  rw [trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : conj (X i j) = X j i := h.apply j i
  rw [← e,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem square_sum {X : Mat ι} {U : Frame ι} {d : ι → ℝ} (h : Resolves X U d) :
    (trace (X*X)).re = ∑ i, d i ^ 2 := by
  change coordinates U X = diagR d at h
  rw [← trace_coordinates U,coordinates_mul,h,diagR,diagonal_mul_diagonal,trace_diagonal,
    Complex.re_sum]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re,sq]

theorem scaled_hermitian (U : Frame ι) (d : ι → ℝ) {L : Mat ι} (h : L.IsHermitian) (s : ℝ) :
    (scaled U d L s).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul _ h

def qdensity (d : ι → ℝ) (N : Mat ι) (s : ℝ) :=
  ∑ i, ∑ j, ‖N i j‖^2 * pairKernel (d i) (d j) s

theorem scaled_square (U : Frame ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (L : Mat ι) {s : ℝ} (hs : 0 ≤ s) (i j : ι) :
    ‖scaled U d L s i j‖^2 =
      ‖coordinates U L i j‖^2 * pairKernel (d i) (d j) s := by
  have hp (k : ι) : 0 < d k+s := add_pos_of_pos_of_nonneg (hd k) hs
  rw [scaled_eq,invRoot,diagR,mul_diagonal,diagonal_mul,norm_mul,norm_mul,mul_pow,mul_pow]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt (hp i).le, Real.sq_sqrt (hp j).le]
  rw [pairKernel,one_div,_root_.mul_inv_rev]
  ring

theorem scaled_second (U : Frame ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {L : Mat ι} (hl : L.IsHermitian) {s : ℝ} (hs : 0 ≤ s)
    {V : Frame ι} {r : ι → ℝ} (h : Resolves (scaled U d L s) V r) :
    ∑ i, r i^2 = qdensity d (coordinates U L) s := by
  rw [← square_sum h,norm_trace (scaled_hermitian U d hl s),qdensity]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => scaled_square U hd L hs i j

omit [DecidableEq ι] in
theorem qdensity_integral {d : ι → ℝ} (hd : ∀ i, 0 < d i) (N : Mat ι) :
    IntegrableOn (qdensity d N) (Ioi 0) ∧
    (∫ s in Ioi 0, qdensity d N s) = Fisher.energy d N := by
  have h (i j : ι) (_ : j ∈ Finset.univ) :
      Integrable (fun s => ‖N i j‖^2 * pairKernel (d i) (d j) s)
        (volume.restrict (Ioi 0)) :=
    Integrable.const_mul (pair_integral (hd i) (hd j)).1 _
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun s => ∑ j, ‖N i j‖^2 * pairKernel (d i) (d j) s)
        (volume.restrict (Ioi 0)) := integrable_finset_sum Finset.univ (h i)
  refine ⟨integrable_finset_sum Finset.univ hi,?_⟩
  unfold qdensity
  rw [integral_finset_sum Finset.univ hi,Fisher.energy]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum Finset.univ (h i)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,(pair_integral (hd i) (hd j)).2,← div_eq_mul_one_div]

end CQC.Testing
