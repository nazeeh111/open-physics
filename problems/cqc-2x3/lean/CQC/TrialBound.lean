import CQC.TrialChord
import CQC.MatrixSimpson

/-! Trial matrices for the full inverse logarithmic mean. The
observables in the trial may be non-Hermitian, complex and functions
of the scalar integration parameter. -/
noncomputable section
namespace CQC.Testing.Trial
open Matrix Finset MeasureTheory CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def price (C L H : Mat ι) (t : ℝ) :=
  2*expect L H - t*expect C (H*star H) - (1-t)*expect C (star H*H)

theorem coordinates_star (U : Frame ι) (H : Mat ι) :
    coordinates U (star H) = star (coordinates U H) := by
  simp only [coordinates,Matrix.star_mul,star_star,Matrix.mul_assoc]

theorem row_price {C : Mat ι} {U : Frame ι} {d : ι → ℝ} (h : Resolves C U d) (H : Mat ι) :
    expect C (H*star H) = ∑ i, ∑ j, d i*‖coordinates U H i j‖^2 := by
  rw [expect,← trace_coordinates U,coordinates_mul,coordinates_mul,
    show coordinates U C = _ from h,coordinates_star,trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,diagR,diagonal_mul,Matrix.mul_apply,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [star_eq_conjTranspose,conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem col_price {C : Mat ι} {U : Frame ι} {d : ι → ℝ} (h : Resolves C U d) (H : Mat ι) :
    expect C (star H*H) = ∑ i, ∑ j, d j*‖coordinates U H i j‖^2 := by
  have e := row_price h (star H)
  rw [star_star] at e
  rw [e,sum_comm]
  simp only [coordinates_star]
  simp only [star_eq_conjTranspose,conjTranspose_apply,Complex.star_def,
    RCLike.norm_conj]

theorem pointwise {C L : Mat ι} {U : Frame ι} {d : ι → ℝ} (h : Resolves C U d)
    (hd : ∀ i, 0 < d i) (hl : L.IsHermitian) (H : Mat ι) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    price C L H t ≤ curve d (coordinates U L) t := by
  rw [price,← paired_coordinates U hl,row_price h,col_price h,Fisher.paired,curve]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have e := entry_price (coordinates U L i j) (coordinates U H i j)
    (chord_pos (hd i) (hd j) ht)
  unfold chord at e ⊢
  linarith only [e]

theorem integrated {C L : Mat ι}
    (hc : C.PosDef) (hp : (C+L).PosDef) (hm : (C+ -L).PosDef) (hl : L.IsHermitian)
    (H : ℝ → Mat ι) (hi : IntervalIntegrable (fun t => price C L (H t) t) volume 0 1) :
    (∫ t in (0:ℝ)..1, price C L (H t) t) ≤ quadratic C L := by
  have h := canonical hc.isHermitian
  have hd := strict_spectrum hc h
  obtain ⟨a,b⟩ := curve_integral hd (coordinates hc.isHermitian.eigenvectorUnitary L)
  rw [quadratic_eq hc hp hm hl h, ← b]
  exact intervalIntegral.integral_mono_on zero_le_one hi a (fun t ht => pointwise h hd hl (H t) ht)

end CQC.Testing.Trial
