import CQC.OrbitSpectrum
import CQC.OrbitDivergence
import CQC.OrbitTheorem

/-! A support-aware contraction for relative entropy. We express the
cross term in any diagonalizing basis of the reference matrix. All
expressions displayed in the final statement are in bits. -/
noncomputable section
namespace CQC.Orbit
open Matrix Finset CQC.Hidden CQC.Entropy CQC.Cover.Physical
open scoped Matrix ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 2900000

variable {M N : Mat (Fin 2)} {U : Frame (Fin 2)} {l : Fin 2 → ℝ}

theorem spectral_charge (hm : M.PosSemidef) (ht : trace M = 1)
    (hn : N.PosSemidef) (hs : trace N = 1) (hu : Resolves N U l)
    (h : ∀ i, l i = 0 → observed U M i = 0) :
    ⟪polarization M - polarization N,polarization N⟫ * f (‖polarization N‖^2) =
    (∑ i, observed U M i * Real.log (l i)) - ∑ i, l i * Real.log (l i) := by
  have u := total_two ht U
  have v := spectral_total hs hu
  have g : observed U M 1 - l 1 = -(observed U M 0 - l 0) := by linarith only [u,v]
  rw [difference_dot hm ht hn hs hu,length_sq hn hu,mul_assoc,signed_identity,
    Fin.sum_univ_two,Fin.sum_univ_two]
  by_cases a : l 0 = 0
  · have j : observed U M 1 = l 1 := by linarith only [h 0 a,a,g]
    rw [h 0 a,j,a]
    ring
  by_cases b : l 1 = 0
  · have j : observed U M 0 = l 0 := by linarith only [h 1 b,b,g]
    rw [h 1 b,j,b]
    ring
  have e : 1+(l 0-l 1) = 2*l 0 := by linarith only [v]
  have k : 1-(l 0-l 1) = 2*l 1 := by linarith only [v]
  rw [CQC.A,e,k,Real.log_mul (by norm_num) a,Real.log_mul (by norm_num) b]
  linarith only [congrArg (fun t : ℝ => t * Real.log (l 1)) g]

def relativeBits (M : Mat (Fin 2)) (U : Frame (Fin 2)) (l : Fin 2 → ℝ) :=
  -vonNeumann M - (∑ i, observed U M i * Real.log (l i)) / Real.log 2

theorem relative_bits (hm : M.PosSemidef) (ht : trace M = 1)
    (hn : N.PosSemidef) (hs : trace N = 1) (hu : Resolves N U l)
    (h : ∀ i, l i = 0 → observed U M i = 0) :
    relativeBits M U l = relative (polarization M) (polarization N) / Real.log 2 := by
  have e := density_entropy hn hs
  rw [entropy_eq hn.isHermitian hu,bits,entropy,div_left_inj'
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] at e
  rw [relativeBits,density_entropy hm ht,relative,spectral_charge hm ht hn hs hu h]
  rw [← neg_div,← sub_div]
  congr 1
  linarith only [e]

variable {ι : Type*} [Fintype ι] {T : ι → Mat (Fin 2)} {d : ℝ}

omit [Fintype ι] in
theorem probability_support (he : ∀ i, (T i).PosSemidef)
    (hm : M.PosSemidef) (ht : trace M = 1)
    (hn : N.PosSemidef) (hs : trace N = 1) (hu : Resolves N U l)
    (hl : ∀ i, 0 ≤ l i) (h : ∀ i, l i = 0 → observed U M i = 0) (i : ι)
    (hi : (trace (T i * N)).re = 0) : (trace (T i * M)).re = 0 := by
  rw [born he hn hs] at hi
  rw [born he hm ht]
  rcases supported_two hm ht hn hs hu hl h with h₀|h₀
  · have hh := (abs_real_inner_le_norm (axisOf (T i)) (polarization N)).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) (axis_short (he i))).trans_lt h₀)
    have ht' : 0 < factor (axisOf ∘ T) (polarization N) i := by
      rw [factor,Function.comp_apply]
      linarith only [(abs_lt.mp hh).1]
    rw [probabilities] at hi ⊢
    rw [(mul_eq_zero.mp hi).resolve_right ht'.ne',zero_mul]
  rw [h₀,hi]

theorem relative_contraction (he : ∀ i, (T i).PosSemidef) (hc : ∑ i, T i = 1)
    (hd : 0 ≤ d) (h1 : d ≤ 1) (hc2 : MomentBound T d)
    (hm : M.PosSemidef) (ht : trace M = 1)
    (hn : N.PosSemidef) (hs : trace N = 1) (hu : Resolves N U l)
    (hl : ∀ i, 0 ≤ l i) (h : ∀ i, l i = 0 → observed U M i = 0) :
    (1+d) * (classicalD (fun i => (trace (T i * M)).re)
      (fun i => (trace (T i * N)).re) / Real.log 2) ≤ 2*d * relativeBits M U l := by
  have k := (from_povm he hc hc2).divergence hd h1 ((short hm).trans_eq (unit_mass ht))
    (supported_two hm ht hn hs hu hl h)
  rw [relative_bits hm ht hn hs hu h,← mul_div_assoc,← mul_div_assoc]
  simp only [born he hm ht,born he hn hs]
  exact div_le_div_of_nonneg_right k (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

end CQC.Orbit
#print axioms CQC.Orbit.spectral_charge
#print axioms CQC.Orbit.relative_bits
#print axioms CQC.Orbit.probability_support
#print axioms CQC.Orbit.relative_contraction
