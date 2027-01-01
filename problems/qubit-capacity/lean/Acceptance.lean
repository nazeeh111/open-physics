import QubitCapacity

/- Angular consumer checks. -/
section
open QubitCapacity.Angular

example : (0:ℝ) < eReal ∧ eReal < nReal ∧ nReal < tReal :=
  ⟨two_mode_scalars.1,two_mode_scalars.2.1,two_mode_scalars.2.2.1⟩

example : angular (eReal/nReal) (2*nReal/(nReal+tReal)) < (886863:ℝ)/100000000 :=
  angular_margin.2.1

example : 0 < s-threshold ∧ s < reducedThreshold :=
  ⟨sub_pos.mpr angular_margin.2.1,angular_margin.2.2⟩

example : sineThreshold (eReal/nReal) s < tReal/nReal := sine_strict

example : Fixed.ratio < s := Fixed.finite_angle.2.2.2.2

example : IsUnit (mat realD) ∧ (mat (realNoise W)).PosDef :=
  ⟨matrix_conditions.2.1,matrix_conditions.2.2.2⟩

example : 0 < eReal ∧ eReal < nReal ∧ threshold < s ∧ s < reducedThreshold :=
  ⟨two_mode_scalars.1, two_mode_scalars.2.1, angular_margin.2⟩

example (z w : ℝ) :
    Fixed.bracket 1 1 z w = (Fixed.a₁:ℝ)*z*w + (Fixed.b₁:ℝ)*(z+w) + (Fixed.c₁:ℝ) :=
  (Fixed.determinant_brackets z w).1

end

#print axioms QubitCapacity.Angular.witness_exact
#print axioms QubitCapacity.Angular.full_data
#print axioms QubitCapacity.Angular.reduced_data
#print axioms QubitCapacity.Angular.atan_bounds
#print axioms QubitCapacity.Angular.full_angle
#print axioms QubitCapacity.Angular.reduced_angle
#print axioms QubitCapacity.Angular.enclose
#print axioms QubitCapacity.Angular.limiting_strict
#print axioms QubitCapacity.Angular.one_momentum
#print axioms QubitCapacity.Angular.star_angle
#print axioms QubitCapacity.Angular.angular_iff_sine
#print axioms QubitCapacity.Angular.normalized
#print axioms QubitCapacity.Angular.observable_symmetry
#print axioms QubitCapacity.Angular.depol_real
#print axioms QubitCapacity.Angular.rho_real
#print axioms QubitCapacity.Angular.pull_real
#print axioms QubitCapacity.Angular.centered
#print axioms QubitCapacity.Angular.output_real
#print axioms QubitCapacity.Angular.input_real
#print axioms QubitCapacity.Angular.forms_real
#print axioms QubitCapacity.Angular.output_trace
#print axioms QubitCapacity.Angular.matrix_conditions
#print axioms QubitCapacity.Angular.scalar_forms
#print axioms QubitCapacity.Angular.scalar_ratios
#print axioms QubitCapacity.Angular.one_ratios
#print axioms QubitCapacity.Angular.limit_angles
#print axioms QubitCapacity.Angular.polarized_bracket
#print axioms QubitCapacity.Angular.two_mode_scalars
#print axioms QubitCapacity.Angular.threshold_bounds
#print axioms QubitCapacity.Angular.reduced_bounds
#print axioms QubitCapacity.Angular.angular_margin
#print axioms QubitCapacity.Angular.sine_strict
#print axioms QubitCapacity.Angular.strip_margin
#print axioms QubitCapacity.Angular.output_centered
#print axioms QubitCapacity.Angular.criterion_parameters
#print axioms QubitCapacity.Angular.angular_criterion
#print axioms QubitCapacity.Angular.Fixed.laplace_det
#print axioms QubitCapacity.Angular.Fixed.finite_data
#print axioms QubitCapacity.Angular.Fixed.scale_positive
#print axioms QubitCapacity.Angular.Fixed.kernel_entry
#print axioms QubitCapacity.Angular.Fixed.kernel_det
#print axioms QubitCapacity.Angular.Fixed.normalized_commutator
#print axioms QubitCapacity.Angular.Fixed.position_inverse
#print axioms QubitCapacity.Angular.Fixed.momentum_form
#print axioms QubitCapacity.Angular.Fixed.sample
#print axioms QubitCapacity.Angular.Fixed.determinant_brackets
#print axioms QubitCapacity.Angular.Fixed.parameters
#print axioms QubitCapacity.Angular.Fixed.angle_formulas
#print axioms QubitCapacity.Angular.Fixed.angle_bounds
#print axioms QubitCapacity.Angular.Fixed.finite_angle
#print axioms QubitCapacity.Angular.Fixed.finite_conditions

/- Majorants consumer checks. -/
section
open Matrix Real QubitCapacity.Majorants
open scoped Matrix ComplexOrder
noncomputable section
namespace VerifyMajorants

/-- Receiver spectrum on a basis state at transition/main.tex's q. -/
def q : ℝ := 2214489 / 10000000
def s : ℝ := 886863 / 100000000
def w : ℝ := 2*q/3
def d : Fin 2 → ℝ := ![1 - w, w]
def δ : ℝ := log ((1 - w) / w)

theorem hs0 : 0 < s := by norm_num [s]
theorem hs1 : s < 1 := by norm_num [s]
theorem hw : 0 < w := by norm_num [w,q]
theorem hδ : 0 < δ := log_pos (by norm_num [w,q])
theorem hd (i : Fin 2) : 0 ≤ d i := by
  fin_cases i <;> norm_num [d,w,q]

theorem choice : lengthAt δ w (d 0) = 1 ∧ lengthAt δ w (d 1) = 0 := by
  constructor
  · change ⌈δ/δ⌉₊ = 1
    rw [div_self hδ.ne', Nat.ceil_one]
  · exact length_zero hδ hw hw.le le_rfl

theorem three_lengths (i : Word (Fin 2) 3) :
    lengthAt δ (w^3) (eigen d 3 i) ≤ 3 := by
  have hk : maxLength δ w d ≤ 1 := by
    apply Finset.sup_le
    intro j _
    fin_cases j
    · exact choice.1.le
    · exact choice.2.le.trans zero_le_one
  exact linear_lengths hd hδ hw hk 3 i

/-- A complex positive cost in a different basis. -/
def col : Matrix (Fin 2) (Fin 1) ℂ := !![1; Complex.I]
def R := col * colᴴ
theorem hR : R.PosSemidef := posSemidef_self_mul_conjTranspose _
def P := sumCost s w d R

theorem example_compression :
    ∃ X : Matrix (Marked (Fin 2) 1) (Fin 2) ℂ,
      (attach (Fin 2) s δ 1)ᴴ * X = whiten (sumCost_pos s hw hd hR) ∧
      Below (Xᴴ * X) ((2 * exp (s * δ) / w) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      Below (Xᴴ * markedCost R d s δ 1 * X) ((2:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  apply (sumCost_majorizes s hw hd hR).compress hδ hs0 hs1
  intro i
  fin_cases i
  · exact choice.1.le
  · exact choice.2.le.trans zero_le_one

example : hs col = 2 := by
  norm_num [hs, trace_fin_one, Matrix.mul_apply, Fin.sum_univ_two, col, Complex.star_def]

example : hs (tensor col 3) = 8 := by
  rw [tensor_hs]
  norm_num [hs, trace_fin_one, Matrix.mul_apply, Fin.sum_univ_two, col, Complex.star_def]

example : (tensor (rd d) 3) = rd (eigen d 3) := tensor_rd d 3
example : (grouping (Fin 2) 3 2)ᴴ * tensor R (3*2) * grouping (Fin 2) 3 2 =
    tensor (tensor R 3) 2 := grouping_tensor R 3 2

example : lengthAt δ w 0 = 0 := length_zero hδ hw le_rfl hw.le

end VerifyMajorants

namespace VerifyMajorants

theorem hdpos (i : Fin 2) : 0 < d i := by
  fin_cases i <;> norm_num [d,w,q]

/-- The two identical unmarked signals have overlap one. This tests all
copy counts and all two-parameter sum majorants for the input spectrum. -/
theorem identical : SumTests s (1/2) 1 d d (rd d) (rd d) (rd d) := by
  apply sum_of_overlap (by norm_num) (by norm_num) hdpos hdpos
  have hdiag : (rd d)ᴴ = rd d := (rd_nonneg hd).isHermitian.eq
  have hcoeff (i : Fin 2) :
      d i * d i ^ ((1:ℝ)/2-1) * d i * d i ^ (-((1:ℝ)/2)) = d i := by
    rw [Real.rpow_sub (hdpos i), Real.rpow_one, Real.rpow_neg (hdpos i).le]
    have hp : 0 < d i ^ ((1:ℝ)/2) := Real.rpow_pos_of_pos (hdpos i) _
    field_simp [hdpos i]
    exact mul_div_cancel_left₀ _ (mul_pos (hdpos i) hp).ne'
  have hmat : (rd d)ᴴ * rd (fun i => d i ^ ((1:ℝ)/2-1)) * rd d *
      rd (fun i => d i ^ (-((1:ℝ)/2))) = rd d := by
    rw [hdiag]
    simp only [rd, diagonal_mul_diagonal, ← Complex.ofReal_mul, hcoeff]
  unfold pair
  rw [hmat, rd, trace_diagonal, Fin.sum_univ_two]
  norm_num [d]

example : ∃ b : ℝ, 0 < b ∧ (1:ℝ) / 1 ≤ exp (s*b) ∧ 0 / 1 ≤ exp (-(1-s)*b) := by
  apply mark_spacing hs0 zero_lt_one le_rfl le_rfl
  rw [Real.zero_rpow hs0.ne', mul_zero]
  exact zero_lt_one

example :
    Boundaries s d R
      (line s w (whiten (sumCost_pos s hw hd hR)) 0)
      (line s w (whiten (sumCost_pos s hw hd hR)) 1)
      (line s w (whiten (sumCost_pos s hw hd hR)) (width s)) :=
  (sumCost_majorizes s hw hd hR).boundaries hs1

end VerifyMajorants
end
end

#print axioms QubitCapacity.Majorants.length_zero
#print axioms QubitCapacity.Majorants.length_covers
#print axioms QubitCapacity.Majorants.length_le
#print axioms QubitCapacity.Majorants.length_norm
#print axioms QubitCapacity.Majorants.length_cost
#print axioms QubitCapacity.Majorants.middle_mul
#print axioms QubitCapacity.Majorants.remove_overhead
#print axioms QubitCapacity.Majorants.Below.trans
#print axioms QubitCapacity.Majorants.Below.add
#print axioms QubitCapacity.Majorants.Below.compress
#print axioms QubitCapacity.Majorants.psd_scale
#print axioms QubitCapacity.Majorants.Below.scale
#print axioms QubitCapacity.Majorants.rd_nonneg
#print axioms QubitCapacity.Majorants.rd_mono
#print axioms QubitCapacity.Majorants.rd_scale
#print axioms QubitCapacity.Majorants.rd_add
#print axioms QubitCapacity.Majorants.rd_const
#print axioms QubitCapacity.Majorants.psd_trace
#print axioms QubitCapacity.Majorants.trace_product_nonneg
#print axioms QubitCapacity.Majorants.trace_product_mono
#print axioms QubitCapacity.Majorants.hs_nonneg
#print axioms QubitCapacity.Majorants.hs_trace
#print axioms QubitCapacity.Majorants.hs_adjoint
#print axioms QubitCapacity.Majorants.adjoint_kronecker
#print axioms QubitCapacity.Majorants.hs_kronecker
#print axioms QubitCapacity.Majorants.psd_kronecker
#print axioms QubitCapacity.Majorants.Below.kronecker
#print axioms QubitCapacity.Majorants.whiten_hermitian
#print axioms QubitCapacity.Majorants.whiten_identity
#print axioms QubitCapacity.Majorants.markedCost_psd
#print axioms QubitCapacity.Majorants.selector_row
#print axioms QubitCapacity.Majorants.selector_left
#print axioms QubitCapacity.Majorants.selector_right
#print axioms QubitCapacity.Majorants.selector_norm
#print axioms QubitCapacity.Majorants.selector_diagonal
#print axioms QubitCapacity.Majorants.selector_cost
#print axioms QubitCapacity.Majorants.Majorizes.psd
#print axioms QubitCapacity.Majorants.Majorizes.norm_bound
#print axioms QubitCapacity.Majorants.Majorizes.cost_bound
#print axioms QubitCapacity.Majorants.Majorizes.compress
#print axioms QubitCapacity.Majorants.eigen_nonneg
#print axioms QubitCapacity.Majorants.eigen_le_pow
#print axioms QubitCapacity.Majorants.tensor_adjoint
#print axioms QubitCapacity.Majorants.tensor_mul
#print axioms QubitCapacity.Majorants.tensor_one
#print axioms QubitCapacity.Majorants.tensor_hs
#print axioms QubitCapacity.Majorants.tensor_psd
#print axioms QubitCapacity.Majorants.Below.tensor_mono
#print axioms QubitCapacity.Majorants.tensor_middle
#print axioms QubitCapacity.Majorants.tensor_floor
#print axioms QubitCapacity.Majorants.Majorizes.tensor_power
#print axioms QubitCapacity.Majorants.linear_lengths
#print axioms QubitCapacity.Majorants.cost_nonneg
#print axioms QubitCapacity.Majorants.cost_trace
#print axioms QubitCapacity.Majorants.row_estimate
#print axioms QubitCapacity.Majorants.pullback_trace
#print axioms QubitCapacity.Majorants.exact_amplitude
#print axioms QubitCapacity.Majorants.cancel_energy
#print axioms QubitCapacity.Majorants.marked_estimate
#print axioms QubitCapacity.Majorants.powered_estimate
#print axioms QubitCapacity.Majorants.finite_whitened
#print axioms QubitCapacity.Majorants.three_majorants
#print axioms QubitCapacity.Majorants.mark_spacing
#print axioms QubitCapacity.Majorants.middle_psd
#print axioms QubitCapacity.Majorants.sumCost_pos
#print axioms QubitCapacity.Majorants.sumCost_majorizes
#print axioms QubitCapacity.Majorants.trivial_register
#print axioms QubitCapacity.Majorants.tensor_rd
#print axioms QubitCapacity.Majorants.enlarge_adjoint
#print axioms QubitCapacity.Majorants.enlarge_isometry
#print axioms QubitCapacity.Majorants.restrict_trace
#print axioms QubitCapacity.Majorants.restrict_cost
#print axioms QubitCapacity.Majorants.enlarge_attach
#print axioms QubitCapacity.Majorants.compress_marked
#print axioms QubitCapacity.Majorants.compress_transition
#print axioms QubitCapacity.Majorants.MarkedBound.compress
#print axioms QubitCapacity.Majorants.AllMarks.compress
#print axioms QubitCapacity.Majorants.diagonalize_compression
#print axioms QubitCapacity.Majorants.AllMarks.isometries
#print axioms QubitCapacity.Majorants.join_injective
#print axioms QubitCapacity.Majorants.flatten_injective
#print axioms QubitCapacity.Majorants.tensor_join
#print axioms QubitCapacity.Majorants.tensor_flatten
#print axioms QubitCapacity.Majorants.grouping_isometry
#print axioms QubitCapacity.Majorants.grouping_tensor
#print axioms QubitCapacity.Majorants.grouping_eigen
#print axioms QubitCapacity.Majorants.AllMarks.regroup
#print axioms QubitCapacity.Majorants.resolvent_psd
#print axioms QubitCapacity.Majorants.pair_left
#print axioms QubitCapacity.Majorants.pair_right
#print axioms QubitCapacity.Majorants.pair_positive
#print axioms QubitCapacity.Majorants.pair_grams
#print axioms QubitCapacity.Majorants.pair_scale
#print axioms QubitCapacity.Majorants.pair_inverse
#print axioms QubitCapacity.Majorants.interval_upper
#print axioms QubitCapacity.Majorants.strip_of_sum
#print axioms QubitCapacity.Majorants.AllMarks.sum_tests
#print axioms QubitCapacity.Majorants.strip_of_marks
#print axioms QubitCapacity.Majorants.cost_scale
#print axioms QubitCapacity.Majorants.cost_mono
#print axioms QubitCapacity.Majorants.real_adjoint_trace
#print axioms QubitCapacity.Majorants.cost_sub
#print axioms QubitCapacity.Majorants.resolvent_square
#print axioms QubitCapacity.Majorants.FourierData.duality
#print axioms QubitCapacity.Majorants.scalar_pos
#print axioms QubitCapacity.Majorants.scalar_inv
#print axioms QubitCapacity.Majorants.scalar_mono
#print axioms QubitCapacity.Majorants.cost_one
#print axioms QubitCapacity.Majorants.cost_inv_antitone
#print axioms QubitCapacity.Majorants.spectral_bounds
#print axioms QubitCapacity.Majorants.SpectralBounds.power
#print axioms QubitCapacity.Majorants.SpectralBounds.center
#print axioms QubitCapacity.Majorants.exp_integrable
#print axioms QubitCapacity.Majorants.truncate_integral
#print axioms QubitCapacity.Majorants.continuous_cost_resolvent
#print axioms QubitCapacity.Majorants.SpectralBounds.resolvent_envelopes
#print axioms QubitCapacity.Majorants.FourierData.transfer
#print axioms QubitCapacity.Majorants.strip_of_fourier
#print axioms QubitCapacity.Majorants.tensor_scale
#print axioms QubitCapacity.Majorants.hs_scale
#print axioms QubitCapacity.Majorants.tensor_contraction
#print axioms QubitCapacity.Majorants.LineEstimate.scaled_bound
#print axioms QubitCapacity.Majorants.cost_add
#print axioms QubitCapacity.Majorants.sumCost_lines
#print axioms QubitCapacity.Majorants.LineTransforms.energy
#print axioms QubitCapacity.Majorants.trace_inverse_antitone
#print axioms QubitCapacity.Majorants.trace_resolvent_antitone
#print axioms QubitCapacity.Majorants.SumTests.mono
#print axioms QubitCapacity.Majorants.scaled_gram
#print axioms QubitCapacity.Majorants.scale_contraction
#print axioms QubitCapacity.Majorants.Boundaries.regularize
#print axioms QubitCapacity.Majorants.unscale
#print axioms QubitCapacity.Majorants.three_lines_of_sum
#print axioms QubitCapacity.Majorants.three_lines
#print axioms QubitCapacity.Majorants.entire_column
#print axioms QubitCapacity.Majorants.factor_norm
#print axioms QubitCapacity.Majorants.factor_width
#print axioms QubitCapacity.Majorants.factor_bound
#print axioms QubitCapacity.Majorants.complex_gram
#print axioms QubitCapacity.Majorants.complex_row
#print axioms QubitCapacity.Majorants.Majorizes.boundaries
#print axioms QubitCapacity.Majorants.exponential_identity
#print axioms QubitCapacity.Majorants.pair_mono
#print axioms QubitCapacity.Majorants.tensor_pair
#print axioms QubitCapacity.Majorants.eigen_pos
#print axioms QubitCapacity.Majorants.tensor_fraction
#print axioms QubitCapacity.Majorants.diagonal_inverse
#print axioms QubitCapacity.Majorants.diagonal_resolvent
#print axioms QubitCapacity.Majorants.sum_of_overlap
#print axioms QubitCapacity.Majorants.rateWeight_le
#print axioms QubitCapacity.Majorants.rateWeight_nonneg
#print axioms QubitCapacity.Majorants.markRight_bounds
#print axioms QubitCapacity.Majorants.markLeft_bounds
#print axioms QubitCapacity.Majorants.marked_row
#print axioms QubitCapacity.Majorants.pair_continuous
#print axioms QubitCapacity.Majorants.GroupEstimates.marked
#print axioms QubitCapacity.Majorants.all_marks_of_groups

/- Crossing consumer checks. -/
section
open QubitCapacity.Crossing

example : (1 - q) / (1 - p) = (21 : ℝ) / 26 ∧ r ≤ (1 - q) / (1 - p) := by
  norm_num [r, t, a, p, q]

example : N (-1/12) ⟨3/4, (20254/25127) * (1/4), 3/4⟩ < 705/1000 ∧
    (705 : ℝ) / 1000 < 735/1000 ∧
    735/1000 < N (1/8) ⟨3/4, 1/4, 3/4⟩ := by
  have hr : r = 20254/25127 := by norm_num [r, t, a]
  rw [← hr]
  exact crossing

example : N (-1/12) (T X) < N (1/8) X := lt_of_not_ge counterexample

example (B : Block) (u : ℝ) :
    Matrix.det (u • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B.mat) = 0 ↔
      u = B.lo ∨ u = B.hi := by
  simp only [B.characteristic, mul_eq_zero, sub_eq_zero]

example : 0 < (sandwich (-1/12) (T X)).lo ∧ 0 < (sandwich (-1/12) (T X)).hi :=
  test_positive.2.2.2
end

#print axioms QubitCapacity.Crossing.Block.characteristic
#print axioms QubitCapacity.Crossing.Block.diag_le
#print axioms QubitCapacity.Crossing.Block.positive
#print axioms QubitCapacity.Crossing.Block.eighth
#print axioms QubitCapacity.Crossing.Block.twelfth
#print axioms QubitCapacity.Crossing.parameters
#print axioms QubitCapacity.Crossing.sandwich_matrix
#print axioms QubitCapacity.Crossing.input_lower
#print axioms QubitCapacity.Crossing.output_upper
#print axioms QubitCapacity.Crossing.crossing
#print axioms QubitCapacity.Crossing.counterexample
#print axioms QubitCapacity.Crossing.Block.sum
#print axioms QubitCapacity.Crossing.Block.prod
#print axioms QubitCapacity.Crossing.test_positive

open QubitCapacity.Shell QubitCapacity.Sharp Real Finset

example : (shell 2 1).card = 6 := by rw [card_shell]; decide
example : (shell 17 4).card = 192780 := by rw [card_shell]; decide
example : ¬ (shell 3 2).card = 24 := by rw [card_shell]; decide

example (n : ℕ) (F : (Word n → ℝ) → ℝ)
    (hF : FlagDataProcessing F) (hrot : PauliInvariant F) :
    |F (independent n (4873 / 20000)) -
      F (fixedWeight n ⌊(n : ℝ) * 4873 / 20000⌋₊)| ≤ 4 * √n := by
  rw [show (n : ℝ) * 4873 / 20000 = n * (4873 / 20000 : ℝ) by ring]
  exact pauli_discrepancy_uniform (by norm_num) (by norm_num) hF hrot

example (n : ℕ) (k : ℕ) (hk : k < n) (F : (Word n → ℝ) → ℝ)
    (hF : FlagDataProcessing F) (hrot : PauliInvariant F) :
    -log (3 * (n : ℝ) / (k + 1 : ℝ)) ≤ F (fixedWeight n (k+1)) - F (fixedWeight n k) ∧
      F (fixedWeight n (k+1)) - F (fixedWeight n k) ≤ log (n / ((n : ℝ) - k)) :=
  adjacent_from_flags hF hrot k hk

example {X : ℕ → Type} (F : ∀ n, X n → (Word n → ℝ) → ℝ)
    (hF : ∀ n x, FlagDataProcessing (F n x)) (hrot : ∀ n x, PauliInvariant (F n x))
    (hrep : ∀ n > 0, ∀ x : X n, ∀ m > 0, ∃ y : X (m * n),
      m * F n x (independent n (4873 / 20000)) ≤
        F (m*n) y (independent (m*n) (4873 / 20000))) :
    (∃ n > 0, ∃ x : X n, 0 < F n x (independent n (4873 / 20000))) ↔
    (∃ n > 0, ∃ x : X n, 4 * √n <
      F n x (fixedWeight n ⌊n * (4873 / 20000 : ℝ)⌋₊)) :=
  exists_positive_iff_shell (by norm_num) (by norm_num) F hF hrot hrep

example {n : ℕ} (hn : 10000000000 ≤ n) :
    √n/1000 ≤ (3/200 * √(n * (4873/20000 : ℝ) * (1-4873/20000)) - 203/50) * log 2 -
      log (n + 1 : ℝ) :=
  lower_order hn target_interval.1 target_interval.2

example : (1:ℝ)/2 < QubitCapacity.Rail.ratio (4873/20000) :=
  QubitCapacity.Rail.strict

example : 2 * QubitCapacity.Rail.ratio (4873/20000) - 1 =
    36723383/11307150000000 :=
  QubitCapacity.Rail.excess_exact

example : ¬ (1:ℝ)/2 < QubitCapacity.Rail.ratio (1/4) := by
  rw [QubitCapacity.Rail.strict_iff (by norm_num : (1:ℝ)/4 ≤ 1)]
  norm_num

example (q : ℝ) (hq : q < 1/4) : 1/2 < QubitCapacity.Six.ratio (1-4*q/3) :=
  QubitCapacity.Six.strict_q hq

example : QubitCapacity.Six.ratio (1-4*(1/4)/3) = 1/2 := by
  have he := QubitCapacity.Six.excess_q (le_refl ((1:ℝ)/4))
  norm_num at he ⊢
  linarith

open QubitCapacity.Symplectic in
example {n r : ℕ} (he : n = 17 * r) (hl : 10000000000 ≤ n) :
    ∃ f : Frame n,
       √n / 1000 ≤ changeOfLaw (4873 / 20000) (selected n (4873 / 20000)) f ∧
       changeOfLaw (4873 / 20000) (selected n (4873 / 20000)) f ≤ 4 * √n :=
  target_change_order he hl

#print axioms QubitCapacity.Rail.s_sq
#print axioms QubitCapacity.Rail.damp_kraus
#print axioms QubitCapacity.Rail.dep_pauli
#print axioms QubitCapacity.Rail.orthonormal
#print axioms QubitCapacity.Rail.reference_output
#print axioms QubitCapacity.Rail.transition_output
#print axioms QubitCapacity.Rail.rho_symmetric
#print axioms QubitCapacity.Rail.rho_trace
#print axioms QubitCapacity.Rail.p_pos
#print axioms QubitCapacity.Rail.sylvester
#print axioms QubitCapacity.Rail.ratio_formula
#print axioms QubitCapacity.Rail.excess
#print axioms QubitCapacity.Rail.excess_exact
#print axioms QubitCapacity.Rail.strict
#print axioms QubitCapacity.Rail.strict_iff
#print axioms QubitCapacity.Rail.strict_of_le
#print axioms QubitCapacity.Rail.pairing
#print axioms QubitCapacity.Rail.pair_pull
#print axioms QubitCapacity.Rail.same_ratio
#print axioms QubitCapacity.Rail.sylvester_energy
#print axioms QubitCapacity.Rail.unit_bound
#print axioms QubitCapacity.Rail.quadratic_of_ratio
#print axioms QubitCapacity.Rail.quadratic_test
#print axioms QubitCapacity.Rail.pad_dot
#print axioms QubitCapacity.Rail.extra_output
#print axioms QubitCapacity.Rail.diagonalTensor_transpose
#print axioms QubitCapacity.Rail.diagonalTensor_add
#print axioms QubitCapacity.Rail.diagonalTensor_mul
#print axioms QubitCapacity.Rail.spectator_trace
#print axioms QubitCapacity.Rail.two_pairs
#print axioms QubitCapacity.Rail.two_sylvester
#print axioms QubitCapacity.Rail.two_ratio
#print axioms QubitCapacity.Rail.two_quadratic_test
#print axioms QubitCapacity.Six.s_sq
#print axioms QubitCapacity.Six.s_cube
#print axioms QubitCapacity.Six.input_norms
#print axioms QubitCapacity.Six.input_labels
#print axioms QubitCapacity.Six.matching_routes
#print axioms QubitCapacity.Six.pole_on_units
#print axioms QubitCapacity.Six.tangent_on_units
#print axioms QubitCapacity.Six.anchor_dot
#print axioms QubitCapacity.Six.tangent_dot
#print axioms QubitCapacity.Six.orthogonal
#print axioms QubitCapacity.Six.rho_symmetric
#print axioms QubitCapacity.Six.reduced
#print axioms QubitCapacity.Six.raw_sylvester
#print axioms QubitCapacity.Six.den_pos
#print axioms QubitCapacity.Six.sylvester
#print axioms QubitCapacity.Six.scaled
#print axioms QubitCapacity.Six.raw_score
#print axioms QubitCapacity.Six.excess
#print axioms QubitCapacity.Six.strict
#print axioms QubitCapacity.Six.excess_q
#print axioms QubitCapacity.Six.strict_q
#print axioms QubitCapacity.Six.exact_q
#print axioms QubitCapacity.Shell.weight_nonneg
#print axioms QubitCapacity.Shell.weight_sum
#print axioms QubitCapacity.Shell.weight_shift
#print axioms QubitCapacity.Shell.weight_mean
#print axioms QubitCapacity.Shell.weight_factorial_moment
#print axioms QubitCapacity.Shell.weight_variance
#print axioms QubitCapacity.Shell.sqrt_variation
#print axioms QubitCapacity.Shell.moment_bound
#print axioms QubitCapacity.Shell.discrepancy
#print axioms QubitCapacity.Shell.discrepancy_uniform
#print axioms QubitCapacity.Shell.wt_le
#print axioms QubitCapacity.Shell.mem_shell
#print axioms QubitCapacity.Shell.toggle_eq_add
#print axioms QubitCapacity.Shell.toggle_involutive
#print axioms QubitCapacity.Shell.wt_toggle
#print axioms QubitCapacity.Shell.degree_balance
#print axioms QubitCapacity.Shell.card_shell
#print axioms QubitCapacity.Shell.shell_pos
#print axioms QubitCapacity.Shell.entropy_le_log_card
#print axioms QubitCapacity.Shell.fixedWeight_nonneg
#print axioms QubitCapacity.Shell.fixedWeight_total
#print axioms QubitCapacity.Shell.adjacent_from_flags
#print axioms QubitCapacity.Shell.independent_total
#print axioms QubitCapacity.Shell.independent_mixture
#print axioms QubitCapacity.Shell.pauli_discrepancy
#print axioms QubitCapacity.Shell.pauli_discrepancy_uniform
#print axioms QubitCapacity.Shell.exists_positive_iff_shell
#print axioms QubitCapacity.Sharp.Ensemble.const
#print axioms QubitCapacity.Sharp.Ensemble.mono
#print axioms QubitCapacity.Sharp.Ensemble.sub
#print axioms QubitCapacity.Sharp.Ensemble.add
#print axioms QubitCapacity.Sharp.Ensemble.scale
#print axioms QubitCapacity.Sharp.Ensemble.over_sum
#print axioms QubitCapacity.Sharp.Ensemble.exists_ge
#print axioms QubitCapacity.Sharp.entropy_interval
#print axioms QubitCapacity.Sharp.fourth_central
#print axioms QubitCapacity.Sharp.binomial_lower_tail
#print axioms QubitCapacity.Sharp.dimensions
#print axioms QubitCapacity.Sharp.rate_window
#print axioms QubitCapacity.Sharp.lower_witness
#print axioms QubitCapacity.Sharp.target_interval
#print axioms QubitCapacity.Sharp.lower_order
#print axioms QubitCapacity.Symplectic.form_symm
#print axioms QubitCapacity.Symplectic.form_self
#print axioms QubitCapacity.Symplectic.form_add_left
#print axioms QubitCapacity.Symplectic.form_add_right
#print axioms QubitCapacity.Symplectic.form_nondegenerate
#print axioms QubitCapacity.Symplectic.twist_involutive
#print axioms QubitCapacity.Symplectic.twist_add
#print axioms QubitCapacity.Symplectic.twist_form
#print axioms QubitCapacity.Symplectic.twist_moves
#print axioms QubitCapacity.Symplectic.orbit_sum
#print axioms QubitCapacity.Symplectic.collision
#print axioms QubitCapacity.Symplectic.syndrome_add
#print axioms QubitCapacity.Symplectic.coset_add
#print axioms QubitCapacity.Symplectic.syndrome_surjective
#print axioms QubitCapacity.Symplectic.coset_surjective
#print axioms QubitCapacity.Symplectic.syndrome_card
#print axioms QubitCapacity.Symplectic.coset_card
#print axioms QubitCapacity.Symplectic.syndrome_kernel
#print axioms QubitCapacity.Symplectic.coset_kernel
#print axioms QubitCapacity.Symplectic.dual
#print axioms QubitCapacity.Symplectic.commuting
#print axioms QubitCapacity.Symplectic.stabilizer_witness
#print axioms QubitCapacity.Symplectic.stabilizer_order
#print axioms QubitCapacity.Symplectic.nested_flags
#print axioms QubitCapacity.Symplectic.difference_flags
#print axioms QubitCapacity.Symplectic.difference_invariant
#print axioms QubitCapacity.Symplectic.change_upper
#print axioms QubitCapacity.Symplectic.change_lower
#print axioms QubitCapacity.Symplectic.change_order
#print axioms QubitCapacity.Symplectic.target_change_order
#print axioms QubitCapacity.Spin.marginal
#print axioms QubitCapacity.Spin.determinant
#print axioms QubitCapacity.Spin.expand
#print axioms QubitCapacity.Spin.monotone
#print axioms QubitCapacity.Spin.endpoints
#print axioms QubitCapacity.Spin.two_psd
#print axioms QubitCapacity.Spin.target
#print axioms QubitCapacity.Spin.support_polynomial
#print axioms QubitCapacity.Spin.support_necessary
#print axioms QubitCapacity.Spin.positive_weights
#print axioms QubitCapacity.Spin.triple
#print axioms QubitCapacity.Spin.block_partition
#print axioms QubitCapacity.Three.strict
#print axioms QubitCapacity.Three.cast_dot
#print axioms QubitCapacity.Three.cast_mv
#print axioms QubitCapacity.Three.cast_quadratic
#print axioms QubitCapacity.Three.cast_step
#print axioms QubitCapacity.Three.bit_smul
#print axioms QubitCapacity.Three.cast_L
#print axioms QubitCapacity.Three.smul_mv
#print axioms QubitCapacity.Three.quadratic_failure
#print axioms QubitCapacity.Monogamy.identity
#print axioms QubitCapacity.Monogamy.trace_loss
#print axioms QubitCapacity.Monogamy.trace_bound
#print axioms QubitCapacity.Monogamy.real_phase_bound
#print axioms QubitCapacity.Flagged.t_pos
#print axioms QubitCapacity.Flagged.u_pos
#print axioms QubitCapacity.Flagged.s_bounds
#print axioms QubitCapacity.Flagged.one_le_k
#print axioms QubitCapacity.Flagged.rk
#print axioms QubitCapacity.Flagged.threshold_factor
#print axioms QubitCapacity.Flagged.r_bounds
#print axioms QubitCapacity.Flagged.r_strict
#print axioms QubitCapacity.Flagged.eigenvalue
#print axioms QubitCapacity.Flagged.h_eq
#print axioms QubitCapacity.Flagged.b_sq
#print axioms QubitCapacity.Flagged.marginal
#print axioms QubitCapacity.Flagged.normalization
#print axioms QubitCapacity.Flagged.mixed
#print axioms QubitCapacity.Flagged.b_product
#print axioms QubitCapacity.Flagged.diagonal
#print axioms QubitCapacity.Flagged.complement
#print axioms QubitCapacity.Flagged.slack
#print axioms QubitCapacity.Flagged.slack_nonneg
#print axioms QubitCapacity.Flagged.target
#print axioms QubitCapacity.Flagged.four_fifths
#print axioms QubitCapacity.Mixture.n_gt
#print axioms QubitCapacity.Mixture.L_pos
#print axioms QubitCapacity.Mixture.Valid.h_pos
#print axioms QubitCapacity.Mixture.Valid.D_pos
#print axioms QubitCapacity.Mixture.Valid.A_nonneg
#print axioms QubitCapacity.Mixture.Valid.s_nonneg
#print axioms QubitCapacity.Mixture.Valid.den
#print axioms QubitCapacity.Mixture.balance
#print axioms QubitCapacity.Mixture.low_eq
#print axioms QubitCapacity.Mixture.high_eq
#print axioms QubitCapacity.Mixture.at_zero
#print axioms QubitCapacity.Mixture.at_L
#print axioms QubitCapacity.Mixture.symmetry
#print axioms QubitCapacity.Mixture.rational_form
#print axioms QubitCapacity.Mixture.crossing
#print axioms QubitCapacity.Mixture.low_gap
#print axioms QubitCapacity.Mixture.high_gap
#print axioms QubitCapacity.Mixture.low_bound
#print axioms QubitCapacity.Mixture.high_bound
#print axioms QubitCapacity.Mixture.branches_agree
#print axioms QubitCapacity.Mixture.tail_nonneg
#print axioms QubitCapacity.Mixture.upper_tail
#print axioms QubitCapacity.Mixture.approximate
#print axioms QubitCapacity.Mixture.finite_approximation
#print axioms QubitCapacity.Mixture.sharp
#print axioms QubitCapacity.Mixture.spectral_eq
#print axioms QubitCapacity.Mixture.slope_pos
#print axioms QubitCapacity.Mixture.k0_pos
#print axioms QubitCapacity.Mixture.zeta_pos
#print axioms QubitCapacity.Mixture.zeta_eq
#print axioms QubitCapacity.Mixture.zeta_range
#print axioms QubitCapacity.Mixture.receiver_eq
#print axioms QubitCapacity.Mixture.environment_eq
#print axioms QubitCapacity.Mixture.transition
#print axioms QubitCapacity.Mixture.weighted_symmetry
#print axioms QubitCapacity.Mixture.weighted_transition
#print axioms QubitCapacity.Mixture.weighted_reduction
#print axioms QubitCapacity.Mixture.replacement_branch
#print axioms QubitCapacity.Mixture.identity_branch
#print axioms QubitCapacity.Mixture.value_eq
#print axioms QubitCapacity.Mixture.pole_tail
#print axioms QubitCapacity.Mixture.weighted_approximation
#print axioms QubitCapacity.Mixture.weighted_full
#print axioms QubitCapacity.Mixture.spectral_bound
#print axioms QubitCapacity.Mixture.qubit_value
#print axioms QubitCapacity.Mixture.qubit_minimum
#print axioms QubitCapacity.Mixture.qubit_negative
#print axioms QubitCapacity.Mixture.qutrit_values
#print axioms QubitCapacity.Mixture.qutrit_signs
#print axioms QubitCapacity.Mixture.receiver_cost
#print axioms QubitCapacity.Mixture.coeff_x
#print axioms QubitCapacity.Mixture.coeff_xy
#print axioms QubitCapacity.Mixture.alpha_c_sq
#print axioms QubitCapacity.Mixture.coeff_y
#print axioms QubitCapacity.Mixture.det_eq
#print axioms QubitCapacity.Mixture.det_pos
#print axioms QubitCapacity.Mixture.response_eq
#print axioms QubitCapacity.Mixture.complete
#print axioms QubitCapacity.Mixture.environment_max
#print axioms QubitCapacity.Mixture.receiver_max
#print axioms QubitCapacity.Mixture.backgrounds
#print axioms QubitCapacity.Mixture.score_equations
#print axioms QubitCapacity.PauliFlags.polygon
#print axioms QubitCapacity.PauliFlags.polygon_iff
#print axioms QubitCapacity.PauliFlags.Outside.x_pos
#print axioms QubitCapacity.PauliFlags.Outside.a_pos
#print axioms QubitCapacity.PauliFlags.Outside.lam_pos
#print axioms QubitCapacity.PauliFlags.Outside.regular
#print axioms QubitCapacity.PauliFlags.Regular.P_pos
#print axioms QubitCapacity.PauliFlags.Regular.W_pos
#print axioms QubitCapacity.PauliFlags.Regular.den_pos
#print axioms QubitCapacity.PauliFlags.Regular.r_pos
#print axioms QubitCapacity.PauliFlags.Regular.r_le
#print axioms QubitCapacity.PauliFlags.separation_identity
#print axioms QubitCapacity.PauliFlags.Outside.strict
#print axioms QubitCapacity.PauliFlags.rank_two
#print axioms QubitCapacity.PauliFlags.rank_one
#print axioms QubitCapacity.PauliFlags.Outside.bounds
#print axioms QubitCapacity.PauliFlags.odds_threshold
#print axioms QubitCapacity.PauliFlags.odds_survival
#print axioms QubitCapacity.PauliFlags.dephrasure
#print axioms QubitCapacity.PauliFlags.H_eq
#print axioms QubitCapacity.PauliFlags.S_eq
#print axioms QubitCapacity.PauliFlags.tau_eq
#print axioms QubitCapacity.PauliFlags.L_eq
#print axioms QubitCapacity.PauliFlags.T_eq
#print axioms QubitCapacity.PauliFlags.discriminant
#print axioms QubitCapacity.PauliFlags.Regular.rh
#print axioms QubitCapacity.PauliFlags.Regular.h_sub
#print axioms QubitCapacity.PauliFlags.Regular.rh_sq
#print axioms QubitCapacity.PauliFlags.Regular.balance
#print axioms QubitCapacity.PauliFlags.link_column
#print axioms QubitCapacity.PauliFlags.dot_w
#print axioms QubitCapacity.PauliFlags.dot_ww
#print axioms QubitCapacity.PauliFlags.column_products
#print axioms QubitCapacity.PauliFlags.receiver_products
#print axioms QubitCapacity.PauliFlags.Regular.gram
#print axioms QubitCapacity.PauliFlags.Outside.gram
#print axioms QubitCapacity.PauliFlags.identity_column
#print axioms QubitCapacity.PauliFlags.low_rank_gram
#print axioms QubitCapacity.PauliFlags.projection
#print axioms QubitCapacity.PauliFlags.Outside.axis
#print axioms QubitCapacity.PauliFlags.Axis.W_eq
#print axioms QubitCapacity.PauliFlags.Axis.square_gap
#print axioms QubitCapacity.PauliFlags.Axis.mu_pos
#print axioms QubitCapacity.PauliFlags.Axis.mu_balance
#print axioms QubitCapacity.PauliFlags.alpha_bounds
#print axioms QubitCapacity.PauliFlags.Axis.alpha_factor
#print axioms QubitCapacity.PauliFlags.witness
#print axioms QubitCapacity.PauliFlags.Axis.receiver
#print axioms QubitCapacity.PauliFlags.Axis.environment
#print axioms QubitCapacity.PauliFlags.opposite_links
#print axioms QubitCapacity.PauliFlags.link_contact
#print axioms QubitCapacity.PauliFlags.Axis.contact
#print axioms QubitCapacity.PauliFlags.Outside.attainment
#print axioms QubitCapacity.PauliFlags.residual_bound
#print axioms QubitCapacity.PauliFlags.Outside.residual
#print axioms QubitCapacity.PauliFlags.flag_weights
#print axioms QubitCapacity.PauliFlags.symmetric_odds
#print axioms QubitCapacity.PauliFlags.target

/- An adaptive protocol, a degenerate list and two physical qubit limits. -/
open QubitCapacity.Feedback Real Filter Topology
noncomputable section
namespace CheckFeedback

def rare : Test := ⟨1/2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
def plain : Test := ⟨1, 1/2, by norm_num, by norm_num, by norm_num, by norm_num⟩
def adapt : Protocol where
  tree := .alice (1/2) (by norm_num) (by norm_num)
    (.bob (.leaf rare) (.leaf rare)) (.leaf plain)
  normalized := by
    norm_num [total, Tree.paths, Path.scale, Path.charge, Path.mass, rare, plain]

example : adapt.F = 3/4 ∧ adapt.expected = 1/2 ∧ adapt.A = 3/2 ∧
    total adapt.tree.paths Path.weight = 1 := by
  norm_num [adapt, Protocol.F, Protocol.expected, Protocol.A, total, Tree.paths,
    Path.scale, Path.charge, Path.mass, Path.spent, Path.weight, Path.score, Test.h, rare, plain]

theorem pass_rare : Passes 2 1 rare := by
  rw [log_criterion (by norm_num) (by norm_num) rare (by norm_num [rare])]
  norm_num [rare, Test.h, log_div]

theorem pass_plain : Passes 2 1 plain := by
  rw [ratio_criterion (by norm_num) (by norm_num)]
  norm_num [plain]

theorem pass_adapt : adapt.Valid 2 1 := by
  intro i hi
  simp only [adapt, Tree.paths, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact pass_rare
  · exact pass_rare
  · exact pass_plain

example : adapt.F ≤ baseline 2 1 + (1 - baseline 2 1) * (adapt.expected * log 2 / (1 * log 2)) :=
  adapt.average_case (by norm_num) (by norm_num) pass_adapt

example : value 0 rare = 1/2 ∧ value 1 rare = 1 ∧
    firstWinner (equalize 1 rare).p (equalize 1 rare).f 2 = 3/4 := by
  norm_num [value, rare, Test.h, firstWinner_formula, equalize]

def qubit : Test := ⟨1, 1 - 4873/20000, by norm_num, by norm_num, by norm_num, by norm_num⟩

example : Tendsto (fun m => listScore qubit 2 m 0) atTop (𝓝 1) := by
  apply list_reliable _ (by norm_num) (by norm_num [qubit])
  exact Eventually.of_forall (fun _ => ⟨le_rfl, by positivity⟩)

example : Tendsto (fun m => (replyBits qubit.h m : ℝ) / outputBits (2 * qubit.f) m)
    atTop (𝓝 (-log qubit.h / log (2 * qubit.f))) :=
  list_cost qubit (by norm_num) (by norm_num [qubit])

end CheckFeedback

namespace CheckFeedback

def fallback : Protocol where
  tree := .leaf plain
  normalized := by norm_num [total, Tree.paths, Path.mass, plain]

def fixedTests (d : ℝ) : Set Test := {t | d = 2 ∧ t = plain}
def fixedRuns : Runs := fun d _ => {T | d = 2 ∧ T = fallback}

theorem constant_delivery : Delivery fixedTests fixedRuns where
  paths := by
    rintro _ _ _ ⟨rfl, rfl⟩ i hi
    simp only [fallback, Tree.paths, List.mem_singleton] at hi
    subst i
    exact ⟨rfl, rfl⟩
  cap := by
    rintro _ _ _ ⟨rfl, rfl⟩ i hi
    simp only [fallback, Tree.paths, List.mem_singleton] at hi
    subst i
    exact Nat.zero_le _
  project := by
    rintro _ _ _ ⟨rfl, rfl⟩ hg
    norm_num [plain] at hg
  supply := by
    rintro _ _ _ ⟨rfl, rfl⟩ M _ _ ε hε
    refine ⟨fallback, ⟨rfl, rfl⟩, ?_⟩
    rw [firstWinner_formula]
    have h : (0:ℝ) ≤ (1 - plain.p)^M := pow_nonneg (sub_nonneg.mpr plain.p_le) M
    have hF : fallback.F = plain.f := by
      norm_num [fallback, Protocol.F, total, Tree.paths, Path.score, Test.h, plain]
    rw [hF]
    exact (mul_le_of_le_one_left plain.f_nonneg (sub_le_self _ h)).trans
      (le_add_of_nonneg_right hε.le)

theorem no_fixed_rates (peak : Bool) : reliableRates fixedRuns peak = ∅ := by
  have h : ratios fixedTests = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    rintro _ ⟨_, _, _, ⟨rfl, rfl⟩, hg, _⟩
    norm_num [plain] at hg
  apply Set.Subset.antisymm _ (Set.empty_subset _)
  intro x hx
  have hb : x + 1 ∈ lowerBounds (reliableRates fixedRuns peak) := by
    rw [constant_delivery.cost_identity peak, h]
    intro y hy
    exact False.elim (Set.not_mem_empty _ hy)
  have hx' : x + 1 ≤ x := hb hx
  exfalso
  linarith only [hx']

example : profile 2 0 plain = 1 := by
  rw [profile_zero (by norm_num) _ (by norm_num [plain])]
  norm_num [plain, Test.h, log_div]

end CheckFeedback

#print axioms QubitCapacity.Feedback.Test.h_le
#print axioms QubitCapacity.Feedback.Test.h_nonneg
#print axioms QubitCapacity.Feedback.log_criterion
#print axioms QubitCapacity.Feedback.ratio_criterion
#print axioms QubitCapacity.Feedback.Path.mass_nonneg
#print axioms QubitCapacity.Feedback.Path.weight_charge
#print axioms QubitCapacity.Feedback.Path.weight_scale
#print axioms QubitCapacity.Feedback.Tree.kraft
#print axioms QubitCapacity.Feedback.Protocol.one_le_A
#print axioms QubitCapacity.Feedback.Protocol.A_le
#print axioms QubitCapacity.Feedback.Protocol.F_le_one
#print axioms QubitCapacity.Feedback.Protocol.expected_surprise
#print axioms QubitCapacity.Feedback.Protocol.worst_case
#print axioms QubitCapacity.Feedback.baseline_lt_one
#print axioms QubitCapacity.Feedback.branch_chord
#print axioms QubitCapacity.Feedback.Protocol.average_case
#print axioms QubitCapacity.Feedback.equalize_thin
#print axioms QubitCapacity.Feedback.equalize_pad
#print axioms QubitCapacity.Feedback.Protocol.budget_upper
#print axioms QubitCapacity.Feedback.firstWinner_formula
#print axioms QubitCapacity.Feedback.miss_bound
#print axioms QubitCapacity.Feedback.fraction_lower
#print axioms QubitCapacity.Feedback.budget_list
#print axioms QubitCapacity.Feedback.finite_budget
#print axioms QubitCapacity.Feedback.projection_example
#print axioms QubitCapacity.Feedback.projection_bounds
#print axioms QubitCapacity.Feedback.reply_fits
#print axioms QubitCapacity.Feedback.winner_probability
#print axioms QubitCapacity.Feedback.output_bound
#print axioms QubitCapacity.Feedback.projected_bounds
#print axioms QubitCapacity.Feedback.list_score_bounds
#print axioms QubitCapacity.Feedback.eventually_fits
#print axioms QubitCapacity.Feedback.output_rate
#print axioms QubitCapacity.Feedback.output_grows
#print axioms QubitCapacity.Feedback.reply_bounds
#print axioms QubitCapacity.Feedback.reply_rate
#print axioms QubitCapacity.Feedback.guaranteed_tends_to_one
#print axioms QubitCapacity.Feedback.list_reliable
#print axioms QubitCapacity.Feedback.list_cost
#print axioms QubitCapacity.Feedback.finite_retries
#print axioms QubitCapacity.Feedback.Protocol.expected_le_cap
#print axioms QubitCapacity.Feedback.lower_bound_iff
#print axioms QubitCapacity.Feedback.Protocol.expected_lower
#print axioms QubitCapacity.Feedback.reliable_converse
#print axioms QubitCapacity.Feedback.achieve_ratio
#print axioms QubitCapacity.Feedback.output_dimension
#print axioms QubitCapacity.Feedback.Delivery.ratios_achievable
#print axioms QubitCapacity.Feedback.Delivery.cost_identity
#print axioms QubitCapacity.Feedback.Delivery.charging_equivalence
#print axioms QubitCapacity.Feedback.value_pos
#print axioms QubitCapacity.Feedback.log_value
#print axioms QubitCapacity.Feedback.copies_bounds
#print axioms QubitCapacity.Feedback.BudgetModel.sandwich
#print axioms QubitCapacity.Feedback.BudgetModel.repeated_lower
#print axioms QubitCapacity.Feedback.BudgetModel.exponent_lower
#print axioms QubitCapacity.Feedback.BudgetModel.repeated_limit
#print axioms QubitCapacity.Feedback.BudgetModel.budget_limit
#print axioms QubitCapacity.Feedback.BudgetModel.profiles_glb
#print axioms QubitCapacity.Feedback.BudgetModel.exponent_formula
#print axioms QubitCapacity.Feedback.projected_coordinates
#print axioms QubitCapacity.Feedback.profile_zero
#print axioms QubitCapacity.Feedback.BudgetModel.exponent_positive
#print axioms QubitCapacity.Feedback.BudgetModel.cost_line
#print axioms QubitCapacity.Feedback.BudgetModel.no_gain_upper
#print axioms QubitCapacity.Boundary.cubic_bracket
#print axioms QubitCapacity.Boundary.range_cubic
#print axioms QubitCapacity.Boundary.existsUnique_cubic
#print axioms QubitCapacity.Boundary.prob_pos
#print axioms QubitCapacity.Boundary.kappa_square
#print axioms QubitCapacity.Boundary.singleton_forced
#print axioms QubitCapacity.Boundary.first_inactive_zero
#print axioms QubitCapacity.Boundary.ell_W
#print axioms QubitCapacity.Boundary.mass_W
#print axioms QubitCapacity.Boundary.W_symmetric
#print axioms QubitCapacity.Boundary.W_shift
#print axioms QubitCapacity.Boundary.witness_shift
#print axioms QubitCapacity.Boundary.sum4_eq
#print axioms QubitCapacity.Boundary.coeff_eq
#print axioms QubitCapacity.Boundary.singleton_exact
#print axioms QubitCapacity.Boundary.singleton_mean
#print axioms QubitCapacity.Boundary.singleton_centered
#print axioms QubitCapacity.Boundary.singleton_shift
#print axioms QubitCapacity.Boundary.shared_singleton
#print axioms QubitCapacity.Boundary.prob_sum
#print axioms QubitCapacity.Boundary.projected_two
#print axioms QubitCapacity.Boundary.projected_three
#print axioms QubitCapacity.Boundary.projectOne_marginal
#print axioms QubitCapacity.Boundary.projectZero_mass
#print axioms QubitCapacity.Boundary.projectOne_contracts
#print axioms QubitCapacity.Boundary.projectZero_contracts
#print axioms QubitCapacity.Boundary.centered_mean
#print axioms QubitCapacity.Boundary.centered_variance
#print axioms QubitCapacity.Boundary.inactive_orthogonal
#print axioms QubitCapacity.Boundary.elementary_gram
#print axioms QubitCapacity.Boundary.expansion_gram
#print axioms QubitCapacity.Boundary.centered_row
#print axioms QubitCapacity.Boundary.cross_contraction
#print axioms QubitCapacity.Boundary.first_moment
#print axioms QubitCapacity.Boundary.second_moment
#print axioms QubitCapacity.Boundary.disjoint_contraction
#print axioms QubitCapacity.Boundary.Fits.add
#print axioms QubitCapacity.Boundary.Fits.sub
#print axioms QubitCapacity.Boundary.Fits.mul
#print axioms QubitCapacity.Boundary.Fits.sum
#print axioms QubitCapacity.Boundary.Fits.lower
#print axioms QubitCapacity.Boundary.Fits.upper
#print axioms QubitCapacity.Boundary.Fits.absolute
#print axioms QubitCapacity.Boundary.valid
#print axioms QubitCapacity.Boundary.fit_k
#print axioms QubitCapacity.Boundary.fit_half
#print axioms QubitCapacity.Boundary.fit_micro
#print axioms QubitCapacity.Boundary.fit_fine
#print axioms QubitCapacity.Boundary.fit_prob
#print axioms QubitCapacity.Boundary.fit_invp
#print axioms QubitCapacity.Boundary.agree_witness
#print axioms QubitCapacity.Boundary.agree_col
#print axioms QubitCapacity.Boundary.Agree.ell_fit
#print axioms QubitCapacity.Boundary.Agree.mass_fit
#print axioms QubitCapacity.Boundary.Agree.q_fit
#print axioms QubitCapacity.Boundary.Agree.J_fit
#print axioms QubitCapacity.Boundary.Agree.K_fit
#print axioms QubitCapacity.Boundary.Agree.lam_fit
#print axioms QubitCapacity.Boundary.Agree.d_fit
#print axioms QubitCapacity.Boundary.Agree.c_fit
#print axioms QubitCapacity.Boundary.Agree.e_fit
#print axioms QubitCapacity.Boundary.fit_term
#print axioms QubitCapacity.Boundary.score_symmetric
#print axioms QubitCapacity.Boundary.Lin.add
#print axioms QubitCapacity.Boundary.Lin.sub
#print axioms QubitCapacity.Boundary.Lin.scale
#print axioms QubitCapacity.Boundary.Lin.left
#print axioms QubitCapacity.Boundary.Lin.sum
#print axioms QubitCapacity.Boundary.Lin.pair
#print axioms QubitCapacity.Boundary.Quad.add
#print axioms QubitCapacity.Boundary.Quad.sub
#print axioms QubitCapacity.Boundary.Quad.scale
#print axioms QubitCapacity.Boundary.Quad.left
#print axioms QubitCapacity.Boundary.Quad.sum
#print axioms QubitCapacity.Boundary.Quad.coeff_sum
#print axioms QubitCapacity.Boundary.Span.ell_lin
#print axioms QubitCapacity.Boundary.Span.mass_lin
#print axioms QubitCapacity.Boundary.Span.q_lin
#print axioms QubitCapacity.Boundary.Span.J_lin
#print axioms QubitCapacity.Boundary.Span.K_lin
#print axioms QubitCapacity.Boundary.Span.lam_quad
#print axioms QubitCapacity.Boundary.Span.d_quad
#print axioms QubitCapacity.Boundary.Span.c_quad
#print axioms QubitCapacity.Boundary.Span.e_quad
#print axioms QubitCapacity.Boundary.score_expand
#print axioms QubitCapacity.Boundary.comb_last
#print axioms QubitCapacity.Boundary.comb_surjective
#print axioms QubitCapacity.Boundary.witness_mass
#print axioms QubitCapacity.Boundary.certificate136
#print axioms QubitCapacity.Boundary.incidence136
#print axioms QubitCapacity.Boundary.square136
#print axioms QubitCapacity.Boundary.score_eq_Q
#print axioms QubitCapacity.Boundary.positive137
#print axioms QubitCapacity.Boundary.obstruction137
