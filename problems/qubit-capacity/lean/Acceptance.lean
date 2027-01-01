import QubitCapacity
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
