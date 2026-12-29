import Attainment

/-! Downstream checks. The right-hand sides below use the paper's normalization. -/

open InitialPower
open scoped InnerProductSpace
noncomputable section

variable {E F J : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

example (m : ℝ) (hm : 0 < m) (H C L : J →ₗ[ℂ] J) (g : J)
    (hg : H g = -(↑(Real.sqrt (2 * m)) : ℂ) • g)
    (hc : ∀ v, Complex.I • (H (C v) - C (H v)) =
      (↑(2 * Real.sqrt 2) : ℂ) • L v) :
    ‖((↑(2 * Real.sqrt (2 * m)) : ℂ)⁻¹) •
      (H (C g) + (↑(Real.sqrt (2 * m)) : ℂ) • C g)‖ ^ 2 / m = ‖L g‖ ^ 2 / m ^ 2 :=
  ground_transfer hm H C g (L g) hg (hc g)

example {m : ℕ} [NeZero m] (R Y : Fin m → E →ₗ[ℂ] E) (G : Fin m → F →ₗ[ℂ] F)
    (t : E →ₗ[ℂ] F →ₗ[ℂ] J) (H C : J →ₗ[ℂ] J)
    (h : Matching R Y) (hG : Clifford G) (a : Actions R Y G t H C)
    (x : E) (y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hg : H (t x y) = -(energy m : ℂ) • t x y) :
    ‖upper m H (C (t x y))‖ ^ 2 / (m : ℝ) ≤
      ((m : ℝ) + 2 * (↑(m / 2) : ℝ)) / (m : ℝ) ^ 2 := by
  have hg' : H (t x y) = -(energy (Fintype.card (Fin m)) : ℂ) • t x y := by simpa using hg
  simpa using matching_product_bound h hG a x y hx hy hg'

example (R Y : Fin 3 → E →ₗ[ℂ] E) (G : Fin 3 → F →ₗ[ℂ] F)
    (t : E →ₗ[ℂ] F →ₗ[ℂ] J) (H C : J →ₗ[ℂ] J)
    (h : Matching R Y) (hG : Clifford G) (a : Actions R Y G t H C)
    (x : E) (y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hg : H (t x y) = -(energy 3 : ℂ) • t x y) :
    ‖upper 3 H (C (t x y))‖ ^ 2 / 3 ≤ 5 / 9 := by
  have hg' : H (t x y) = -(energy (Fintype.card (Fin 3)) : ℂ) • t x y := by
    norm_num
    simpa using hg
  have hu := matching_product_bound h hG a x y hx hy hg'
  norm_num at hu ⊢
  exact hu

example {m : ℕ} [NeZero m] [Nontrivial E] [Nontrivial F]
    (R Y : Fin m → E →ₗ[ℂ] E) (G : Fin m → F →ₗ[ℂ] F)
    (t : E →ₗ[ℂ] F →ₗ[ℂ] J) (H C : J →ₗ[ℂ] J)
    (h : Matching R Y) (hG : Clifford G) (a : Actions R Y G t H C) :
    IsGreatest {w : ℝ | ∃ x : E, ∃ y : F, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      H (t x y) = -(↑(Real.sqrt (2 * (m : ℝ))) : ℂ) • t x y ∧
      ‖upper m H (C (t x y))‖ ^ 2 / (m : ℝ) = w}
      (((m : ℝ) + 2 * (↑(m / 2) : ℝ)) / (m : ℝ) ^ 2) :=
  matching_product_max h hG a

#print axioms InitialPower.skew_bound
#print axioms InitialPower.gram_skew
#print axioms InitialPower.gram_contractive
#print axioms InitialPower.product_bound
#print axioms InitialPower.Clifford.realON
#print axioms InitialPower.upper_eigen
#print axioms InitialPower.upper_fixed
#print axioms InitialPower.ground_transfer
#print axioms InitialPower.product_transfer
#print axioms InitialPower.Matching.clifford
#print axioms InitialPower.Actions.battery_square
#print axioms InitialPower.Actions.charger_square
#print axioms InitialPower.Actions.commutator
#print axioms InitialPower.matching_product_bound
#print axioms InitialPower.sum_diagonal
#print axioms InitialPower.paired_norm
#print axioms InitialPower.paired_transfer
#print axioms InitialPower.select_pairs
#print axioms InitialPower.ground_iff
#print axioms InitialPower.localH_square
#print axioms InitialPower.Matching.local_anti
#print axioms InitialPower.Matching.ground_pairs
#print axioms InitialPower.Matching.ground_exists
#print axioms InitialPower.Actions.lift_ground
#print axioms InitialPower.paired_ground_exists
#print axioms InitialPower.matching_product_max
