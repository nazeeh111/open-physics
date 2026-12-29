import CQC.OrbitQubit

/-! A spectral formula for the trace pairing and the support of the
two states. If the reference is pure, finite divergence forces equal
Bloch vectors. Neither case requires perturbing the first state. -/
noncomputable section
namespace CQC.Orbit
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 2400000

variable {M N : Mat (Fin 2)} {U : Frame (Fin 2)} {l : Fin 2 → ℝ}

theorem unit_mass (ht : trace M = 1) : Bloch.mass M = 1 := by
  rw [Bloch.mass,ht,Complex.one_re]

theorem total_two (ht : trace M = 1) (U : Frame (Fin 2)) :
    observed U M 0 + observed U M 1 = 1 := by
  rw [← Bloch.mass_eq,unit_mass ht]

theorem spectral_total (ht : trace N = 1) (hu : Resolves N U l) : l 0 + l 1 = 1 := by
  rw [← observed_spectrum hu,total_two ht]

theorem trace_diagonal_product (M : Mat (Fin 2)) (hu : Resolves N U l) :
    (trace (M*N)).re = observed U M 0 * l 0 + observed U M 1 * l 1 := by
  rw [← Bloch.trace_coord U,coordinates_mul,show coordinates U N = _ from hu,
    trace,Fin.sum_univ_two]
  simp [diagR,diag_apply,Matrix.mul_diagonal,observed]

theorem difference_dot (hm : M.PosSemidef) (ht : trace M = 1)
    (hn : N.PosSemidef) (hs : trace N = 1) (hu : Resolves N U l) :
    ⟪polarization M - polarization N,polarization N⟫ =
      2*(observed U M 0 - l 0)*(l 0 - l 1) := by
  have a := trace_pair hm hn
  have b := trace_pair hn hn
  rw [trace_diagonal_product M hu,unit_mass ht,unit_mass hs] at a
  rw [trace_diagonal_product N hu,observed_spectrum hu,unit_mass hs] at b
  have e := congrArg (fun t : ℝ => t*l 1)
    ((total_two ht U).trans (spectral_total hs hu).symm)
  dsimp only at e
  rw [inner_sub_left]
  linarith only [a,b,e]

theorem supported_two (hm : M.PosSemidef) (ht : trace M = 1)
    (hn : N.PosSemidef) (hs : trace N = 1) (hu : Resolves N U l)
    (hl : ∀ i, 0 ≤ l i) (h : ∀ i, l i = 0 → observed U M i = 0) :
    ‖polarization N‖ < 1 ∨ polarization M = polarization N := by
  have q := spectral_total hs hu
  have r := length_sq hn hu
  rcases (mul_nonneg (hl 0) (hl 1)).eq_or_lt with he | he
  · right
    have v : observed U M 0 = l 0 := by
      rcases mul_eq_zero.mp he.symm with a | a
      · rw [h 0 a,a]
      · linarith only [a,h 1 a,q,total_two ht U]
    have b := difference_dot hm ht hn hs hu
    rw [v,sub_self,inner_sub_left,real_inner_self_eq_norm_sq] at b
    have y := short hm
    rw [unit_mass ht] at y
    have k : ‖polarization N‖^2 = 1 := by
      nlinarith only [r,he,congrArg (fun t : ℝ => t^2) q]
    have t : ‖polarization M - polarization N‖^2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      rw [norm_sub_sq_real]
      nlinarith only [b,y,k,norm_nonneg (polarization M)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp t))
  · left
    nlinarith only [r,he,q,congrArg (fun t : ℝ => t^2) q]

end CQC.Orbit
#print axioms CQC.Orbit.unit_mass
#print axioms CQC.Orbit.total_two
#print axioms CQC.Orbit.spectral_total
#print axioms CQC.Orbit.trace_diagonal_product
#print axioms CQC.Orbit.difference_dot
#print axioms CQC.Orbit.supported_two
