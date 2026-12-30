import CQC.OrbitEffects

/-! An explicit two-outcome measurement on complex qubits. Its second
moment is exactly d in one direction and zero on its orthogonal plane. -/
noncomputable section
namespace CQC.Orbit
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 3000000

def diagonalQ (a b : ℝ) := diagR ![a,b]

def filterQ (t : ℝ) : Fin 2 → Mat (Fin 2) := ![diagonalQ 1 (1-t),diagonalQ 0 t]

def rate (d : ℝ) := 2*d/(1+d)

theorem rate_range {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    0 < rate d ∧ rate d ≤ 1 := by
  unfold rate
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 1+d)).mpr ?_⟩
  linarith only [hu]

theorem diagonal_psd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagonalQ a b).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro j
  fin_cases j <;> simp [Complex.le_def,ha,hb]

theorem filter_psd {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∀ i, (filterQ t i).PosSemidef := by
  intro i
  fin_cases i
  · exact diagonal_psd zero_le_one (sub_nonneg.mpr hu)
  · exact diagonal_psd le_rfl ht

theorem filter_sum (t : ℝ) : ∑ i, filterQ t i = 1 := by
  rw [Fin.sum_univ_two]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [filterQ,diagonalQ,diagR,diagonal_apply,Matrix.one_apply]

theorem diagonal_mass (a b : ℝ) : Bloch.mass (diagonalQ a b) = a+b := by
  simp [Bloch.mass,diagonalQ,diagR,trace_diagonal,Fin.sum_univ_two]

theorem diagonal_projection (a b : ℝ) (v : V) :
    ⟪axisOf (diagonalQ a b),v⟫ = (a+b)⁻¹*((a-b)*v 0) := by
  rw [axisOf,diagonal_mass,real_inner_smul_left,PiLp.inner_apply,Fin.sum_univ_three]
  congr 1
  simp [polarization,diagonalQ,diagR,diagonal_apply,mul_comm]

theorem filter_second {d : ℝ} (hd : 0 < d) (v : V) :
    ∑ i, weight (filterQ (rate d) i) * ⟪axisOf (filterQ (rate d) i),v⟫^2 =
    d*(v 0)^2 := by
  have j : 1+(1-rate d) = 2/(1+d) := by unfold rate; field_simp; ring
  rw [Fin.sum_univ_two]
  change weight (diagonalQ 1 (1-rate d)) * ⟪axisOf (diagonalQ 1 (1-rate d)),v⟫^2 +
    weight (diagonalQ 0 (rate d)) * ⟪axisOf (diagonalQ 0 (rate d)),v⟫^2 = _
  simp only [weight,diagonal_mass,diagonal_projection,j,zero_add,sub_sub_cancel]
  unfold rate
  field_simp
  ring

theorem filter_bound {d : ℝ} (hd : 0 < d) : MomentBound (filterQ (rate d)) d := by
  intro v
  rw [filter_second hd,← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_three]
  apply mul_le_mul_of_nonneg_left _ hd.le
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  linarith only [sq_nonneg (v 1),sq_nonneg (v 2)]

theorem filter_minimal {d e : ℝ} (hd : 0 < d) (he : MomentBound (filterQ (rate d)) e) :
    d ≤ e := by
  let v : V := !₂[1,0,0]
  have h := he v
  rw [filter_second hd,← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_three] at h
  simpa [v] using h

end CQC.Orbit
#print axioms CQC.Orbit.rate_range
#print axioms CQC.Orbit.diagonal_psd
#print axioms CQC.Orbit.filter_psd
#print axioms CQC.Orbit.filter_sum
#print axioms CQC.Orbit.diagonal_mass
#print axioms CQC.Orbit.diagonal_projection
#print axioms CQC.Orbit.filter_second
#print axioms CQC.Orbit.filter_bound
#print axioms CQC.Orbit.filter_minimal
