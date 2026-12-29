import CQC.OrbitQubit
import CQC.OrbitRates

/-! Every finite qubit POVM has the required Bloch data. The direction
assigned to a zero effect is zero, and the Born rule holds there too. -/
noncomputable section
namespace CQC.Orbit
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 2400000

def weight (M : Mat (Fin 2)) := Bloch.mass M / 2
def axisOf (M : Mat (Fin 2)) := (Bloch.mass M)⁻¹ • polarization M

variable {M : Mat (Fin 2)}

theorem axis_short (hm : M.PosSemidef) : ‖axisOf M‖ ≤ 1 := by
  rw [axisOf,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Bloch.mass_nonneg hm)]
  rcases (Bloch.mass_nonneg hm).eq_or_lt with h|h
  · simp [← h]
  exact (inv_mul_le_iff₀ h).mpr (by simpa using short hm)

theorem axis_scaled (hm : M.PosSemidef) : Bloch.mass M • axisOf M = polarization M := by
  rcases (Bloch.mass_nonneg hm).eq_or_lt with h|h
  · have h0 := (short hm).trans_eq h.symm
    rw [← h,zero_smul,norm_le_zero_iff.mp h0]
  rw [axisOf,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

variable {ι : Type*} [Fintype ι] {T : ι → Mat (Fin 2)} {d : ℝ}

def MomentBound (T : ι → Mat (Fin 2)) (d : ℝ) : Prop :=
  ∀ v : V, ∑ i, weight (T i) * ⟪axisOf (T i),v⟫^2 ≤ d*‖v‖^2

theorem from_povm (ht : ∀ i, (T i).PosSemidef) (hc : ∑ i, T i = 1)
    (hd : MomentBound T d) : Measurement (weight ∘ T) (axisOf ∘ T) d := by
  refine ⟨fun i => div_nonneg (Bloch.mass_nonneg (ht i)) (by norm_num),
    ?_,?_,fun i => axis_short (ht i),hd⟩
  · simp only [Function.comp_apply,weight,Bloch.mass,← Finset.sum_div,← Complex.re_sum,
      ← Matrix.trace_sum,hc]
    norm_num [trace,Fin.sum_univ_two]
  · intro v
    have e : ∑ i, ⟪polarization (T i),v⟫ = 0 := by
      rw [← sum_inner,← polarization_sum,hc,polarization_one,inner_zero_left]
    have h (i : ι) : weight (T i) * ⟪axisOf (T i),v⟫ = ⟪polarization (T i),v⟫ / 2 := by
      rw [weight,← axis_scaled (ht i),real_inner_smul_left]
      ring
    simp only [avg,Function.comp_apply,h,← Finset.sum_div,e,zero_div]

omit [Fintype ι] in
theorem born (ht : ∀ i, (T i).PosSemidef) (hm : M.PosSemidef) (hs : trace M = 1)
    (i : ι) : (trace (T i * M)).re =
      probabilities (weight ∘ T) (axisOf ∘ T) (polarization M) i := by
  have b := trace_pair (ht i) hm
  have h : Bloch.mass M = 1 := by rw [Bloch.mass,hs,Complex.one_re]
  rw [h,← axis_scaled (ht i),real_inner_smul_left] at b
  simp only [probabilities,factor,Function.comp_apply,weight]
  linarith only [b]

end CQC.Orbit
#print axioms CQC.Orbit.axis_short
#print axioms CQC.Orbit.axis_scaled
#print axioms CQC.Orbit.from_povm
#print axioms CQC.Orbit.born
