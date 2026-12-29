import CQC.OrbitEffects
import CQC.OrbitMixture

/-! The measurement bound for arbitrary complex qubit effects and states.
The finite alphabets have no size restriction. All entropies are in bits. -/
noncomputable section
namespace CQC.Orbit
open Matrix Finset CQC.Entropy CQC.Cover.Physical
open scoped Matrix ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 2400000

variable {ι J : Type*} [Fintype ι] [Fintype J]
variable {M : ι → Mat (Fin 2)} {T : J → Mat (Fin 2)} {p : J → ℝ} {d : ℝ}

theorem holevo_bits (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hs : ∀ j, (T j).PosSemidef) (hn : ∀ j, trace (T j) = 1) :
    vonNeumann (barycenter p T) - ∑ j, p j * vonNeumann (T j) =
      (avg p (fun j => input (polarization (T j))) -
        input (∑ j, p j • polarization (T j))) / Real.log 2 := by
  rw [density_entropy (barycenter_psd hp hs) (barycenter_trace ht hn)]
  simp only [barycenter,polarization_sum,polarization_smul,
    fun j => density_entropy (hs j) (hn j),← mul_div_assoc,mul_sub,← Finset.sum_div,
    sum_sub_distrib,← sum_mul,ht,avg]
  ring

/-- Finite POVM contraction in bits, with the moment bound as a Rayleigh inequality. -/
theorem contraction (he : ∀ i, (M i).PosSemidef) (hc : ∑ i, M i = 1)
    (hd : 0 ≤ d) (h1 : d ≤ 1)
    (hc2 : ∀ v : V, ∑ i, weight (M i) * ⟪axisOf (M i),v⟫^2 ≤ d*‖v‖^2)
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hs : ∀ j, (T j).PosSemidef) (hn : ∀ j, trace (T j) = 1) :
    (1+d) * mutualBits (fun j i => p j * (trace (M i * T j)).re) ≤
    2*d * (vonNeumann (∑ j, p j • T j) - ∑ j, p j * vonNeumann (T j)) := by
  have m := from_povm (d := d) he hc hc2
  have h (j : J) : ‖polarization (T j)‖ ≤ 1 := by
    simpa [Bloch.mass,hn] using short (hs j)
  have table : (fun j i => p j * (trace (M i * T j)).re) =
      joint (weight ∘ M) (axisOf ∘ M) p (polarization ∘ T) := by
    funext j i
    rw [joint,born he (hs j) (hn j)]
    rfl
  have k := m.increments hd h1 hp ht h
  rw [mutualBits,table,m.information ht,← barycenter,holevo_bits hp ht hs hn,
    ← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right k (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

end CQC.Orbit
#print axioms CQC.Orbit.holevo_bits
#print axioms CQC.Orbit.contraction
