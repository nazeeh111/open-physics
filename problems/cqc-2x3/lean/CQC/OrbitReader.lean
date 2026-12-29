import CQC.OrbitMoment

/-! An independent statement of the information bound with ordinary
complex matrices, eigenvalues, marginal probabilities and logarithms.
The average is well defined even if some messages have probability zero. -/
noncomputable section
namespace CQC.Orbit.Reader
open Matrix Finset
open scoped Matrix ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 3400000

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

def H {J : Type*} [Fintype J] (p : J → ℝ) :=
  (-(∑ j, p j * Real.log (p j))) / Real.log 2

def S {A : Qubit} (ha : A.PosSemidef) := H ha.isHermitian.eigenvalues

def I {J K : Type*} [Fintype J] [Fintype K] (p : J → K → ℝ) :=
  H (fun j => ∑ k, p j k) + H (fun k => ∑ j, p j k) - H (Function.uncurry p)

theorem observed_bits {J K : Type*} [Fintype J] [Fintype K] (p : J → K → ℝ) :
    I p = CQC.Entropy.mutualBits p := by
  simp only [I,H,CQC.Entropy.mutualBits,CQC.Entropy.information,CQC.Entropy.entropy,
    CQC.Entropy.firstMarg,CQC.Entropy.secondMarg,Fintype.sum_prod_type,
    Function.uncurry_apply_pair,sum_neg_distrib]
  ring

theorem spectral_bits {A : Qubit} (ha : A.PosSemidef) :
    S ha = CQC.Cover.Physical.vonNeumann A := by
  rw [CQC.Cover.Physical.vonNeumann,dif_pos ha.isHermitian]
  rfl

theorem measured {J K : Type*} [Fintype J] [Fintype K] (p : J → ℝ)
    (A : J → Qubit) (E : K → Qubit)
    (hA : ∀ j, (A j).PosSemidef) (ht : ∀ j, trace (A j) = 1)
    (hE : ∀ k, (E k).PosSemidef) (hs : ∑ k, E k = 1)
    (hp : ∀ j, 0 ≤ p j) (hu : ∑ j, p j = 1) :
    let d := parameter E
    let mean : (∑ j, p j • A j).PosSemidef := barycenter_psd hp hA
    I (fun j k => p j * (trace (A j * E k)).re) ≤
      2*d/(1+d) * (S mean - ∑ j, p j * S (hA j)) := by
  dsimp only
  simp only [observed_bits,spectral_bits,fun j k => trace_mul_comm (A j) (E k)]
  exact information_rate hE hs hp hu hA ht

end CQC.Orbit.Reader
#print axioms CQC.Orbit.Reader.observed_bits
#print axioms CQC.Orbit.Reader.spectral_bits
#print axioms CQC.Orbit.Reader.measured
