import CQC.WeightCombined
import CQC.Cross

/-! Spectral form of the Pauli table identities. Unoccupied columns
and pure qubit states do not require differentiation at the boundary. -/

noncomputable section
namespace CQC.Hidden.Spectral
open Finset Weights
open CQC.Entropy
variable {ι : Type*} [Fintype ι] {x y z : ℝ}

def pair (p t : ℝ) : Fin 2 → ℝ := ![p*((1+t)/2),p*((1-t)/2)]

def binary (p u : ι → ℝ) (i : ι) := pair (p i) (u i)

def massPair (p u : ι → ℝ) (a : ι × Fin 2) := binary p u a.1 a.2

theorem log_prod (p a : ℝ) :
    p*a*Real.log (p*a) = a*(p*Real.log p)+p*(a*Real.log a) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases ha : a = 0
  · simp [ha]
  rw [Real.log_mul hp ha]
  ring

theorem log_half (a : ℝ) :
    a/2*Real.log (a/2) = (a*Real.log a-a*Real.log 2)/2 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [Real.log_div ha (by norm_num)]
  ring

theorem binary_entropy (p t : ℝ) :
    entropy (pair p t) =
      p*(Real.log 2-MomentLift.g t)-p*Real.log p := by
  simp only [entropy,pair,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [log_prod p,log_prod p,log_half,log_half]
  unfold MomentLift.g
  ring

omit [Fintype ι] in
theorem first_binary (p u : ι → ℝ) :
    firstMarg (binary p u) = p := by
  funext i
  simp [firstMarg,binary,pair,Fin.sum_univ_two]
  ring

theorem second_binary {p u : ι → ℝ} (hp : ∑ i, p i = 1)
    (hm : ∑ i, p i*u i = x) : secondMarg (binary p u) = pair 1 x := by
  funext i
  fin_cases i <;> simp [secondMarg,binary,pair,← mul_div_assoc,mul_add,
    mul_sub,sum_add_distrib,sum_sub_distrib,← sum_div,hp,hm]

theorem sum_binary {p : ι → ℝ} (hp : ∑ i, p i = 1) (u : ι → ℝ) :
    ∑ i, entropy (binary p u i) =
      entropy p+Real.log 2-∑ i, p i*MomentLift.g (u i) := by
  simp only [binary,binary_entropy,mul_sub,sum_sub_distrib,← sum_mul,hp]
  unfold entropy
  ring

theorem table_information {p u : ι → ℝ} (hp : ∑ i, p i = 1)
    (hm : ∑ i, p i*u i = x) :
    information (binary p u) = single p u x := by
  rw [information,first_binary,second_binary hp hm,binary_entropy,sum_binary hp]
  simp [single]
  ring

theorem sum_massPair {p : ι → ℝ} (hp : ∑ i, p i = 1) (u : ι → ℝ) :
    entropy (massPair p u) = entropy p+Real.log 2-∑ i, p i*MomentLift.g (u i) := by
  rw [← sum_binary hp u]
  simp only [entropy,massPair,Fintype.sum_prod_type,sum_neg_distrib]

def rad (Q : ClosedLaw ι z x y) (i : ι) :=
  Real.sqrt (Q.u i^2+Q.v i^2+Q.w i^2)

def marginalA (z x y : ℝ) := pair 1 (Real.sqrt (z^2+x^2+y^2))

theorem qubit_information (Q : ClosedLaw ι z x y) :
    entropy (marginalA z x y)+entropy Q.p-entropy (massPair Q.p (rad Q)) = chi Q := by
  rw [marginalA,binary_entropy,sum_massPair Q.mass]
  simp only [chi,Hidden.holevo,energy,rad,mul_left_comm (Q.p _) 2,← mul_sum,Real.log_one]
  ring

end CQC.Hidden.Spectral
