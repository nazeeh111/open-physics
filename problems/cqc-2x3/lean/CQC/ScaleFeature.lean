import CQC.BoxCertificate
import CQC.BoxSplit

/-! Diagonal action of the two scalars and the exchange permutation
on the seven qutrit observables. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

def degU : Fin 7 → ℕ := ![1,0,2,0,1,2,1]
def degV : Fin 7 → ℕ := ![0,1,0,2,1,1,2]

def scaleAt (a b : ℝ) (i : Fin 7) := a^degU i*b^degV i

def exchangeIndex : Fin 7 → Fin 7 := ![1,0,3,2,4,6,5]

def exchange : Equiv.Perm (Fin 7) :=
  ⟨exchangeIndex,exchangeIndex,by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩

theorem jordan_swap (U V : Mat B) : symmProd U V = symmProd V U := by
  rw [symmProd,symmProd,add_comm]

theorem jordan_scale (U V : Mat B) (a b : ℝ) :
    symmProd (a • U) (b • V) = (a*b) • symmProd U V := by
  simp only [symmProd,Matrix.mul_smul,Matrix.smul_mul]
  module

theorem scaled_features (U V : Mat B) (a b : ℝ) (i : Fin 7) :
    features (a • U) (b • V) i = scaleAt a b i • features U V i := by
  fin_cases i <;> simp [features,scaleAt,degU,degV,jordan_scale,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul] <;> module

theorem exchanged_features (U V : Mat B) (i : Fin 7) :
    features V U i = features U V (exchange i) := by
  have he : exchange i = exchangeIndex i := rfl
  rw [he]
  fin_cases i <;> simp [features,exchangeIndex,jordan_swap V U]

def rescale (W : Coeff) (a b : ℝ) : Coeff :=
  fun i j => W i j * (scaleAt a b i * scaleAt a b j)

def transposeScores (W : Coeff) : Coeff := fun i j => W (exchange i) (exchange j)

theorem scale_pair {F : Mat B → Mat B → ℝ} (hf : Price.Pairing F)
    (W : Coeff) (U V : Mat B) (a b : ℝ) :
    Price.pairSum F (features (a • U) (b • V)) W =
      Price.pairSum F (features U V) (rescale W a b) := by
  unfold Price.pairSum rescale
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [scaled_features,scaled_features,hf.scale,hf.swap,hf.scale,hf.swap]
  ring

theorem exchange_pair (F : Mat B → Mat B → ℝ) (W : Coeff) (U V : Mat B) :
    Price.pairSum F (features V U) W =
      Price.pairSum F (features U V) (transposeScores W) := by
  unfold Price.pairSum transposeScores
  rw [← Equiv.sum_comp exchange (fun i => ∑ j, W (exchange i) (exchange j) *
    F (features U V i) (features U V j))]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp exchange (fun j => W (exchange (exchange i)) (exchange j) *
    F (features U V (exchange i)) (features U V j))]
  have he (k) : exchange (exchange k) = k := exchange.left_inv k
  simp only [he,exchanged_features U V]

end CQC.Cover.Boxes
