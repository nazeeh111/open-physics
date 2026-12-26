import CQC.ScaleFeature
import CQC.BoxTrace
import CQC.CoverWeights

/-! Substitution of moments for powers of the unrestricted score.
The sparse support condition is tested on the coefficient matrices,
so no degree bound on the resulting function is an input. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing
open scoped Matrix ComplexOrder

def sparse (A : Coeff) := ∀ i j, 2 < degU i + degU j → A i j = 0

def slice (A : Coeff) (k : ℕ) : Coeff :=
  fun i j => if degU i + degU j = k then A i j else 0

def weights (A : Coeff) (a b d : ℝ) : Coeff :=
  fun i j => a*slice A 0 i j + b*slice A 1 i j + d*slice A 2 i j

theorem by_degree {A : Coeff} (h : sparse A) (r : ℝ) :
    rescale A r 1 = weights A 1 r (r^2) := by
  funext i j
  simp only [rescale,scaleAt,one_pow,mul_one,← pow_add,weights,slice]
  by_cases he : 2 < degU i+degU j
  · simp [h i j he]
  have k : degU i+degU j = 0 ∨ degU i+degU j = 1 ∨ degU i+degU j = 2 := by omega
  rcases k with hk|hk|hk <;> simp [hk] <;> ring

theorem sparse_rescale {A : Coeff} (h : sparse A) (a b : ℝ) : sparse (rescale A a b) := by
  intro i j hi
  rw [rescale,h i j hi,zero_mul]

theorem sum_weighted (F : Mat B → Mat B → ℝ) (Z : Fin 7 → Mat B) (A : Coeff)
    (a b d : ℝ) :
    Price.pairSum F Z (weights A a b d) =
      a * Price.pairSum F Z (slice A 0) + b * Price.pairSum F Z (slice A 1) +
        d * Price.pairSum F Z (slice A 2) := by
  simp only [Price.pairSum,weights,add_mul,mul_sum,sum_add_distrib,mul_assoc]

def core (C U V : Mat B) (N D : Coeff) :=
  Price.arithmetic C (features U V) N - Price.priced C (features U V) D

def augmented (C U V : Mat B) (N D : Coeff) (θ : ℝ) :=
  core C U V N D + θ*normTrace U*skew C (qroot C) V

theorem rescale_core (C U V : Mat B) (N D : Coeff) (a b : ℝ) :
    core C (a • U) (b • V) N D = core C U V (rescale N a b) (rescale D a b) := by
  rw [core,Price.arithmetic,Price.priced,scale_pair (Price.second_form C),
    scale_pair (Price.gamma_form C)]
  rfl

theorem exchange_core (C U V : Mat B) (N D : Coeff) :
    core C V U N D = core C U V (transposeScores N) (transposeScores D) := by
  rw [core,Price.arithmetic,Price.priced,exchange_pair _ N U V,exchange_pair _ D U V]
  rfl

theorem core_weights (C U V : Mat B) (N D : Coeff) (a b d : ℝ) :
    core C U V (weights N a b d) (weights D a b d) =
      a * core C U V (slice N 0) (slice D 0) +
      b * core C U V (slice N 1) (slice D 1) +
      d * core C U V (slice N 2) (slice D 2) := by
  unfold core Price.arithmetic Price.priced
  rw [sum_weighted,sum_weighted]
  ring

end CQC.Cover.Boxes
