import CQC.PriceGram

/-! Gram representations for the arithmetic price minus the
Simpson price, and for the Simpson price itself. -/
noncomputable section
namespace CQC.Cover.Price
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing
open scoped Matrix ComplexOrder

variable {ι : Type} [Fintype ι]

def coeff (F : Mat B → Mat B → ℝ) (Z : ι → Mat B) (i j : ι) := F (Z i) (Z j)

def Representation (F : Mat B → Mat B → ℝ) (Z : ι → Mat B) (g : ι → ι → ℝ) : Prop :=
  ∀ i j, F (Z i) (Z j) = ∑ a, g a i * g a j

theorem Pairing.represent {F : Mat B → Mat B → ℝ} (hf : Pairing F)
    {Z : ι → Mat B} (hz : ∀ i, (Z i).IsHermitian)
    (hp : ∀ H : Mat B, H.IsHermitian → 0 ≤ F H H) :
    ∃ g : ι → ι → ℝ, Representation F Z g := by
  classical
  let W : Matrix ι ι ℝ := Matrix.of (coeff F Z)
  have h : W.PosSemidef := by
    constructor
    · ext i j
      rw [conjTranspose_apply,star_trivial]
      exact hf.swap _ _
    intro v
    have he : star v ⬝ᵥ W *ᵥ v = Rotation.quadratic (fun i j => F (Z i) (Z j)) v := by
      simp only [Pi.star_apply,star_trivial,Matrix.mulVec,dotProduct,W,of_apply,coeff,
        Rotation.quadratic,mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    rw [he,← hf.eval Z v]
    exact hp _ (linear_star hz v)
  obtain ⟨L,hl⟩ := posSemidef_iff_eq_transpose_mul_self.mp h
  refine ⟨fun i j => L i j, fun i j => ?_⟩
  change W i j = _
  rw [hl,Matrix.mul_apply]
  simp only [conjTranspose_apply,star_trivial]

theorem decompose {C : Mat B} (hc : C.PosSemidef) {Z : ι → Mat B}
    (hz : ∀ i, (Z i).IsHermitian) :
    ∃ g s : ι → ι → ℝ, Representation (bil C) Z g ∧ Representation (residual C) Z s := by
  obtain ⟨g,hg⟩ := (gamma_form C).represent hz (fun H h => by
    rw [gamma_diag]; exact price_nonneg hc h)
  obtain ⟨s,hs⟩ := (residual_form C).represent hz (fun H h => by
    rw [residual_diag]; exact sub_nonneg.mpr (price_le hc h))
  exact ⟨g,s,hg,hs⟩

def pairSum (F : Mat B → Mat B → ℝ) (Z : ι → Mat B) (W : ι → ι → ℝ) :=
  ∑ i, ∑ j, W i j * F (Z i) (Z j)

theorem Representation.price {F : Mat B → Mat B → ℝ} {Z : ι → Mat B}
    {g : ι → ι → ℝ} (hr : Representation F Z g) (W : ι → ι → ℝ) :
    pairSum F Z W = ∑ a, Rotation.quadratic W (g a) := by
  unfold pairSum Rotation.quadratic
  rw [sum_comm (f := fun a i => ∑ j, W i j * g a i * g a j)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (f := fun a j => W i j * g a i * g a j)]
  refine sum_congr rfl fun j _ => ?_
  rw [hr,mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem Representation.row_square {F : Mat B → Mat B → ℝ} {Z : ι → Mat B}
    {g : ι → ι → ℝ} (hr : Representation F Z g) (hf : Pairing F) (v : ι → ℝ) :
    F (linear Z v) (linear Z v) = ∑ a, row v (g a)^2 := by
  have h := hr.price (fun i j => v i*v j)
  rw [hf.eval]
  refine Eq.trans ?_ (h.trans ?_)
  · unfold Rotation.quadratic pairSum
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  refine sum_congr rfl fun a _ => ?_
  rw [row,sq,sum_mul,Rotation.quadratic]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

end CQC.Cover.Price
