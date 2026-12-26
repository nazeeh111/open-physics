import CQC.CoverGram

/-! Schur complement of the two parameter moments. Dividing the
paper's moment block by h gives this normalized test directly.
The signs are tested independently, including singular blocks. -/
noncomputable section
namespace CQC.Cover.Price
open Finset CQC.Rotation

def moments (s a b : ℝ) := a^2/3 + 4/45*b^2 + s*(8/45*a*b)

def bottom (s a b : ℝ) := 45/11*a^2 - 2*s*(45/11)*a*b + 675/44*b^2

def reduced (s a b : ℝ) := -a/3-s*(4/45)*b

def reduced' (s a b : ℝ) := -s*(4/45)*a-4/45*b

theorem minimize (a b s : ℝ) (hs : s^2 = 1) :
    2*reduced s a b*a+2*reduced' s a b*b+bottom s (reduced s a b) (reduced' s a b) =
      -moments s a b := by
  have h : s = 1 ∨ s = -1 := by
    have e : (s-1)*(s+1) = 0 := by linarith
    rcases mul_eq_zero.mp e with e|e
    · left; linarith
    right; linarith
  rcases h with rfl|rfl <;> unfold reduced reduced' bottom moments <;> ring

variable {ι : Type} [Fintype ι]

def Moments (W₀ W₁ : ι → ι → ℝ) (j l : ι → ℝ) : Prop :=
  ∀ s : ℝ, s^2 = 1 → ∀ (v : ι → ℝ) (a b : ℝ),
    0 ≤ quadratic W₀ v + s*quadratic W₁ v +
      (2*a*row j v + 2*b*row l v + bottom s a b)

theorem Moments.scalar {W₀ W₁ : ι → ι → ℝ} {j l : ι → ℝ}
    (h : Moments W₀ W₁ j l) {s : ℝ} (hs : s^2 = 1) (v : ι → ℝ) :
    moments s (row j v) (row l v) ≤ quadratic W₀ v + s*quadratic W₁ v := by
  have a := h s hs v (reduced s (row j v) (row l v)) (reduced' s (row j v) (row l v))
  rw [minimize _ _ s hs,← sub_eq_add_neg] at a
  exact sub_nonneg.mp a

theorem Moments.average {W₀ W₁ : ι → ι → ℝ} {j l : ι → ℝ}
    (h : Moments W₀ W₁ j l) {s : ℝ} (hs : s^2 = 1) (g : ι → ι → ℝ) :
    (∑ a, row j (g a)^2)/3 + 4/45*(∑ a, row l (g a)^2) +
      s*(8/45*(∑ a, row j (g a)*row l (g a))) ≤
    (∑ a, quadratic W₀ (g a))+s*(∑ a, quadratic W₁ (g a)) := by
  rw [div_eq_mul_inv,sum_mul]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  simpa only [moments,div_eq_mul_inv,mul_assoc] using h.scalar hs (g a)

end CQC.Cover.Price
