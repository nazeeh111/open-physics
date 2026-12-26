import CQC.PriceFactor

/-! The bordered comparison rule in the physical variables.
The two scalar positivity tests act on ordinary real vectors.
No Gram coordinates or spectral resolutions are required as inputs. -/
noncomputable section
namespace CQC.Cover.Price
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing
open scoped Matrix ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def arithmetic (C : Mat B) (Z : ι → Mat B) (W : ι → ι → ℝ) :=
  pairSum (second C) Z W

def priced (C : Mat B) (Z : ι → Mat B) (W : ι → ι → ℝ) :=
  pairSum (bil C) Z W

def charges (C : Mat B) (Z : ι → Mat B) (m : κ → ι → ℝ) (h : κ → ℝ) :=
  ∑ j, pricing C (linear Z (m j)) / h j

variable {C : Mat B} {Z : ι → Mat B} {g s : ι → ι → ℝ}

theorem arith_eval (hg : Representation (bil C) Z g)
    (hs : Representation (residual C) Z s) (W : ι → ι → ℝ) :
    arithmetic C Z W = (∑ a, Rotation.quadratic W (g a)) + ∑ a, Rotation.quadratic W (s a) := by
  rw [← hg.price,← hs.price]
  simp only [arithmetic,pairSum,residual,mul_sub,sum_sub_distrib]
  ring

theorem cost_eval (hg : Representation (bil C) Z g)
    (m : κ → ι → ℝ) (h : κ → ℝ) :
    charges C Z m h = ∑ a, loss m h (g a) := by
  have ha (v : ι → ℝ) : pricing C (linear Z v) = ∑ a, row v (g a)^2 := by
    rw [← gamma_diag]
    exact hg.row_square (gamma_form _) v
  simp only [charges,ha,sum_div,loss]
  rw [sum_comm]

theorem square_eval (hg : Representation (bil C) Z g)
    (hs : Representation (residual C) Z s) (K : ι → ℝ) :
    square C (linear Z K) = (∑ a, row K (g a)^2) + ∑ a, row K (s a)^2 := by
  rw [← hg.row_square (gamma_form _),← hs.row_square (residual_form _),residual_diag,
    gamma_diag]
  ring

theorem compare (hc : C.PosSemidef) (hz : ∀ i, (Z i).IsHermitian)
    (E F N D : ι → ι → ℝ) (m : κ → ι → ℝ) (h : κ → ℝ) (K : ι → ℝ) (lam θ : ℝ)
    (hh : ∀ j, 0 < h j) (hl : 0 < lam)
    (certificate : 0 ≤ arithmetic C Z N - priced C Z D + θ)
    (small : ∀ (v : ι → ℝ) (t : ℝ),
       0 ≤ Rotation.quadratic E v - Rotation.quadratic N v + 2*t*row K v + lam*t^2)
    (large : ∀ (v : ι → ℝ) (t : ℝ) (y : κ → ℝ),
       0 ≤ Rotation.quadratic E v - Rotation.quadratic N v +
         Rotation.quadratic F v + Rotation.quadratic D v +
         border m h v y + 2*t*row K v + lam*t^2) :
    square C (linear Z K)/lam + charges C Z m h ≤ arithmetic C Z E + priced C Z F + θ := by
  obtain ⟨g,s,hg,hs⟩ := decompose hc hz
  rw [arith_eval hg hs,priced,hg.price] at certificate
  have he := comparison E F N D g s m h K lam θ hh hl (by
    rw [sum_sub_distrib]
    linarith only [certificate]) small large
  rw [square_eval hg hs,cost_eval hg,arith_eval hg hs,priced,hg.price]
  simp only [sum_sub_distrib,sum_add_distrib,← sum_div] at he
  rw [add_div]
  linarith only [he]

end CQC.Cover.Price
