import CQC.PriceMatrix
import CQC.PriceSchur
import CQC.PriceRelax

/-! The real two-moment tests imply both row comparisons for the
actual trace costs. The coefficient matrices can be singular. -/
noncomputable section
namespace CQC.Cover.Price
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

variable {ι : Type} [Fintype ι]

def oddMatrix (Z : ι → Mat B) (W : ι → ι → ℝ) (U : Mat B) (j : ι → ℝ) :=
  sym Z W + (1/3:ℝ) • (U*linear Z j + linear Z j*U)

theorem odd_star {Z : ι → Mat B} (hz : ∀ i, (Z i).IsHermitian)
    (W : ι → ι → ℝ) {U : Mat B} (hu : U.IsHermitian) (j : ι → ℝ) :
    (oddMatrix Z W U j).IsHermitian :=
  (sym_star hz W).add (scale_herm (symmetric_pair hu (linear_star hz j)) _)

theorem moment_row {C : Mat B} (hc : C.PosSemidef) {Z : ι → Mat B}
    (hz : ∀ i, (Z i).IsHermitian) {W₀ W₁ : ι → ι → ℝ} {j l : ι → ℝ}
    (h : Moments W₀ W₁ j l) {s : ℝ} (hs : s^2 = 1) :
    square C (linear Z j)/3 + 4/45*square C (linear Z l) +
      s*(8/45*second C (linear Z j) (linear Z l)) ≤
    expect C (sym Z W₀) + s*expect C (sym Z W₁) := by
  obtain ⟨g,hg⟩ := (second_form C).represent hz
    (fun H hh => by rw [second_diag]; exact square_nonneg hc hh)
  rw [sym_eval,sym_eval,hg.price,hg.price,← second_diag,← second_diag,
    hg.row_square (second_form _) j,hg.row_square (second_form _) l,hg.cross (second_form _)]
  exact h.average hs g

theorem moment_order {C : Mat B} (hc : C.PosSemidef) {Z : ι → Mat B}
    (hz : ∀ i, (Z i).IsHermitian) {W₀ W₁ : ι → ι → ℝ} {j l : ι → ℝ}
    (h : Moments W₀ W₁ j l) (U : Mat B) {s : ℝ} (hs : s^2 = 1) :
    expect C (evenCost (linear Z j) (linear Z l)) +
      s*expect C (oddCost U (linear Z j) (linear Z l)) ≤
    expect C (sym Z W₀) + s*expect C (oddMatrix Z W₁ U j) := by
  have he := moment_row hc hz h hs
  simp only [evenCost,oddCost,oddMatrix,second,symmProd,square,exp_scale,exp_add] at he ⊢
  linarith only [he]

theorem moments_physical (R : Setting) {M : Mat AB} (hm : M.PosSemidef)
    {Z : ι → Mat B} (hz : ∀ i, (Z i).IsHermitian)
    {W₀ W₁ : ι → ι → ℝ} {j l : ι → ℝ} (h : Moments W₀ W₁ j l) (U : Mat B) :
    Envelopes R M U (linear Z j) (linear Z l) (sym Z W₀) (oddMatrix Z W₁ U j) := by
  have a := moment_order (condB_psd R.first hm 0) hz h U (s := 1) (by norm_num)
  have b := moment_order (condB_psd R.first hm 1) hz h U (s := -1) (by norm_num)
  constructor
  · rw [exp_add,exp_add]
    simpa only [one_mul] using a
  rw [exp_sub,exp_sub]
  simpa only [neg_one_mul,sub_eq_add_neg] using b

end CQC.Cover.Price
