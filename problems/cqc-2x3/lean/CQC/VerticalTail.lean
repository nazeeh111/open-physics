import CQC.VerticalOutside
import Mathlib.Algebra.GeomSum

/-! Upper and lower enclosures for the two analytic functions used
in the disk tests. Only the geometrical majorant needs to be summed
in closed form. -/
noncomputable section
namespace CQC.Cover.Vertical
open Finset

def partialSum (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, f i

theorem truncation {f : ℕ → ℝ} {x r : ℝ} (hf : HasSum f x)
    (hp : ∀ n, 0 ≤ f n) (hb : ∀ n, f n ≤ r^n) (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) :
    partialSum f n ≤ x ∧ x ≤ partialSum f n + r^n/(1-r) := by
  have hg := hasSum_geometric_of_lt_one hr hr'
  have hl := hf.summable.sum_le_tsum (range n) (fun i _ => hp i)
  rw [hf.tsum_eq] at hl
  have hu := (hg.sub hf).summable.sum_le_tsum (range n)
    (fun i _ => sub_nonneg.mpr (hb i))
  rw [(hg.sub hf).tsum_eq,sum_sub_distrib] at hu
  have he : (1-r)⁻¹ - (∑ i ∈ range n, r^i) = r^n/(1-r) := by
    have hd := sub_pos.mpr hr'
    rw [eq_div_iff hd.ne',sub_mul,inv_mul_cancel₀ hd.ne']
    linarith only [geom_sum_mul r n]
  exact ⟨hl,by unfold partialSum; linarith only [he,hu]⟩

def partialK (s b : ℝ) := partialSum (kTerm s b)
def partialW (s b : ℝ) := partialSum (wTerm s b)

variable {s b r : ℝ}

theorem enclosures (hs : 0 ≤ s) (hb : 0 ≤ b) (hr : s+b ≤ r) (hd : r < 1) (n : ℕ) :
    (partialK s b n ≤ K s b ∧ K s b ≤ partialK s b n + r^n/(1-r)) ∧
    (partialW s b n ≤ W s b ∧ W s b ≤ partialW s b n + r^n/(1-r)) := by
  have ht := add_nonneg hs hb
  have hp := ht.trans hr
  obtain ⟨h₀,h₁⟩ := outer_series hs hb (hr.trans_lt hd)
  have he (i : ℕ) := pow_le_pow_left₀ ht hr i
  exact ⟨truncation h₀ (fun i => (outer_positive hs hb i).1)
    (fun i => (majorant hs hb i).1.trans (he i)) hp hd n,
    truncation h₁ (fun i => (outer_positive hs hb i).2)
    (fun i => (majorant hs hb i).2.trans (he i)) hp hd n⟩

end CQC.Cover.Vertical
