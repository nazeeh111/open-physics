import PQSP.Discrepancy
import PQSP.Power

/-! The two-subset theorem on a list of complex roots. -/
noncomputable section
namespace PQSP
open Finset Complex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem circle_coloring (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) (m : ℕ)
    (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι) :
    ∃ s : Finset ι, s.card = m ∧
    Controls w s ((m:ℝ)/Fintype.card ι) (radius (Fintype.card ι)) (charge (Fintype.card ι)) := by
  let n := Fintype.card ι
  let l := levels n
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ (m:ℝ)/n ∧ (m:ℝ)/n ≤ 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hpos,one_mul]
    exact_mod_cast hm
  have hp' : (n:ℝ)*((m:ℝ)/n) = (m:ℝ) := mul_div_cancel₀ _ hpos.ne'
  obtain ⟨s,hc,bal⟩ := balanced_exists w (grid w) (grid_nested w) (l+l) _ hp m hp'
  refine ⟨s,hc,?_⟩
  intro z hz
  have side : 4*(n:ℝ) ≤ 2^l := levels_lower n
  have hs : 2 * rad l ≤ 1/(n:ℝ) := by
    change 2*(2/(2:ℝ)^l) ≤ _
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hpos]
    linarith
  have hb : (Fintype.card ι:ℝ) ≤ 2^l := by change (n:ℝ) ≤ _; linarith
  refine potential_bound bal hb z ?_ ?_
  · intro i
    have hr := (radius_bounds hn).2
    linarith [norm_sub_le z (w i), hw i]
  · intro i
    apply hs.trans
    have e : ‖z‖ = 1 + 1/(n:ℝ) := hz
    linarith [norm_sub_norm_le z (w i),hw i]

/-- The maxima may be taken at two unrelated points, even when roots
lie on the real axis. There is no assumption on their separation. -/
theorem partition (z : ι → ℂ) (m : ℕ) (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ x : ℝ, |x| ≤ 1 → values z univ x ≤ B) :
    ∃ s : Finset ι, s.card = m ∧ ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      values z s x * values z sᶜ y ≤ envelope (Fintype.card ι)*B := by
  choose w hw using fun i => lift_exists (z i)
  obtain ⟨s,hc,hc'⟩ := circle_coloring w (fun i => (hw i).2.1) m hm hn
  have hpos : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ (m:ℝ)/Fintype.card ι ∧ (m:ℝ)/Fintype.card ι ≤ 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hpos,one_mul]
    exact_mod_cast hm
  refine ⟨s,hc,?_⟩
  intro x y hx hy
  exact (interval_cost hw hc' hp (radius_bounds hn).1 h hx hy).trans
    (mul_le_mul_of_nonneg_right (expense hn) hB)

end PQSP
