import CQC.CoverPencil
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Joint measurability by one-sided stability of strict spectral counts. No measurable choice of eigenbasis is required. -/

noncomputable section
namespace CQC.Cover.Pencil
open scoped ComplexOrder
open Finset Filter Set Topology CQC.Cover.Physical
variable {ι : Type*} [Fintype ι]

def tally (a : ι → ℝ) (r : ℝ) : ℝ := ∑ i, if r < a i then 1 else 0

theorem tally_anti (a : ι → ℝ) : Antitone (tally a) := by
  intro x y h
  apply sum_le_sum
  intro i _
  by_cases e : y < a i
  · rw [if_pos e,if_pos (h.trans_lt e)]
  rw [if_neg e]
  split <;> norm_num

theorem tally_near (a : ι → ℝ) {f : ℝ → ℝ} {x : ℝ} (h : ContinuousAt f x) :
    ∃ u > x, tally a (f x) ≤ tally a (f u) := by
  have step : ∀ᶠ u in 𝓝 x, ∀ i, f x < a i → f u < a i := by
    apply eventually_all.mpr
    intro i
    by_cases e : f x < a i
    · exact (h.eventually_lt continuousAt_const e).mono (fun _ hu _ => hu)
    exact Eventually.of_forall (fun _ hi => False.elim (e hi))
  obtain ⟨u,hu,he⟩ := ((show ∀ᶠ u in 𝓝[>] x, x < u from self_mem_nhdsWithin).and
    (step.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨u,hu,sum_le_sum (fun i _ => ?_)⟩
  by_cases e : f x < a i
  · rw [if_pos e,if_pos (he i e)]
  rw [if_neg e]
  split <;> norm_num

variable [DecidableEq ι] {C L : Mat ι}

def quadrant (C L : Mat ι) (s t : ℝ) := layer C L (max s 0) (max t 0)

theorem quadrant_eq (C L : Mat ι) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    quadrant C L s t = layer C L s t := by rw [quadrant,max_eq_left hs,max_eq_left ht]

theorem measurable_layer (hc : C.PosDef) (hl : L.IsHermitian) :
    Measurable (Function.uncurry (quadrant C L)) := by
  apply measurable_of_Ioi
  intro r
  apply IsOpen.measurableSet
  rw [isOpen_iff_mem_nhds]
  rintro ⟨s,t⟩ (he : r < layer C L (max s 0) (max t 0))
  let t₀ := max t 0
  let s₀ := max s 0
  obtain ⟨u,hu,ha⟩ := tally_near (herm_shift hl hc.1 t₀).eigenvalues
    (continuousAt_const.mul (continuousAt_id' _) : ContinuousAt (fun w : ℝ => t₀*w) s₀)
  have hu0 : 0 < u := (le_max_right s 0).trans_lt hu
  obtain ⟨v,hv,hb⟩ := tally_near (twist_herm hc hl u).eigenvalues
    (continuousAt_id' _ : ContinuousAt (fun w : ℝ => w) t₀)
  have g : layer C L s₀ t₀ ≤ layer C L u v := by
    apply le_trans (b := layer C L u t₀)
    · rw [column_count hc hl,column_count hc hl];exact ha
    rw [row_count hc hl hu0.le,row_count hc hl hu0.le];exact hb
  have f : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t), max p.1 0 < u :=
    (continuousAt_fst.max continuousAt_const).eventually_lt continuousAt_const hu
  have k : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t), max p.2 0 < v :=
    (continuousAt_snd.max continuousAt_const).eventually_lt continuousAt_const hv
  filter_upwards [f,k] with p hp hq
  change r < layer C L (max p.1 0) (max p.2 0)
  apply lt_of_lt_of_le (he.trans_le g)
  apply le_trans (b := layer C L u (max p.2 0))
  · rw [row_count hc hl hu0.le,row_count hc hl hu0.le]
    exact tally_anti _ hq.le
  rw [column_count hc hl,column_count hc hl]
  exact tally_anti _ (mul_le_mul_of_nonneg_left hp.le (le_max_right p.2 0))

end CQC.Cover.Pencil
