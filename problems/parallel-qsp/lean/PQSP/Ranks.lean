import PQSP.Pivot

/-! Distance ranks counted through ties. No sorting or choice of a tie-break is necessary. -/
noncomputable section
namespace PQSP.Exchange
open Finset
variable {ι : Type*}

def lower (s : Finset ι) (d : ι → ℝ) (i : ι) := s.filter (fun j => d j ≤ d i)

lemma mem_lower {s : Finset ι} {i : ι} (d : ι → ℝ) (hi : i ∈ s) :
    i ∈ lower s d i := mem_filter.mpr ⟨hi,le_rfl⟩

lemma rank_pos {s : Finset ι} {i : ι} (d : ι → ℝ) (hi : i ∈ s) :
    0 < ((lower s d i).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_lower d hi⟩)

private lemma telescope {a : ℝ} (ha : 0 ≤ a) :
    1/(a+1)^2 + 2*a/(a+1) ≤ 2*(a+1)/(a+1+1) := by
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem rank_sum (d : ι → ℝ) (s : Finset ι) :
    (∑ i ∈ s, 1/((lower s d i).card:ℝ)^2) ≤ 2*s.card/((s.card:ℝ)+1) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨i,hi,hmax⟩ := exists_max_image s d hs
    have he : lower s d i = s := filter_eq_self.mpr hmax
    have hu := ih (s.erase i) (erase_ssubset hi)
    have h1 : (∑ j ∈ s.erase i, 1/((lower s d j).card:ℝ)^2) ≤
        2*(s.erase i).card/(((s.erase i).card:ℝ)+1) := by
      refine le_trans ?_ hu
      apply sum_le_sum
      intro j hj
      have sub : lower (s.erase i) d j ⊆ lower s d j :=
        filter_subset_filter _ (erase_subset i s)
      exact one_div_le_one_div_of_le (pow_pos (rank_pos d hj) _)
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (card_le_card sub)) _)
    rw [← add_sum_erase s _ hi,he]
    refine (add_le_add le_rfl h1).trans ?_
    have eq : s.card = (s.erase i).card+1 := (card_erase_add_one hi).symm
    rw [eq,Nat.cast_add,Nat.cast_one]
    exact telescope (by positivity)

end PQSP.Exchange
