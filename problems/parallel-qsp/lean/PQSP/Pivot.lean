import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Floating variables with an arbitrary real moment matrix. -/
noncomputable section
open Finset
namespace PQSP
variable {ι : Type*} {d : ℕ}

def UnitBox (a : ι → ℝ) : Prop := ∀ i, 0 ≤ a i ∧ a i ≤ 1

def Fixed (a b : ι → ℝ) : Prop := ∀ i, a i = 0 ∨ a i = 1 → b i = a i

def active (s : Finset ι) (a : ι → ℝ) := s.filter fun i => 0 < a i ∧ a i < 1

theorem Fixed.trans {a b c : ι → ℝ} (u : Fixed a b) (v : Fixed b c) : Fixed a c := by
  intro i hi
  have e := u i hi
  rw [v i (e.symm ▸ hi), e]

private theorem direction (s : Finset ι) (φ : ι → Fin d → ℝ) (h : d < s.card) :
    ∃ v : ι → ℝ, (∀ i, i ∉ s → v i = 0) ∧
      (∀ j, ∑ i ∈ s, v i * φ i j = 0) ∧ ∃ i ∈ s, v i ≠ 0 := by
  classical
  have hn : ¬ LinearIndependent ℝ (fun i : ↥s => φ i) := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hc
    exact (not_le.mpr h) hc
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let v : ι → ℝ := fun t => if ht : t ∈ s then u ⟨t, ht⟩ else 0
  refine ⟨v, fun t ht => by simp [v, ht], ?_, i, i.property, ?_⟩
  · intro j
    have eq := congrFun hu j
    rw [← sum_attach]
    simpa [v, Finset.sum_apply] using eq
  · simpa [v] using hi

private def step (a v : ℝ) := if 0 < v then (1-a)/v else -a/v

private lemma step_pos {a v : ℝ} (h : 0 < a ∧ a < 1) (hv : v ≠ 0) :
    0 < step a v := by
  unfold step
  split
  · exact div_pos (by linarith [h.2]) (by assumption)
  · exact div_pos_of_neg_of_neg (by linarith [h.1]) (lt_of_le_of_ne (by linarith) hv)

private lemma hits {a v : ℝ} (h : v ≠ 0) :
    a + step a v * v = 0 ∨ a + step a v * v = 1 := by
  unfold step
  split
  · right; rw [div_mul_cancel₀ _ h]; ring
  · left; rw [div_mul_cancel₀ _ h]; ring

private lemma stays {a v t : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (ht : 0 < t)
    (hv : v ≠ 0) (hs : t ≤ step a v) :
    0 ≤ a+t*v ∧ a+t*v ≤ 1 := by
  unfold step at hs
  split at hs
  · rename_i hp
    have hl := (le_div_iff₀ hp).mp hs
    constructor <;> nlinarith [ha.1]
  · rename_i hn
    have hm : v < 0 := lt_of_le_of_ne (le_of_not_gt hn) hv
    have hl := (le_div_iff_of_neg hm).mp hs
    constructor <;> nlinarith [ha.2]

theorem reduce (s : Finset ι) (φ : ι → Fin d → ℝ) (a : ι → ℝ) (ha : UnitBox a) :
    ∃ b : ι → ℝ, UnitBox b ∧ Fixed a b ∧ (active s b).card ≤ d ∧
      ∀ j, ∑ i ∈ s, b i * φ i j = ∑ i ∈ s, a i * φ i j := by
  classical
  suffices ∀ l : ℕ, ∀ c : ι → ℝ, UnitBox c → Fixed a c →
      (∀ j, ∑ i ∈ s, c i * φ i j = ∑ i ∈ s, a i * φ i j) →
      (active s c).card ≤ l →
      ∃ b : ι → ℝ, UnitBox b ∧ Fixed a b ∧ (active s b).card ≤ d ∧
      ∀ j, ∑ i ∈ s, b i * φ i j = ∑ i ∈ s, a i * φ i j from
    this _ a ha (fun _ _ => rfl) (fun _ => rfl) le_rfl
  intro l
  induction l with
  | zero =>
    intro c hc hfix he hcard
    exact ⟨c, hc, hfix, by omega, he⟩
  | succ l ih =>
    intro c hc hfix he hcard
    by_cases hd : (active s c).card ≤ d
    · exact ⟨c, hc, hfix, hd, he⟩
    obtain ⟨v, hv, hz, j, hj, hjv⟩ := direction (active s c) φ (not_le.mp hd)
    let f := (active s c).filter fun i => v i ≠ 0
    have hf : f.Nonempty := ⟨j, mem_filter.mpr ⟨hj,hjv⟩⟩
    obtain ⟨i, hi, hl⟩ := exists_min_image f (fun r => step (c r) (v r)) hf
    obtain ⟨hi', hvi⟩ := mem_filter.mp hi
    let t := step (c i) (v i)
    let b := fun r => c r+t*v r
    have ht : 0 < t := step_pos (mem_filter.mp hi').2 hvi
    have hact : ∀ r, v r ≠ 0 → r ∈ active s c := by
      intro r hr; exact by_contra fun h => hr (hv r h)
    have hb : UnitBox b := by
      intro r
      by_cases hr : v r = 0
      · simpa [b, hr] using hc r
      · exact stays (hc r) ht hr (hl r (mem_filter.mpr ⟨hact r hr, hr⟩))
    have fr : Fixed c b := by
      intro r h
      have e : v r = 0 := by
        by_contra hn
        have hm := (mem_filter.mp (hact r hn)).2
        rcases h with h | h <;> linarith [hm.1, hm.2]
      simp [b, e]
    refine ih b hb (hfix.trans fr) ?_ ?_
    · intro r
      have eq : ∑ u ∈ s, v u * φ u r = 0 := by
        rw [← sum_subset (filter_subset (fun i => 0 < c i ∧ c i < 1) s)
            (fun i _ hn => show v i * φ i r = 0 from by rw [hv i hn, zero_mul])]
        exact hz r
      simp only [b, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, eq, mul_zero, add_zero, he]
    · have sub : active s b ⊆ (active s c).erase i := by
        intro r hr
        obtain ⟨hs, h0, h1⟩ := mem_filter.mp hr
        refine mem_erase.mpr ⟨?_, ?_⟩
        · intro e; subst r
          have hh : b i = 0 ∨ b i = 1 := hits hvi
          rcases hh with hh | hh <;> linarith
        · by_cases h : v r = 0
          · exact mem_filter.mpr ⟨hs, by simpa [b, h] using And.intro h0 h1⟩
          · exact hact r h
      have hh := card_le_card sub
      rw [card_erase_of_mem hi'] at hh
      omega

end PQSP
