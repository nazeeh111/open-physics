import CQC.Holevo
import Mathlib.Tactic.FinCases

/-! Grouping the columns of a classical measurement table by
posterior law. The identities allow zero cells and unused labels. -/

noncomputable section
namespace CQC.Entropy
open Finset

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]

def grouped (p : I → J → ℝ) (f : J → K) (i : I) (k : K) : ℝ :=
  ∑ j, if f j = k then p i j else 0

omit [Fintype I] in
theorem grouped_weight (p : I → J → ℝ) (f : J → K) (i : I) (u : K → ℝ) :
    ∑ k, grouped p f i k * u k = ∑ j, p i j * u (f j) := by
  simp only [grouped,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

omit [Fintype I] in
theorem grouped_first (p : I → J → ℝ) (f : J → K) :
    firstMarg (grouped p f) = firstMarg p := by
  funext i
  simpa only [firstMarg,mul_one] using grouped_weight p f i (fun _ => 1)

omit [Fintype K] in
theorem grouped_second (p : I → J → ℝ) (f : J → K) (k : K) :
    secondMarg (grouped p f) k = ∑ j, if f j = k then secondMarg p j else 0 := by
  simp only [grouped,secondMarg]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : f j = k <;> simp [e]

private theorem by_columns (p : I → J → ℝ) (r : I → J → ℝ)
    (he : ∀ i j, p i j = r i j * secondMarg p j) :
    information p = entropy (firstMarg p) + ∑ i, ∑ j, p i j * Real.log (r i j) := by
  have h (i : I) (j : J) : p i j * Real.log (p i j) =
      p i j * Real.log (r i j) + p i j * Real.log (secondMarg p j) := by
    by_cases hp : p i j = 0
    · simp [hp]
    have hm := mul_ne_zero_iff.mp ((he i j) ▸ hp : r i j * secondMarg p j ≠ 0)
    have hlog := congrArg Real.log (he i j)
    rw [Real.log_mul hm.1 hm.2] at hlog
    rw [hlog,mul_add]
  have hs : ∑ i, ∑ j, p i j * Real.log (secondMarg p j) =
      ∑ j, secondMarg p j * Real.log (secondMarg p j) := by
    rw [sum_comm]
    simp only [← sum_mul,secondMarg]
  unfold information entropy
  simp only [h,sum_neg_distrib,sum_add_distrib,hs]
  ring

theorem group_preserves (p : I → J → ℝ) (f : J → K) (r : I → K → ℝ)
    (he : ∀ i j, p i j = r i (f j) * secondMarg p j) :
    mutualBits (grouped p f) = mutualBits p := by
  have hg (i : I) (k : K) : grouped p f i k = r i k * secondMarg (grouped p f) k := by
    rw [grouped,grouped_second,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : f j = k
    · simpa only [if_pos e,e] using he i j
    · simp [e]
  unfold mutualBits
  rw [by_columns _ _ hg,by_columns p (fun i j => r i (f j)) he,grouped_first]
  simp only [grouped_weight p f _ (fun k => Real.log (r _ k))]

/-- The matching posterior is determined by its signed binary mean.
Equality of means is expressed without division by the column mass. -/
theorem mean_grouping (p : Fin 2 → J → ℝ) (f : J → K) (z : K → ℝ)
    (hz : ∀ j, p 0 j - p 1 j = z (f j) * secondMarg p j) :
    mutualBits (grouped p f) = mutualBits p := by
  let r (i : Fin 2) (k : K) := if i=0 then (1+z k)/2 else (1-z k)/2
  apply group_preserves p f r
  intro i j
  have h := hz j
  simp only [secondMarg, Fin.sum_univ_two] at h ⊢
  fin_cases i <;> norm_num [r] <;> linarith only [h]

theorem two_level_reduction (p q : Fin 2 → Fin 3 → ℝ) (f g : Fin 3 → Fin 2)
    (z x : Fin 2 → ℝ) {quantum : ℝ}
    (hz : ∀ j, p 0 j-p 1 j=z (f j)*secondMarg p j)
    (hx : ∀ j, q 0 j-q 1 j=x (g j)*secondMarg q j)
    (h : mutualBits (grouped p f) + mutualBits (grouped q g) ≤ quantum) :
    mutualBits p + mutualBits q ≤ quantum := by
  rwa [mean_grouping p f z hz,mean_grouping q g x hx] at h

/-- Distinguish one outcome from its complement. -/
def event (a j : Fin 3) : Fin 2 := if j = a then 0 else 1

/-- A common measured mean on two of the three columns gives a lossless event.
The means on empty columns may be chosen freely. -/
theorem event_exists (p : Fin 2 → Fin 3 → ℝ) (u : Fin 3 → ℝ)
    (hu : ∀ j, p 0 j - p 1 j = u j * secondMarg p j)
    (h : u 0 = u 1 ∨ u 0 = u 2 ∨ u 1 = u 2) :
    ∃ a, mutualBits (grouped p (event a)) = mutualBits p := by
  rcases h with h|h|h
  · refine ⟨2, mean_grouping p (event 2) (fun i => if i = 0 then u 2 else u 1) ?_⟩
    intro j
    rw [hu]
    congr 1
    fin_cases j <;> first | rfl | exact h
  · refine ⟨1, mean_grouping p (event 1) (fun i => if i = 0 then u 1 else u 2) ?_⟩
    intro j
    rw [hu]
    congr 1
    fin_cases j <;> first | rfl | exact h
  · refine ⟨0, mean_grouping p (event 0) (fun i => if i = 0 then u 0 else u 2) ?_⟩
    intro j
    rw [hu]
    congr 1
    fin_cases j <;> first | rfl | exact h

theorem event_reduction (p q : Fin 2 → Fin 3 → ℝ) (z x : Fin 3 → ℝ)
    {quantum : ℝ}
    (hz : ∀ j, p 0 j-p 1 j=z j*secondMarg p j)
    (hx : ∀ j, q 0 j-q 1 j=x j*secondMarg q j)
    (hp : z 0 = z 1 ∨ z 0 = z 2 ∨ z 1 = z 2)
    (hq : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2)
    (h : ∀ a b, mutualBits (grouped p (event a)) +
      mutualBits (grouped q (event b)) ≤ quantum) :
    mutualBits p + mutualBits q ≤ quantum := by
  obtain ⟨a, ha⟩ := event_exists p z hz hp
  obtain ⟨b, hb⟩ := event_exists q x hx hq
  simpa only [ha,hb] using h a b

end CQC.Entropy
