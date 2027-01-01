import Overlap

/-! # Independent interfaces written as sums over the displayed coordinates -/

noncomputable section
open Finset

namespace Acceptance

/-- The coefficient with its ceiling encoded by the least-integer quotient. -/
theorem one_end {k : ℕ} (hk : 2 ≤ k) :
    let c := (2*(k-1)+2)/3
    (range k).sup' (nonempty_range_iff.mpr (by omega : k ≠ 0))
      (fun d => ∑ r ∈ range k,
        max ((r:ℝ)/(2*k)) ((d:ℝ)/k - if r < d then 1 else 0)) =
       ((c:ℝ)*(c-1)/4 + (c:ℝ)*(k-c))/k := by
  have h := Frontier.B_maximum (show 0 < k by omega)
  unfold Frontier.B at h
  rw [Frontier.cut_ceiling] at h
  exact h

/-- No other threshold is optimal, including on the lower side of the break. -/
theorem one_end_equal {k d : ℕ} (hk : 2 ≤ k) (hd : d < k) :
    let c := (2*(k-1)+2)/3
    ((∑ r ∈ range k, max ((r:ℝ)/(2*k)) ((d:ℝ)/k - if r < d then 1 else 0)) =
       ((c:ℝ)*(c-1)/4 + (c:ℝ)*(k-c))/k) ↔
         d = c ∨ (d = c+1 ∧ k%3 = 1) := by
  have h := Frontier.single_equal (show 0 < k by omega) hd
  unfold Frontier.B at h
  rw [Frontier.cut_ceiling] at h
  refine h.trans ?_
  omega

/-- Both positions range independently, without an order constraint. -/
theorem two_end {k : ℕ} (hk : 2 ≤ k) :
    (range k).sup' (nonempty_range_iff.mpr (by omega : k ≠ 0))
      (fun c => (range k).sup' (nonempty_range_iff.mpr (by omega : k ≠ 0))
        (fun d => ∑ r ∈ range k,
           max (max ((r:ℝ)/(2*k)) ((c:ℝ)/k - if r < c then 1 else 0))
                               ((d:ℝ)/k - if r < d then 1 else 0))) =
      ((k*(3*k-1)/4 : ℕ) : ℝ)/(2*k) :=
  Frontier.D_maximum (by omega)

/-- A direct test of the finite convex-profile inequality. -/
theorem mixtures {k : ℕ} (hk : 2 ≤ k)
    (p q : ℕ → ℝ) (hp : ∀ i ∈ range k, 0 ≤ p i)
    (hq : ∀ i ∈ range k, 0 ≤ q i)
    (sp : ∑ i ∈ range k, p i = 1) (sq : ∑ i ∈ range k, q i = 1) :
    (∑ r ∈ range k, max
      (max ((r:ℝ)/(2*k)) (∑ i ∈ range k, p i * ((i:ℝ)/k - if r < i then 1 else 0)))
      (∑ i ∈ range k, q i * ((i:ℝ)/k - if r < i then 1 else 0))) ≤
      ((k*(3*k-1)/4 : ℕ) : ℝ)/(2*k) := by
  let u (r : ℕ) := ∑ i ∈ range k, p i * Frontier.vertex k i r
  let v (r : ℕ) := ∑ i ∈ range k, q i * Frontier.vertex k i r
  have a : Frontier.Profile k u := ⟨p, hp, sp, fun _ _ => rfl⟩
  have b : Frontier.Profile k v := ⟨q, hq, sq, fun _ _ => rfl⟩
  exact Frontier.two_profiles (by omega) a b

end Acceptance
