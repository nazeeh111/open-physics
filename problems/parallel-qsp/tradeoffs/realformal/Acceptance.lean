import RealTransfers

/-!
# Independent statement checks

Check a prescribed gain of three logarithmic units with left and right
spacings 1 and 2. The first example leaves the counts to the theorem.
The next two verify fixed counts on the full closed test ranges.
-/

noncomputable section
namespace RealSplit.Acceptance
open Real

theorem prescribed :
    ∃ j k : ℕ, 0 < j ∧ 0 < k ∧ minimumCount 3 3 2 1 ≤ j+k ∧
      j+k ≤ budget 1 2 1 (minimumCount 3 3 2 1) ∧
      |(k:ℝ)*2-(j:ℝ)*1| ≤ (1:ℝ)*1/20 ∧
      Controls 1 2 j k 2 1 3 1 3 ∧ Controls 2 1 k j 2 1 3 1 3 := by
  exact two_rays (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 3

theorem left_ray (D : ℝ) (h₁ : 1 ≤ D) (h₂ : D ≤ 3) :
    ratio 1 2 D 268 134 ≤ exp (-3) := by
  apply ratio_gain (c := 1) (L := 2) (τ := 1) (R := 1) (C := 3)
  all_goals first | exact h₁ | exact h₂ | norm_num [minimumCount, Nat.ceil_le] <;> assumption

theorem right_ray (D : ℝ) (h₁ : 2 ≤ D) (h₂ : D ≤ 3) :
    ratio 2 1 D 134 268 ≤ exp (-3) := by
  apply ratio_gain (c := 1) (L := 2) (τ := 1) (R := 1) (C := 3)
  all_goals first | exact h₁ | exact h₂ | norm_num [minimumCount, Nat.ceil_le] <;> assumption

theorem sharp_direction :
    ratio 1 2 3 2 1 = (400 : ℝ) / 729 := by
  norm_num [ratio]

theorem zero_at_receiver (b : ℝ) :
    ratio 1 b 1 17 11 = 0 := by
  norm_num [ratio]

theorem near_but_not_exact :
    |(1:ℝ)*((1:ℝ)+1/100) - 1*1| ≤ 1/20 ∧
       1 < ratio 1 (1+1/100) 200 1 1 := by
  norm_num [ratio,abs_le]

/-- Separate maxima give the squared cost inequality, with the factor
exp(2+2δ) in front of n. Here N is the degree, L is the centering
constant and δ the additive error in the logarithm of each bound. -/
theorem strip_power {ι : Type*} {t : ι → ℝ} {A B : Finset ι} {E : Set ℂ}
    {H : ℝ → ℝ} {M L δ : ℝ} {N : ℕ} (hn : 0 < N) (he : Projects E)
    (h : Strip t A B H M (L+log N+δ) (L-δ))
    (hI : ∃ x : ℝ, |x| ≤ 1 ∧ amplitude t A (fiber x 0)*amplitude t B (fiber x 0) = M) :
    (peak E (amplitude t A)*peak E (amplitude t B))^2 ≤
      exp (2+2*δ)*N*(peak E (fun z => amplitude t A z*amplitude t B z))^2 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hne : E.Nonempty := by
    obtain ⟨u,hu,_⟩ := he.onto 0 (by norm_num)
    exact ⟨u,hu⟩
  have hpos (S : Finset ι) : 0 ≤ peak E (amplitude t S) := by
    obtain ⟨a,_,ha,_⟩ := peak_at he.compact hne (amplitude_continuous t S)
    rw [ha]
    exact amplitude_nonneg _ _ _
  have hsq := pow_le_pow_left₀ (mul_nonneg (hpos A) (hpos B)) (strip_to_peaks he h hI) 2
  rw [mul_pow (exp _) _] at hsq
  have hexp : exp (1+(L+log N+δ-(L-δ))/2)^2 = exp (2+2*δ)*N := by
    rw [sq, ← exp_add, show 1+(L+log N+δ-(L-δ))/2 + (1+(L+log N+δ-(L-δ))/2)
      = (2+2*δ)+log N by ring, exp_add, exp_log hn']
  rwa [hexp] at hsq

end RealSplit.Acceptance
end
