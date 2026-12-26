import PQSP.Pivot

/-! The last step of the endpoint-profile argument. The coordinate of a probe
is negative on one arm and positive on the other. No topology or finiteness of
the set of probes is required. The analytic estimates are separate hypotheses. -/
noncomputable section
namespace PQSP.Profile
open Finset

variable {ι : Type*}

def Step (t : ℝ) : Prop := t = -1 ∨ t = 0 ∨ t = 1

/-- The allowed error may be different at each probe. -/
theorem variable_envelope (a : ι) (p z r : ι → ℝ)
    (hz : ∀ i j, z i - z j ≤ r i + r j + |p i - p j|) :
    ∃ F : ℝ → ℝ, (∀ x y, |F x - F y| ≤ |x-y|) ∧
      ∀ i, |z i - F (p i)| ≤ r i := by
  letI : Nonempty ι := ⟨a⟩
  let g (x : ℝ) (i : ι) := z i - r i - |p i - x|
  let F (x : ℝ) := sSup (Set.range (g x))
  have lim (x : ℝ) (i j : ι) : g x i ≤ z j + r j + |x - p j| := by
    unfold g
    linarith [hz i j, abs_sub_le (p i) x (p j)]
  have bd (x : ℝ) : BddAbove (Set.range (g x)) := by
    refine ⟨z a + r a + |x - p a|, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact lim x j a
  have le (x : ℝ) (i : ι) : g x i ≤ F x :=
    le_csSup (bd x) (Set.mem_range_self i)
  have aux (x y : ℝ) : F x ≤ F y + |y-x| := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    have h := le y i
    unfold g at *
    linarith [abs_sub_le (p i) x y, abs_sub_comm y x]
  refine ⟨F, fun x y => abs_le.mpr ?_, fun i => abs_le.mpr ?_⟩
  · constructor <;> linarith [aux x y, aux y x, abs_sub_comm y x]
  · have h : F (p i) ≤ z i + r i := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨j, rfl⟩
      simpa using lim (p i) j i
    have t := le (p i) i
    simp only [g, sub_self, abs_zero, sub_zero] at t
    constructor <;> linarith

/-- Choosing a common centre on an interval with an additive error. -/
theorem envelope [Nonempty ι] (p z : ι → ℝ) (B : ℝ)
    (hz : ∀ i j, z i - z j ≤ 2 * B + |p i - p j|) :
    ∃ F : ℝ → ℝ, (∀ x y, |F x - F y| ≤ |x-y|) ∧
      ∀ i, |z i - F (p i)| ≤ B := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  exact variable_envelope a p z (fun _ => B) (by
    intro i j
    simpa [two_mul] using hz i j)

/-- A step of size w can keep a running error within a fixed tolerance b. -/
theorem choose_step {r d w b : ℝ} (hr : |r| ≤ b) (hd : |d| ≤ w) (hw : w ≤ b) :
    ∃ k : ℝ, Step k ∧ |r + d - k*w| ≤ b := by
  rcases abs_le.mp hr with ⟨hr₁, hr₂⟩
  rcases abs_le.mp hd with ⟨hd₁, hd₂⟩
  by_cases hp : r+d > b
  · exact ⟨1, Or.inr (Or.inr rfl), abs_le.mpr (by constructor <;> linarith)⟩
  by_cases hn : r+d < -b
  · exact ⟨-1, Or.inl rfl, abs_le.mpr (by constructor <;> linarith)⟩
  exact ⟨0, Or.inr (Or.inl rfl), abs_le.mpr (by constructor <;> linarith)⟩

/-- Simultaneous induction at every mesh point, allowing zero increments. -/
theorem round_path (f w : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ j, |f (j+1) - f j| ≤ w j) (hw : ∀ j, w j ≤ b) (N : ℕ) :
    ∃ k : ℕ → ℝ, (∀ j, Step (k j)) ∧
      ∀ j ≤ N, |f j - f 0 - ∑ i ∈ range j, k i * w i| ≤ b := by
  induction N with
  | zero =>
    refine ⟨fun _ => 0, fun _ => Or.inr (Or.inl rfl), ?_⟩
    intro j hj
    simpa [Nat.eq_zero_of_le_zero hj] using hb
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih
    obtain ⟨a,ha,ha'⟩ := choose_step (h n le_rfl) (hf n) (hw n)
    let l (i : ℕ) := if i = n then a else k i
    have eq (j : ℕ) (hj : j ≤ n) :
        ∑ i ∈ range j, l i * w i = ∑ i ∈ range j, k i * w i := by
      apply sum_congr rfl
      intro i hi
      simp [l, (lt_of_lt_of_le (mem_range.mp hi) hj).ne]
    refine ⟨l, fun j => ?_, ?_⟩
    · unfold l
      split
      · exact ha
      · exact hk j
    intro j hj
    by_cases hc : j ≤ n
    · rw [eq j hc]
      exact h j hc
    have he : j = n+1 := by omega
    rw [he, sum_range_succ, eq n le_rfl, show l n = a by simp [l]]
    convert ha' using 2
    ring

/-- A correction common to all probes. Each response at a probe differs from
its nearest mesh partial sum by at most b, including any individual errors. -/
theorem flatten [Nonempty ι] (p z : ι → ℝ) (q w : ℕ → ℝ)
    (j : ι → ℕ) (N : ℕ) (R : (ℕ → ℝ) → ι → ℝ) {B b : ℝ} (hb : 0 ≤ b)
    (hz : ∀ i l, z i - z l ≤ 2 * B + |p i - p l|)
    (hd : ∀ t, |q (t+1) - q t| ≤ w t) (hw : ∀ t, w t ≤ b)
    (hj : ∀ i, j i ≤ N) (close : ∀ i, |p i - q (j i)| ≤ b)
    (resp : ∀ k : ℕ → ℝ, (∀ t, Step (k t)) → ∀ i,
      |R k i - ∑ t ∈ range (j i), k t * w t| ≤ b) :
    ∃ k : ℕ → ℝ, (∀ t, Step (k t)) ∧ ∀ i l,
      z i - R k i - (z l - R k l) ≤ 2 * (B + 3*b) := by
  obtain ⟨F,hF,h⟩ := envelope p z B hz
  obtain ⟨k,hk,he⟩ := round_path (fun i => F (q i)) w hb
      (fun i => (hF _ _).trans (hd i)) hw N
  have hbound (i : ι) : |z i - R k i - F (q 0)| ≤ B + 3*b := by
    have h₁ := abs_le.mp (h i)
    have h₂ := abs_le.mp ((hF _ _).trans (close i))
    have h₃ := abs_le.mp (he (j i) (hj i))
    have h₄ := abs_le.mp (resp k hk i)
    apply abs_le.mpr
    constructor <;> linarith
  refine ⟨k,hk,fun i l => ?_⟩
  linarith [(abs_le.mp (hbound i)).2, (abs_le.mp (hbound l)).1]

/-- The radial correction with its variable allowance, normalization at zero,
and one common orientation at the deepest point. -/
theorem radial (a w : ι) (t L f : ι → ℝ) (b : ℝ)
    (ht : t a = 0) (hL : L a = 1) (hf : f a = 0)
    (bound : ∀ i, L i ≤ 1 + t i)
    (slope : ∀ i j, |f i - f j| ≤ |t i - t j|) :
    ∃ (s : ℝ) (F : ℝ → ℝ), (s = 1 ∨ s = -1) ∧ F 1 = 0 ∧
      (∀ x y, |F x - F y| ≤ |x-y|) ∧
      (∀ i, |s*f i - F (L i)| ≤ 1 + t i - L i) ∧
      s*b - s*f w + F (L w) ≤ 0 := by
  have lim (i j : ι) :
      f i - f j ≤ (1 + t i - L i) + (1 + t j - L j) + |L i - L j| := by
    have h := (le_abs_self _).trans (slope i j)
    rcases le_total (t j) (t i) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
      linarith [bound j, le_abs_self (L i - L j)]
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
      linarith [bound i, neg_le_abs (L i - L j)]
  obtain ⟨G, hG, he⟩ := variable_envelope a L f (fun i => 1 + t i - L i) lim
  have zero : G 1 = 0 := by
    have h := he a
    simp [ht, hL, hf] at h
    exact h
  by_cases ok : b - f w + G (L w) ≤ 0
  · refine ⟨1, G, Or.inl rfl, zero, hG, ?_, ?_⟩
    · simpa using he
    · simpa using ok
  · refine ⟨-1, fun x => -G x, Or.inr rfl, by simp [zero], ?_, ?_, ?_⟩
    · intro x y
      rw [neg_sub_neg, abs_sub_comm]
      exact hG x y
    · intro i
      rw [neg_one_mul, neg_sub_neg, abs_sub_comm]
      exact he i
    · push_neg at ok
      simp only [neg_one_mul]
      linarith

end PQSP.Profile
