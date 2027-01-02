import CycleCore

/-!
# Barycentric representation and the reverse implication

The vertices are t/n minus the indicator of the prefix of length t,
with the full prefix used in place of the empty one. In particular the
last vertex is zero. A zero total is handled without dividing by it.
-/

noncomputable section
open Finset
namespace Cycle

variable {X : Type*} {n : ℕ} {F : ℕ → X → ℝ} {M : ℕ → ℝ} {L : ℝ}

/-- A convex combination uses only the first n coefficients. -/
def Probability (n : ℕ) (p : ℕ → ℝ) : Prop :=
  (∀ t ∈ range n, 0 ≤ p t) ∧ ∑ t ∈ range n, p t = 1

/-- A test-independent translation of the scaled prefix simplex. -/
def InSimplex (n : ℕ) (F : ℕ → X → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ c : ℕ → ℝ, ∑ i ∈ range n, c i = 0 ∧
    ∀ x : X, ∃ p : ℕ → ℝ, Probability n p ∧
      ∀ i ∈ range n, F i x - mean n (fun j => F j x) - c i = L * blend n p i

theorem normalize (hn : 0 < n) (a : ℕ → ℝ)
    (ha : ∀ i ∈ range n, 0 ≤ a i) (ht : ∑ i ∈ range n, a i = L) :
    ∃ p : ℕ → ℝ, Probability n p ∧ ∀ i, blend n a i = L * blend n p i := by
  have hL : 0 ≤ L := ht ▸ sum_nonneg ha
  rcases hL.eq_or_lt with e | h
  · refine ⟨fun t => if t = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro t _
      dsimp only
      split <;> norm_num
    · simp [hn]
    · intro i
      rw [← e, zero_mul]
      refine sum_eq_zero fun t ht' => ?_
      have hw : a t ≤ L := (single_le_sum ha ht').trans_eq ht
      rw [le_antisymm (hw.trans_eq e.symm) (ha t ht'), zero_mul]
  · refine ⟨fun t => a t * L⁻¹, ⟨?_, ?_⟩, ?_⟩
    · exact fun t ht' => mul_nonneg (ha t ht') (inv_nonneg.mpr h.le)
    · rw [← sum_mul, ht, mul_inv_cancel₀ h.ne']
    · intro i
      unfold blend
      rw [mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      field_simp

theorem caps_simplex [Nonempty X] (hn : 0 < n) (h : Caps n F M) :
    InSimplex n F (∑ t ∈ range n, M t) := by
  refine ⟨total_nonneg h, offset n M, offset_zero hn M, ?_⟩
  intro x
  obtain ⟨p, hp, hrep⟩ := normalize hn _ (slack_nonneg h x) (slack_total F M x)
  exact ⟨p, hp, fun i hi => (centered_identity hn F M x i hi).trans (hrep i)⟩

/-- A prefix vertex is increasing along all but the closing edge. -/
theorem vertex_edge {i : ℕ} (hi : i ∈ range n) (t : ℕ) :
    vertex n t i - vertex n t ((i+1)%n) ≤ if i+1 = n then 1 else 0 := by
  have h := mem_range.mp hi
  by_cases e : i+1 = n
  · rw [if_pos e, e, Nat.mod_self]
    simp only [vertex, Nat.zero_le, if_true]
    split <;> linarith
  · have lt : i+1 < n := by omega
    rw [if_neg e, Nat.mod_eq_of_lt lt]
    by_cases a : i ≤ t
    · simp only [vertex, if_pos a]
      split <;> linarith
    · have b : ¬ i+1 ≤ t := by omega
      simp [vertex, a, b]

theorem blend_edge {i : ℕ} (hi : i ∈ range n)
    {p : ℕ → ℝ} (hp : Probability n p) :
    blend n p i - blend n p ((i+1)%n) ≤ if i+1 = n then 1 else 0 := by
  let z : ℝ := if i+1 = n then 1 else 0
  unfold blend
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ range n, p t * z := by
      refine sum_le_sum fun t ht => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (vertex_edge hi t) (hp.1 t ht)
    _ = z := by rw [← sum_mul, hp.2, one_mul]

theorem simplex_caps (hn : 0 < n) (h : InSimplex n F L) :
    ∃ M, Caps n F M ∧ ∑ t ∈ range n, M t = L := by
  obtain ⟨hL, c, _, hx⟩ := h
  refine ⟨fun i => c i - c ((i+1)%n) + L * (if i+1 = n then 1 else 0), ?_, ?_⟩
  · intro i hi x
    obtain ⟨p, hp, hc⟩ := hx x
    have e := hc i hi
    have e' := hc ((i+1)%n) (mem_range.mpr (Nat.mod_lt _ hn))
    have b := mul_le_mul_of_nonneg_left (blend_edge hi hp) hL
    dsimp only [contrast]
    rw [mul_sub] at b
    linarith
  · have cyc : ∑ i ∈ range n, (c i - c ((i+1)%n)) = 0 := by
      have v := contrast_sum (fun i (_ : Unit) => c i) () n (le_refl n)
      simpa only [contrast, Nat.mod_self, sub_self] using v
    have s : ∑ i ∈ range n, (if i+1 = n then (1:ℝ) else 0) = 1 := by
      obtain _ | n := n
      · omega
      simp [Nat.succ_eq_add_one]
    rw [sum_add_distrib, cyc, zero_add, ← mul_sum, s, mul_one]

/-- The cyclic and barycentric conditions are equivalent at the same total. -/
theorem cycle_iff_simplex [Nonempty X] (hn : 0 < n) :
    (∃ M, Caps n F M ∧ ∑ t ∈ range n, M t = L) ↔ InSimplex n F L := by
  constructor
  · rintro ⟨M, h, rfl⟩
    exact caps_simplex hn h
  · exact simplex_caps hn

end Cycle
