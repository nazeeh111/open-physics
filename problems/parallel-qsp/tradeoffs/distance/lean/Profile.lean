import Assignment
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

/-!
# Deriving a continuous norm optimum from endpoint bounds

All factors are real nonnegative moduli, normalized at +1. The two
occurrence types can overlap as sets. We require arbitrary labels
to keep track of prescriptions even at equal weights.
-/
noncomputable section
namespace Ordinary

variable {α : Type*}

/-- A single normalized modulus on the interval. -/
structure Model (α : Type*) where
  value : ℝ → α → ℝ
  wt : α → ℝ
  marker : α → Prop
  regular : α → Prop
  s : ℝ
  scale : 6 ≤ s
  leftM : ℝ → ℝ
  leftR : ℝ → ℝ
  nn : ∀ x a, 0 ≤ value x a
  norm : ∀ a, marker a ∨ regular a → value 1 a = 1
  right : ∀ a, marker a ∨ regular a → ∀ x, 0 ≤ x → x ≤ 1 → value x a ≤ 1
  high : ∀ a, regular a → 1 ≤ wt a
  low : ∀ a, regular a → value (-1) a = wt a
  upper : ∀ a, regular a → ∀ y, 0 ≤ y → y ≤ 1 → value (-1+y) a ≤ wt a
  left : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ leftM y ∧ 0 ≤ leftR y ∧
    (∀ a, marker a → value (-1+y) a ≤ leftM y) ∧
    (∀ a, regular a → value (-1+y) a ≤ leftR y) ∧
    (∀ m l : ℕ, (l : ℝ) ≤ m*s → leftM y ^ m * leftR y ^ l ≤ 1)

theorem mass_nonneg {w : α → ℝ} (h : ∀ x, 0 ≤ w x) (xs : List α) :
    0 ≤ mass w xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [mass_cons]
    exact mul_nonneg (h x) ih

theorem mass_mono {u v : α → ℝ} (xs : List α) (h : ∀ x, 0 ≤ u x)
    (hle : ∀ x ∈ xs, u x ≤ v x) : mass u xs ≤ mass v xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [mass_cons, mass_cons]
    have e := hle x (by simp)
    exact mul_le_mul e (ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)))
      (mass_nonneg h _) ((h x).trans e)

theorem mass_const (s : ℝ) (xs : List α) :
    mass (fun _ => s) xs = s ^ xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [mass_cons, ih, List.length_cons, pow_succ']

theorem mass_le_power {w : α → ℝ} {s : ℝ} (xs : List α) (h : ∀ x, 0 ≤ w x)
    (hle : ∀ x ∈ xs, w x ≤ s) : mass w xs ≤ s ^ xs.length := by
  rw [← mass_const]
  exact mass_mono xs h hle

theorem mass_congr {u v : α → ℝ} (xs : List α)
    (h : ∀ x ∈ xs, u x = v x) : mass u xs = mass v xs := by
  unfold mass
  rw [List.map_congr_left h]

variable (P : Model α)

def Good (a : Row α α) : Prop :=
  (∀ z ∈ a.markers, P.marker z) ∧ (∀ z ∈ a.items, P.regular z)

def profile (a : Row α α) (x : ℝ) : ℝ :=
  mass (P.value x) a.markers * mass (P.value x) a.items

def height (a : Row α α) : ℝ :=
  sSup (profile P a '' Set.Icc (-1) 1)

theorem peak_eq {a : Row α α} {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1)
    (h : ∀ t ∈ Set.Icc (-1:ℝ) 1, profile P a t ≤ profile P a x) :
    height P a = profile P a x := by
  have hg : IsGreatest (profile P a '' Set.Icc (-1:ℝ) 1) (profile P a x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  exact hg.csSup_eq

theorem at_right {a : Row α α} (ha : Good P a) : profile P a 1 = 1 := by
  have hm := mass_congr (u := P.value 1) (v := fun _ => 1) a.markers
    (fun z hz => P.norm z (.inl (ha.1 z hz)))
  have hr := mass_congr (u := P.value 1) (v := fun _ => 1) a.items
    (fun z hz => P.norm z (.inr (ha.2 z hz)))
  rw [profile, hm, hr, mass_const, mass_const]
  simp

theorem right_le {a : Row α α} (ha : Good P a) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    profile P a x ≤ 1 := by
  have hm := mass_le_power a.markers (P.nn x) (s := 1)
    (fun z hz => P.right z (.inl (ha.1 z hz)) x hx hx')
  have hr := mass_le_power a.items (P.nn x) (s := 1)
    (fun z hz => P.right z (.inr (ha.2 z hz)) x hx hx')
  rw [one_pow] at hm hr
  exact mul_le_one₀ hm (mass_nonneg (P.nn x) _) hr

theorem left_le {a : Row α α} (ha : Good P a) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    profile P a (-1+y) ≤ P.leftM y ^ a.markers.length * P.leftR y ^ a.items.length := by
  obtain ⟨mn, _, ml, rl, _⟩ := P.left y hy hy'
  exact mul_le_mul
    (mass_le_power _ (P.nn _) (fun z hz => ml z (ha.1 z hz)))
    (mass_le_power _ (P.nn _) (fun z hz => rl z (ha.2 z hz)))
    (mass_nonneg (P.nn _) _) (pow_nonneg mn _)

/-- No rationality or integer divisibility restriction on the scale. -/
theorem marked_peak {a : Row α α} (ha : Good P a)
    (h : (a.items.length : ℝ) ≤ a.markers.length * P.s) : height P a = 1 := by
  rw [← at_right P ha]
  apply peak_eq P (by constructor <;> norm_num)
  intro t ht
  rw [at_right P ha]
  rcases le_total 0 t with h0 | h0
  · exact right_le P ha h0 ht.2
  · have hy : 0 ≤ t + 1 := by linarith [ht.1]
    have hy' : t + 1 ≤ 1 := by linarith
    have u := (left_le P ha hy hy').trans ((P.left _ hy hy').2.2.2.2 _ _ h)
    rwa [show -1+(t+1)=t by ring] at u

theorem unmarked_peak {a : Row α α} (ha : Good P a) (h0 : a.markers.length = 0) :
    height P a = mass P.wt a.items := by
  have em := List.length_eq_zero_iff.mp h0
  have ee : ∀ x, profile P a x = mass (P.value x) a.items := by
    intro t
    simp [profile, em, mass]
  have e : profile P a (-1) = mass P.wt a.items := by
    rw [ee]
    exact mass_congr _ (fun z hz => P.low z (ha.2 z hz))
  rw [← e]
  apply peak_eq P (by constructor <;> norm_num)
  intro t ht
  rw [e]
  rcases le_total 0 t with h | h
  · exact (right_le P ha h ht.2).trans (mass_ge_one (fun z hz => P.high z (ha.2 z hz)))
  · rw [ee]
    apply mass_mono _ (P.nn t)
    intro z hz
    have u := P.upper z (ha.2 z hz) (t+1) (by linarith [ht.1]) (by linarith)
    rwa [show -1+(t+1)=t by ring] at u

theorem row_height {a : Row α α} (ha : Good P a) (hc : a.size ≤ ⌈P.s⌉₊) :
    height P a = mass P.wt a.pays := by
  unfold Row.pays
  split
  · exact unmarked_peak P ha (by assumption)
  · rename_i hm
    have lt : a.items.length < ⌈P.s⌉₊ := by unfold Row.size at hc; omega
    have ml : (1:ℝ) ≤ a.markers.length := by exact_mod_cast (show 1 ≤ a.markers.length by omega)
    have ht := (Nat.lt_ceil.mp lt).le.trans
      (show P.s ≤ a.markers.length * P.s from le_mul_of_one_le_left
        (by linarith [P.scale]) ml)
    rw [marked_peak P ha ht]
    simp [mass]

theorem row_cost {rs : List (Row α α)} (h : ∀ a ∈ rs, Good P a ∧ a.size ≤ ⌈P.s⌉₊) :
    mass (height P) rs = mass P.wt (paid rs) := by
  rw [← cost_eq]
  exact mass_congr _ (fun a ha => row_height P (h a ha).1 (h a ha).2)

theorem rows_good {caps : List ℕ} {rs : List (Row α α)} {ms xs : List α}
    (h : Good P ⟨ms,xs⟩) (hf : Fits caps ms xs rs) :
    ∀ a ∈ rs, Good P a := by
  intro a ha
  exact ⟨fun z hz => h.1 z (hf.2.1.mem_iff.mp (List.mem_flatMap.mpr ⟨a,ha,hz⟩)),
    fun z hz => h.2 z (hf.2.2.mem_iff.mp (List.mem_flatMap.mpr ⟨a,ha,hz⟩))⟩

theorem rows_small {caps : List ℕ} {rs : List (Row α α)}
    (hf : List.Forall₂ (fun c a => a.size ≤ c) caps rs)
    (h : ∀ c ∈ caps, c ≤ ⌈P.s⌉₊) :
    ∀ a ∈ rs, a.size ≤ ⌈P.s⌉₊ := by
  induction hf with
  | nil => simp
  | cons h₁ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hx
    · exact h₁.trans (h _ (by simp))
    · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) _ hx

def prices (caps : List ℕ) (ms xs : List α) : Set ℝ :=
  {t : ℝ | ∃ rs, Fits caps ms xs rs ∧
    t = mass (height P) rs / height P ⟨ms,xs⟩}

theorem sorted_minimum {caps : List ℕ} {ms xs : List α}
    (ho : caps.Pairwise (· ≥ ·)) (h : ms.length + xs.length ≤ caps.sum)
    (hc : ∀ c ∈ caps, c ≤ ⌈P.s⌉₊)
    (ha : Good P ⟨ms,xs⟩) (hl : (xs.length : ℝ) ≤ ms.length * P.s)
    (hs : xs.Pairwise (fun x y => P.wt x ≤ P.wt y)) :
    IsLeast (prices P caps ms xs) (mass P.wt (xs.take (gap caps ms.length xs.length))) := by
  have e : height P ⟨ms,xs⟩ = 1 := marked_peak P ha hl
  have hcst : ∀ rs, Fits caps ms xs rs → mass (height P) rs = mass P.wt (paid rs) :=
    fun rs hf => row_cost P (fun a hmem =>
      ⟨rows_good P ha hf a hmem, rows_small P hf.1 hc a hmem⟩)
  constructor
  · obtain ⟨rs,hf,he⟩ := allocate ho h
    exact ⟨rs,hf, by rw [e, div_one, hcst rs hf, he]⟩
  · rintro _ ⟨rs,hf,rfl⟩
    rw [e, div_one, hcst rs hf]
    exact sorting_lower hf ho hs (fun x hx => P.high x (ha.2 x hx))

end Ordinary
