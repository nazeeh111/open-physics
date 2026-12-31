import Sorting

/-! # Threshold, equal weights and the power lower bound -/
noncomputable section
namespace Ordinary

variable {α : Type*}

theorem mass_eq_one_iff {w : α → ℝ} {xs : List α}
    (h : ∀ z ∈ xs, 1 < w z) : mass w xs = 1 ↔ xs = [] := by
  cases xs with
  | nil => simp [mass]
  | cons z xs =>
    have h1 := mass_ge_one (w := w) (xs := xs)
      (fun t ht => (h _ (List.mem_cons_of_mem z ht)).le)
    have hv := h z (by simp)
    have hx : 1 < mass w (z :: xs) := by
      rw [mass_cons]
      exact hv.trans_le (le_mul_of_one_le_right (zero_le_one.trans hv.le) h1)
    simp [ne_of_gt hx]

theorem unit_threshold {s : ℝ} {ms xs : List ℂ} {k q : ℕ} (h : 6 ≤ s)
    (hm : ∀ z ∈ ms, Marker s z) (hx : ∀ z ∈ xs, Regular s z)
    (he : ((ms.length + xs.length : ℕ) : ℝ) = ms.length * s)
    (hr : 0 < ms.length) (hw : ∀ z ∈ xs, 1 < weight z)
    (hs : xs.Pairwise (fun z w => weight z ≤ weight w))
    (hk : ms.length ≤ k) (ht : ms.length + xs.length ≤ k*q) :
    IsLeast (costs (List.replicate k q) ms xs) 1 ↔ ⌈s⌉₊ ≤ q := by
  have opt := common_cost h hm hx he hs hk ht
  let d := ms.length + xs.length - ms.length*q
  have hh : (0:ℝ) < ms.length := by exact_mod_cast hr
  have hd : d = 0 ↔ ⌈s⌉₊ ≤ q := by
    have cmp : s ≤ (q : ℝ) ↔ ms.length * s ≤ ms.length * (q:ℝ) :=
      ⟨fun ht => mul_le_mul_of_nonneg_left ht hh.le,
       fun ht => le_of_mul_le_mul_left ht hh⟩
    rw [Nat.ceil_le, cmp, ← he, ← Nat.cast_mul, Nat.cast_le]
    exact Nat.sub_eq_zero_iff_le
  have hl : 0 < xs.length := by
    have p : (0:ℝ) < xs.length := by
      rw [Nat.cast_add] at he
      nlinarith
    exact_mod_cast p
  have hm1 : mass weight (xs.take d) = 1 ↔ ⌈s⌉₊ ≤ q := by
    rw [mass_eq_one_iff (fun z hz => hw z ((List.take_sublist _ _).subset hz)),
        ← List.length_eq_zero_iff, List.length_take, ← hd]
    omega
  constructor
  · intro e
    exact hm1.mp (opt.unique e)
  · intro e
    rw [← hm1.mpr e]
    exact opt

theorem uniform_cost {s β : ℝ} {ms xs : List ℂ} {k q : ℕ} (h : 6 ≤ s)
    (hm : ∀ z ∈ ms, Marker s z) (hx : ∀ z ∈ xs, Regular s z)
    (he : ((ms.length + xs.length : ℕ) : ℝ) = ms.length * s)
    (hw : ∀ z ∈ xs, weight z = β)
    (hk : ms.length ≤ k) (ht : ms.length + xs.length ≤ k*q) (hq : 1 ≤ q) :
    IsLeast (costs (List.replicate k q) ms xs)
      (β ^ (ms.length + xs.length - ms.length*q)) := by
  have ord : xs.Pairwise (fun z w => weight z ≤ weight w) := by
    clear hx he ht
    induction xs with
    | nil => exact .nil
    | cons z xs ih =>
      refine List.pairwise_cons.mpr ⟨?_, ih (fun t ht => hw _ (List.mem_cons_of_mem _ ht))⟩
      intro t ht
      exact (hw z (by simp)).le.trans (hw _ (List.mem_cons_of_mem _ ht)).ge
  have opt := common_cost h hm hx he ord hk ht
  let d := ms.length + xs.length - ms.length*q
  have le : d ≤ xs.length := by
    have := Nat.mul_le_mul_left ms.length hq
    unfold d
    omega
  have eq : mass weight (xs.take d) = β^d := by
    rw [mass_congr (v := fun _ => β) _ (fun z hz => hw z ((List.take_sublist _ _).subset hz)),
      mass_const, List.length_take, min_eq_left le]
  rw [← eq]
  exact opt

/-- A scalar estimate for any minority fraction r/k at most one half. -/
theorem exponent_lower {s k q r : ℝ} (hr : 0 < r) (hk : 2*r ≤ k)
    (hq : 3 ≤ q) (he : k*q = r*s) :
    (2*q) ^ (r*(k-r)/k) ≤ s ^ ((k-r)*q/(s-1)) := by
  have hk' : 0 < k := by linarith
  have hp : 0 < q := by linarith
  have hs : 2*q ≤ s := by
    apply le_of_mul_le_mul_left _ hr
    nlinarith [mul_le_mul_of_nonneg_right hk hp.le]
  have hl : 1 ≤ s := by linarith
  have hrk : 0 ≤ k-r := by linarith
  have p : 0 ≤ r*(k-r)/k := by positivity
  apply (Real.rpow_le_rpow (by linarith : 0 ≤ 2*q) hs p).trans
  apply Real.rpow_le_rpow_of_exponent_le hl
  rw [div_le_div_iff₀ hk' (by linarith : 0 < s-1)]
  calc
    _ = (k-r)*(r*s) - (k-r)*r := by ring
    _ ≤ (k-r)*(r*s) := sub_le_self _ (mul_nonneg hrk hr.le)
    _ = _ := by rw [← he]; ring

/-- With all weights maximal, every allowed assignment has the power loss. -/
theorem saturated_lower {s : ℝ} {ms xs : List ℂ} {k q : ℕ} (h : 6 ≤ s)
    (hm : ∀ z ∈ ms, Marker s z) (hx : ∀ z ∈ xs, Regular s z)
    (he : ((ms.length + xs.length : ℕ) : ℝ) = ms.length * s)
    (hw : ∀ z ∈ xs, weight z = B s)
    (hr : 0 < ms.length) (hk : 2*ms.length ≤ k)
    (ht : ms.length + xs.length = k*q) (hq : 3 ≤ q)
    {t : ℝ} (mem : t ∈ costs (List.replicate k q) ms xs) :
    (2*(q : ℝ)) ^ ((ms.length:ℝ)*(k-ms.length:ℝ)/k) ≤ t := by
  have e : (k:ℝ)*q = ms.length*s := by rw [← Nat.cast_mul, ← ht, he]
  have g := exponent_lower (r := (ms.length : ℝ)) (k := (k : ℝ)) (q := (q : ℝ))
    (by exact_mod_cast hr) (by exact_mod_cast hk) (by exact_mod_cast hq) e
  apply le_trans _ ((uniform_cost h hm hx he hw (by omega : ms.length ≤ k)
    ht.le (by omega : 1 ≤ q)).2 mem)
  rw [ht, ← Nat.sub_mul, B, ← Real.rpow_mul_natCast (by linarith : 0 ≤ s),
    Nat.cast_mul, Nat.cast_sub (by omega : ms.length ≤ k),
    show (1/(s-1))*(((k:ℝ)-ms.length)*q) = ((k:ℝ)-ms.length)*q/(s-1) by ring]
  exact g

end Ordinary
