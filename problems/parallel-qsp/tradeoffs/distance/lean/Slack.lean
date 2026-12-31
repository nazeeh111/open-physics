import Profile

/-! # Clipping a common cap and recovering exact degree prescriptions -/
noncomputable section
namespace Ordinary
variable {α μ : Type*} (P : Model α)

theorem height_ge_one {a : Row α α} (ha : Good P a) : 1 ≤ height P a := by
  have h : BddAbove (profile P a '' Set.Icc (-1:ℝ) 1) := by
    refine ⟨mass P.wt a.items, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total 0 t with h0 | h0
    · exact (right_le P ha h0 ht.2).trans
        (mass_ge_one (fun z hz => P.high z (ha.2 z hz)))
    · have hy : 0 ≤ t + 1 := by linarith [ht.1]
      have hy' : t + 1 ≤ 1 := by linarith
      obtain ⟨_,_,ml,_,bound⟩ := P.left _ hy hy'
      have hu : P.leftM (t+1) ≤ 1 := by
        have h := bound 1 0 (by push_cast; linarith [P.scale])
        simpa using h
      have hm := mass_le_power a.markers (P.nn (-1+(t+1))) (s := 1)
        (fun z hz => (ml z (ha.1 z hz)).trans hu)
      have hr := mass_mono a.items (P.nn (-1+(t+1)))
        (fun z hz => P.upper z (ha.2 z hz) (t+1) hy hy')
      rw [one_pow, show -1+(t+1)=t by ring] at hm
      rw [show -1+(t+1)=t by ring] at hr
      exact (mul_le_of_le_one_left (mass_nonneg (P.nn _) _) hm).trans hr
  rw [← at_right P ha]
  apply le_csSup h
  exact ⟨1, by constructor <;> norm_num, rfl⟩

theorem cost_lower {caps : List ℕ} {ms xs : List α} {rs : List (Row α α)}
    (ho : caps.Pairwise (· ≥ ·)) (ha : Good P ⟨ms,xs⟩)
    (hs : xs.Pairwise (fun x y => P.wt x ≤ P.wt y))
    (hf : Fits caps ms xs rs) :
    mass P.wt (xs.take (gap caps ms.length xs.length)) ≤ mass (height P) rs := by
  apply (sorting_lower hf ho hs (fun x hx => P.high x (ha.2 x hx))).trans
  rw [← cost_eq]
  have hg := rows_good P ha hf
  have aux : ∀ ts : List (Row α α), (∀ a ∈ ts, Good P a) →
     mass (fun a : Row α α => mass P.wt a.pays) ts ≤ mass (height P) ts ∧
     1 ≤ mass (height P) ts := by
    intro ts ht
    induction ts with
    | nil => simp [mass]
    | cons b ts ih =>
      have hb := ht b (by simp)
      have hu : mass P.wt b.pays ≤ height P b := by
        unfold Row.pays
        split
        · exact (unmarked_peak P hb (by assumption)).ge
        · simpa [mass] using height_ge_one P hb
      have hl : 1 ≤ mass P.wt b.pays := by
        unfold Row.pays
        split
        · exact mass_ge_one (fun z hz => P.high z (hb.2 z hz))
        · simp [mass]
      obtain ⟨hs', ht'⟩ := ih (fun t h => ht t (List.mem_cons_of_mem _ h))
      rw [mass_cons, mass_cons]
      exact ⟨(mul_le_mul_of_nonneg_left hs' (zero_le_one.trans hl)).trans
          (mul_le_mul_of_nonneg_right hu (zero_le_one.trans ht')),
        one_le_mul_of_one_le_of_one_le (hl.trans hu) ht'⟩
  exact (aux _ hg).1

theorem degree_when_full {caps : List ℕ} {ms : List μ} {xs : List α}
    {rs : List (Row μ α)} (hf : Fits caps ms xs rs)
    (h : ms.length + xs.length = caps.sum) :
    rs.map Row.size = caps :=
  exact_degrees hf.1 (by rw [hf.2.1.length_eq, hf.2.2.length_eq, h])

theorem prescribed_minimum {caps : List ℕ} {ms xs : List α}
    (ho : caps.Pairwise (· ≥ ·)) (h : ms.length + xs.length = caps.sum)
    (hc : ∀ c ∈ caps, c ≤ ⌈P.s⌉₊)
    (ha : Good P ⟨ms,xs⟩) (hl : (xs.length : ℝ) ≤ ms.length * P.s)
    (hs : xs.Pairwise (fun x y => P.wt x ≤ P.wt y)) :
    IsLeast {t : ℝ | ∃ rs, Fits caps ms xs rs ∧ rs.map Row.size = caps ∧
      t = mass (height P) rs / height P ⟨ms,xs⟩}
      (mass P.wt (xs.take (gap caps ms.length xs.length))) := by
  obtain ⟨⟨rs,hf,he⟩, bound⟩ := sorted_minimum P ho h.le hc ha hl hs
  constructor
  · exact ⟨rs,hf,degree_when_full hf h,he⟩
  · rintro t ⟨us,hu,_,ht⟩
    exact bound (show t ∈ prices P caps ms xs from ⟨us,hu,ht⟩)

theorem common_gap (k r l q : ℕ) (hr : r ≤ k) :
    gap (List.replicate k q) r l = r+l-r*q := by
  rw [gap, List.take_replicate, min_eq_left hr, List.sum_replicate, smul_eq_mul]

theorem grow_caps {k c d : ℕ} {ms : List μ} {xs : List α}
    {rs : List (Row μ α)} (hf : Fits (List.replicate k c) ms xs rs) (h : c ≤ d) :
    Fits (List.replicate k d) ms xs rs := by
  refine ⟨?_, hf.2⟩
  have f := hf.1
  clear hf
  induction k generalizing rs with
  | zero => exact f
  | succ k ih =>
    rw [List.replicate_succ] at f ⊢
    cases f with
    | cons hx ht => exact .cons (hx.trans h) (ih ht)

theorem common_minimum {ms xs : List α} {k q : ℕ}
    (hk : ms.length ≤ k) (h : ms.length + xs.length ≤ k*q)
    (ha : Good P ⟨ms,xs⟩)
    (he : ((ms.length + xs.length : ℕ) : ℝ) = ms.length * P.s)
    (hs : xs.Pairwise (fun x y => P.wt x ≤ P.wt y)) :
    IsLeast (prices P (List.replicate k q) ms xs)
      (mass P.wt (xs.take (ms.length + xs.length - ms.length*q))) := by
  have hl : (xs.length : ℝ) ≤ ms.length * P.s := by
    rw [← he, Nat.cast_add]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have ho (c : ℕ) : (List.replicate k c).Pairwise (· ≥ ·) :=
    List.pairwise_replicate.mpr (.inr le_rfl)
  have aux (c : ℕ) (hc : c ≤ ⌈P.s⌉₊) (hu : ms.length + xs.length ≤ k*c) :
      IsLeast (prices P (List.replicate k c) ms xs)
        (mass P.wt (xs.take (ms.length + xs.length - ms.length*c))) := by
    rw [← common_gap _ _ _ _ hk]
    refine sorted_minimum P (ho c) ?_ ?_ ha hl hs
    · rwa [List.sum_replicate, smul_eq_mul]
    · intro d hd
      rw [(List.mem_replicate.mp hd).2]
      exact hc
  rcases le_total q ⌈P.s⌉₊ with hq | hq
  · exact aux q hq h
  have hu : ms.length + xs.length ≤ ms.length * ⌈P.s⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [he, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have v := aux ⌈P.s⌉₊ le_rfl (hu.trans (Nat.mul_le_mul_right _ hk))
  have hv := hu.trans (Nat.mul_le_mul_left _ hq)
  rw [Nat.sub_eq_zero_of_le hu] at v
  constructor
  · obtain ⟨rs,hf,heq⟩ := v.1
    rw [Nat.sub_eq_zero_of_le hv]
    exact ⟨rs,grow_caps hf hq,heq⟩
  · rintro _ ⟨rs,hf,rfl⟩
    rw [show height P ⟨ms,xs⟩ = 1 from marked_peak P ha hl, div_one,
      ← common_gap _ _ _ _ hk]
    exact cost_lower P (ho _) ha hs hf

end Ordinary
