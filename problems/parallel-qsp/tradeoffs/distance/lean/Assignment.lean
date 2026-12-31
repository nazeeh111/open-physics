import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Perm.Subperm

/-!
# Sorting ordinary weights across capacity-constrained slots

The two lists in a slot are occurrence lists. Permutations preserve all
labels, including repeated weights and repeated root locations.
-/

noncomputable section
namespace Ordinary

variable {α μ : Type*}

/-- The product of the weights on a list of occurrences. -/
def mass (w : α → ℝ) (xs : List α) : ℝ := (xs.map w).prod

theorem mass_cons (w : α → ℝ) (x : α) (xs : List α) :
    mass w (x :: xs) = w x * mass w xs := by simp [mass]

theorem mass_append (w : α → ℝ) (xs ys : List α) :
    mass w (xs ++ ys) = mass w xs * mass w ys := by simp [mass]

theorem mass_ge_one {w : α → ℝ} {xs : List α} (h : ∀ x ∈ xs, 1 ≤ w x) :
    1 ≤ mass w xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [mass_cons]
    exact one_le_mul_of_one_le_of_one_le (h x (by simp))
      (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

/-- The prefix improves when the first element is restored to an ordered list. -/
theorem mass_shift {w : α → ℝ} {xs : List α} {x : α}
    (h : ∀ y ∈ xs, w x ≤ w y) (hp : ∀ y ∈ xs, 1 ≤ w y)
    {n : ℕ} (hn : n ≤ xs.length) :
    mass w ((x :: xs).take n) ≤ mass w (xs.take n) := by
  cases n with
  | zero => simp
  | succ n =>
    have lt : n < xs.length := hn
    rw [List.take_succ_cons, List.take_succ_eq_append_getElem lt, mass_cons,
        mass_append, mul_comm (w x)]
    have h1 := mass_ge_one (w := w) (xs := xs.take n)
      (fun t ht => hp t ((List.take_sublist _ _).subset ht))
    have hx := h xs[n] (List.getElem_mem _)
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans h1)
    simpa [mass] using hx

/-- An arbitrary subsequence of at least n terms costs at least the first n. -/
theorem mass_sublist {w : α → ℝ} {ys xs : List α} (sub : ys.Sublist xs)
    (hs : xs.Pairwise (fun a b => w a ≤ w b))
    (hp : ∀ y ∈ xs, 1 ≤ w y) {n : ℕ} (hn : n ≤ ys.length) :
    mass w (xs.take n) ≤ mass w ys := by
  induction sub generalizing n with
  | slnil => simp [mass]
  | @cons ys xs a sub ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    have hpt : ∀ y ∈ xs, 1 ≤ w y := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    exact (mass_shift ha hpt (hn.trans sub.length_le)).trans (ih ht hpt hn)
  | @cons₂ ys xs a sub ih =>
    cases n with
    | zero =>
      have hpy : ∀ y ∈ a :: ys, 1 ≤ w y :=
        fun y hy => hp y ((sub.cons₂ a).subset hy)
      simpa [mass] using (mass_ge_one hpy)
    | succ n =>
      rw [List.take_succ_cons, mass_cons, mass_cons]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hp a (by simp)))
      exact ih (List.pairwise_cons.mp hs).2
        (fun y hy => hp y (List.mem_cons_of_mem _ hy)) (by simpa using hn)

/-- The basic sorting lower bound allows an arbitrary permutation. -/
theorem mass_subperm {w : α → ℝ} {ys xs : List α} (sub : ys.Subperm xs)
    (hs : xs.Pairwise (fun a b => w a ≤ w b))
    (hp : ∀ y ∈ xs, 1 ≤ w y) {n : ℕ} (hn : n ≤ ys.length) :
    mass w (xs.take n) ≤ mass w ys := by
  obtain ⟨zs, perm, part⟩ := sub
  have e : mass w zs = mass w ys := (perm.map w).prod_eq
  rw [← e]
  exact mass_sublist part hs hp (by rwa [perm.length_eq])

/-- One slot holds a list of marker labels and a list of ordinary labels. -/
structure Row (μ α : Type*) where
  markers : List μ
  items : List α

def Row.size (a : Row μ α) : ℕ := a.markers.length + a.items.length

def Row.pays (a : Row μ α) : List α :=
  if a.markers.length = 0 then a.items else []

def paid (rs : List (Row μ α)) := rs.flatMap Row.pays

/-- Slot sizes obey their caps and both multisets of labels are preserved. -/
def Fits (caps : List ℕ) (ms : List μ) (xs : List α) (rs : List (Row μ α)) : Prop :=
  List.Forall₂ (fun c a => a.size ≤ c) caps rs ∧
  (rs.flatMap Row.markers).Perm ms ∧ (rs.flatMap Row.items).Perm xs

/-- Sort the caps in descending order. -/
def gap (caps : List ℕ) (r l : ℕ) : ℕ := r + l - (caps.take r).sum

theorem paid_subperm (rs : List (Row μ α)) : (paid rs).Subperm (rs.flatMap Row.items) := by
  induction rs with
  | nil => exact (List.Perm.refl _).subperm
  | cons a rs ih =>
    change (a.pays ++ paid rs).Subperm (a.items ++ rs.flatMap Row.items)
    unfold Row.pays
    split
    · exact (List.subperm_append_left _).mpr ih
    · rw [List.nil_append]
      exact ih.trans ⟨_, .refl _, List.sublist_append_right _ _⟩

theorem sum_prefix (cs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    (cs.take i).sum ≤ (cs.take j).sum := by
  have e := congrArg List.sum (List.take_append_drop i (cs.take j))
  rw [List.sum_append, List.take_take, min_eq_left h] at e
  omega

theorem sum_shift {c : ℕ} {cs : List ℕ} (h : ∀ d ∈ cs, c ≥ d) (r : ℕ) :
    (cs.take r).sum ≤ ((c :: cs).take r).sum := by
  cases r with
  | zero => simp
  | succ r =>
    rw [List.take_succ_cons, List.sum_cons, List.take_succ, List.sum_append]
    by_cases hr : r < cs.length
    · rw [List.getElem?_eq_getElem hr]
      have hc := h cs[r] (List.getElem_mem _)
      simpa [add_comm] using Nat.add_le_add_right hc (cs.take r).sum
    · rw [List.getElem?_eq_none (by omega)]
      simp

theorem slot_bound {caps : List ℕ} {rs : List (Row μ α)}
    (hf : List.Forall₂ (fun c a => a.size ≤ c) caps rs)
    (ho : caps.Pairwise (· ≥ ·)) :
    (rs.flatMap Row.markers).length + (rs.flatMap Row.items).length ≤
      (paid rs).length + (caps.take (rs.flatMap Row.markers).length).sum := by
  induction hf with
  | nil => simp [paid]
  | @cons c a cs rs ha _ ih =>
    obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp ho
    have ht := ih hcs
    unfold Row.size at ha
    unfold paid at ht ⊢
    simp only [List.flatMap_cons, List.length_append]
    by_cases hm : a.markers.length = 0
    · simp only [Row.pays, hm, if_true, zero_add]
      have b := sum_shift hc (rs.flatMap Row.markers).length
      omega
    · simp only [Row.pays, if_neg hm, List.length_nil, zero_add]
      have b := sum_prefix (c :: cs)
        (show (rs.flatMap Row.markers).length + 1 ≤
            a.markers.length + (rs.flatMap Row.markers).length by omega)
      rw [List.take_succ_cons, List.sum_cons] at b
      omega

/-- At least this many ordinary occurrences have no marker in their slot. -/
theorem paid_length {caps : List ℕ} {rs : List (Row μ α)} {ms : List μ} {xs : List α}
    (hf : Fits caps ms xs rs) (ho : caps.Pairwise (· ≥ ·)) :
    gap caps ms.length xs.length ≤ (paid rs).length := by
  have h := slot_bound hf.1 ho
  rw [hf.2.1.length_eq, hf.2.2.length_eq] at h
  unfold gap
  omega

theorem sorting_lower {caps : List ℕ} {rs : List (Row μ α)} {ms : List μ} {xs : List α}
    {w : α → ℝ} (hf : Fits caps ms xs rs) (ho : caps.Pairwise (· ≥ ·))
    (hs : xs.Pairwise (fun x y => w x ≤ w y)) (hp : ∀ x ∈ xs, 1 ≤ w x) :
    mass w (xs.take (gap caps ms.length xs.length)) ≤ mass w (paid rs) :=
  mass_subperm ((paid_subperm rs).trans hf.2.2.subperm) hs hp (paid_length hf ho)

theorem Fits.prepend {caps : List ℕ} {rs : List (Row μ α)}
    {ms us : List μ} {xs ys : List α} {c : ℕ} {a : Row μ α}
    (hf : Fits caps us ys rs) (ha : a.size ≤ c)
    (hm : (a.markers ++ us).Perm ms) (hx : (a.items ++ ys).Perm xs) :
    Fits (c :: caps) ms xs (a :: rs) := by
  exact ⟨.cons ha hf.1, ((List.Perm.refl _).append hf.2.1).trans hm,
    ((List.Perm.refl _).append hf.2.2).trans hx⟩

theorem zero_caps {cs : List ℕ} (h : ∀ d ∈ cs, d = 0) : cs.sum = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.sum_cons, h c (by simp), zero_add]
    exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- A constructive allocation rule. When markers remain, assign one to the
current largest slot, plus any overflow that will not fit in the tail.
Use a suffix of the remaining ordinary list to fill that slot. -/
theorem allocate {caps : List ℕ} {ms : List μ} {xs : List α}
    (ho : caps.Pairwise (· ≥ ·)) (h : ms.length + xs.length ≤ caps.sum) :
    ∃ rs, Fits caps ms xs rs ∧ paid rs = xs.take (gap caps ms.length xs.length) := by
  induction caps generalizing ms xs with
  | nil =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], ⟨.nil, .refl _, .refl _⟩, by simp [paid]⟩
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp ho
    rw [List.sum_cons] at h
    cases ms with
    | nil =>
      let row : Row μ α := ⟨[], xs.take c⟩
      obtain ⟨rs, hf, hp⟩ := ih (ms := []) (xs := xs.drop c) hcs (by
        simp only [List.length_nil, List.length_drop] at h ⊢
        omega)
      refine ⟨row :: rs, hf.prepend ?_ (.refl _) ?_, ?_⟩
      · simp [row, Row.size]
      · change (xs.take c ++ xs.drop c).Perm xs
        rw [List.take_append_drop]
      · change xs.take c ++ paid rs = _
        have ez (ys : List α) (ds : List ℕ) : ys.take (gap ds 0 ys.length) = ys := by
          simp [gap]
        rw [List.length_nil, ez] at hp
        rw [hp, List.take_append_drop, List.length_nil, ez]
    | cons m ms =>
      rw [List.length_cons] at h
      have hpos : 0 < c := by
        apply Nat.pos_of_ne_zero
        intro hz
        have h0 := zero_caps (cs := cs) (fun d hd => by
          have hh := hc d hd
          rw [hz] at hh
          exact Nat.eq_zero_of_le_zero hh)
        rw [hz, h0] at h
        omega
      let a := ms.length + 1 - min ms.length cs.sum
      let l := xs.length - (c - a)
      let row : Row μ α := ⟨(m :: ms).take a, xs.drop l⟩
      have ha : 0 < a ∧ a ≤ c ∧ a ≤ ms.length + 1 := by unfold a; omega
      have ht : ((m :: ms).drop a).length + (xs.take l).length ≤ cs.sum := by
        simp only [List.length_drop, List.length_cons, List.length_take]
        unfold l a
        omega
      obtain ⟨rs, hf, hp⟩ := ih hcs ht
      have hr : Fits (c :: cs) (m :: ms) xs (row :: rs) := by
        refine hf.prepend ?_ ?_ ?_
        · simp only [row, Row.size, List.length_take, List.length_cons, List.length_drop]
          unfold l
          omega
        · change ((m :: ms).take a ++ (m :: ms).drop a).Perm _
          rw [List.take_append_drop]
        · change (xs.drop l ++ xs.take l).Perm _
          apply List.perm_append_comm.trans
          rw [List.take_append_drop]
      refine ⟨row :: rs, hr, ?_⟩
      have hm : row.markers.length ≠ 0 := by
        simp only [row, List.length_take, List.length_cons]
        omega
      have ep : paid (row :: rs) = paid rs := by
        change row.pays ++ paid rs = _
        simp [Row.pays, hm]
      have low := paid_length hr (List.pairwise_cons.mpr ⟨hc, hcs⟩)
      rw [ep, hp, List.length_take, List.length_take] at low
      have hle : gap (c :: cs) (m :: ms).length xs.length ≤ l :=
        low.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [ep, hp, List.take_take]
      by_cases hl : l = 0
      · rw [hl] at hle
        rw [Nat.eq_zero_of_le_zero hle, hl]
        simp
      · have he : ((m :: ms).drop a).length = ms.length ∧ a = 1 := by
          rw [List.length_drop, List.length_cons]
          unfold l a at hl
          unfold a
          omega
        have eq : gap cs ((m :: ms).drop a).length (xs.take l).length =
            gap (c :: cs) (m :: ms).length xs.length := by
          have hlt : l ≤ xs.length := Nat.sub_le _ _
          rw [he.1, gap, gap, List.length_cons, List.take_succ_cons, List.sum_cons,
            List.length_take, min_eq_left hlt]
          unfold l at hl ⊢
          omega
        rw [eq, min_eq_left hle]

/-- At saturation every feasible allocation already realizes the exact degrees. -/
theorem exact_degrees {caps : List ℕ} {rs : List (Row μ α)}
    (hf : List.Forall₂ (fun c a => a.size ≤ c) caps rs)
    (hs : (rs.flatMap Row.markers).length + (rs.flatMap Row.items).length = caps.sum) :
    rs.map Row.size = caps := by
  have bd : ∀ {cs : List ℕ} {ts : List (Row μ α)},
      List.Forall₂ (fun c a => a.size ≤ c) cs ts →
      (ts.flatMap Row.markers).length + (ts.flatMap Row.items).length ≤ cs.sum := by
    intro cs ts ht
    induction ht with
    | nil => simp
    | cons a _ ih =>
      simp only [List.flatMap_cons, List.length_append, List.sum_cons]
      unfold Row.size at a
      omega
  induction hf with
  | nil => rfl
  | cons ha ht ih =>
    simp only [List.flatMap_cons, List.length_append, List.sum_cons] at hs
    have h := bd ht
    unfold Row.size at ha
    rw [List.map_cons, ih (by omega)]
    congr 1
    unfold Row.size
    omega

theorem cost_eq (w : α → ℝ) (rs : List (Row μ α)) :
    mass (fun a : Row μ α => mass w a.pays) rs = mass w (paid rs) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [mass_cons, ih]
    exact (mass_append w a.pays (paid rs)).symm

/-- The allocation price is a product over slots. The minimum is attained. -/
theorem allocation_minimum {caps : List ℕ} {ms : List μ} {xs : List α} {w : α → ℝ}
    (ho : caps.Pairwise (· ≥ ·)) (h : ms.length + xs.length ≤ caps.sum)
    (hs : xs.Pairwise (fun x y => w x ≤ w y)) (hp : ∀ x ∈ xs, 1 ≤ w x) :
    IsLeast {t : ℝ | ∃ rs, Fits caps ms xs rs ∧
      t = mass (fun a : Row μ α => mass w a.pays) rs}
      (mass w (xs.take (gap caps ms.length xs.length))) := by
  constructor
  · obtain ⟨rs, hf, he⟩ := allocate ho h
    exact ⟨rs, hf, by rw [cost_eq, he]⟩
  · rintro t ⟨rs, hf, rfl⟩
    rw [cost_eq]
    exact sorting_lower hf ho hs hp

end Ordinary
