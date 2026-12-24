import CQC.CoverPlane

/-! A finite cover by closed rectangles, with one monotone test at the
right end of each horizontal strip. Natural coordinates are in units of
10^(-8). The open lower boundaries are covered by the preceding strips. -/
namespace CQC.Cover.Geometry
open CQC.Cover.Plane

structure Tile where
  left : Nat
  right : Nat
  low : Nat
  high : Nat

structure Slice where
  low : Nat
  high : Nat
  edge : Nat
  tiles : List Tile

def span (l h e : Nat) : Nat → List Tile → Bool
  | first, [] => decide (e ≤ first)
  | first, r :: rs =>
    decide (r.left ≤ first) && decide (r.low ≤ l) && decide (h ≤ r.high) &&
      span l h e r.right rs

def check (stop : Nat) : Nat → List Slice → Bool
  | first, [] => decide (stop ≤ first)
  | first, s :: ss =>
    decide (s.low ≤ first) && span s.low s.high s.edge 0 s.tiles &&
      check stop s.high ss

noncomputable section
def coord (n : Nat) : ℝ := (n : ℝ) / 100000000

def Holds (P : ℝ → ℝ → Prop) (r : Tile) : Prop :=
  ∀ x z : ℝ, coord r.left ≤ x → x ≤ coord r.right →
    coord r.low ≤ z → z ≤ coord r.high → P x z

def positive (x z : ℝ) : Prop :=
  0 < signIntegral (x^2) (z^2) (x^2+z^2+x*z)

def Right (s : Slice) : Prop :=
  s.high ≤ s.edge ∨
  1 ≤ (coord s.edge)^2 + (coord s.low)^2 ∨ positive (coord s.edge) (coord s.low)

def Inputs (P : ℝ → ℝ → Prop) (s : Slice) : Prop :=
  (∀ r ∈ s.tiles, Holds P r) ∧ Right s

theorem coord_mono {i j : Nat} (h : i ≤ j) : coord i ≤ coord j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem coord_nonnegative (n : Nat) : 0 ≤ coord n := by unfold coord; positivity

theorem span_sound {P : ℝ → ℝ → Prop} {l h e : Nat} (rows : List Tile)
    (input : ∀ r ∈ rows, Holds P r) {first : Nat}
    (ok : span l h e first rows = true) {x z : ℝ}
    (hx : coord first < x) (he : x ≤ coord e)
    (hl : coord l ≤ z) (hh : z ≤ coord h) : P x z := by
  induction rows generalizing first with
  | nil =>
    simp only [span, decide_eq_true_eq] at ok
    exact False.elim ((not_le.mpr hx) (he.trans (coord_mono ok)))
  | cons r rs ih =>
    simp only [span, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hr,ha⟩,hb⟩,rest⟩ := ok
    rcases le_or_gt x (coord r.right) with h1|h1
    · exact input r List.mem_cons_self _ _ ((coord_mono hr).trans hx.le) h1
        ((coord_mono ha).trans hl) (hh.trans (coord_mono hb))
    · exact ih (fun u hu => input u (List.mem_cons_of_mem _ hu)) rest h1

theorem slice_sound {P : ℝ → ℝ → Prop}
    (plane : ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → positive x z → P x z)
    {s : Slice} (input : Inputs P s)
    (ok : span s.low s.high s.edge 0 s.tiles = true)
    {x z : ℝ} (hx : 0 < x) (hz : x ≤ z) (hd : x^2 + z^2 < 1)
    (hl : coord s.low ≤ z) (hh : z ≤ coord s.high) : P x z := by
  rcases le_or_gt x (coord s.edge) with he|he
  · have h0 : coord 0 < x := by simpa [coord] using hx
    exact span_sound s.tiles input.1 ok h0 he hl hh
  have ha := coord_nonnegative s.edge
  have hb := coord_nonnegative s.low
  rcases input.2 with d|d|d
  · exact False.elim ((not_le.mpr he) (hz.trans (hh.trans (coord_mono d))))
  · have h1 : (coord s.edge)^2 ≤ x^2 := by nlinarith
    have h2 : (coord s.low)^2 ≤ z^2 := by nlinarith
    linarith
  · exact plane x z hx hz hd (supporting_region ha hb he.le hl hd d)

theorem check_sound {P : ℝ → ℝ → Prop}
    (plane : ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → positive x z → P x z)
    (ss : List Slice) (input : ∀ s ∈ ss, Inputs P s) {first stop : Nat}
    (ok : check stop first ss = true)
    {x z : ℝ} (hx : 0 < x) (hz : x ≤ z) (hd : x^2 + z^2 < 1)
    (hl : coord first < z) (hh : z ≤ coord stop) : P x z := by
  induction ss generalizing first with
  | nil =>
    simp only [check, decide_eq_true_eq] at ok
    exact False.elim ((not_le.mpr hl) (hh.trans (coord_mono ok)))
  | cons s ss ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hs,sp⟩,rest⟩ := ok
    rcases le_or_gt z (coord s.high) with h1|h1
    · exact slice_sound plane (input s List.mem_cons_self) sp hx hz hd
        ((coord_mono hs).trans hl.le) h1
    · exact ih (fun u hu => input u (List.mem_cons_of_mem _ hu)) rest h1

/-- The analytic end estimates and the comparison hypotheses are explicit.
This proves the case division for the sign on the entire ordered open disk. -/
theorem all_means {P : ℝ → ℝ → Prop} (ss : List Slice)
    (input : ∀ s ∈ ss, Inputs P s)
    (ok : check 99950000 20000000 ss = true)
    (plane : ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → positive x z → P x z)
    (axis : ∀ z : ℝ, 0 ≤ z → z < 1 → P 0 z)
    (small : ∀ x z : ℝ, 0 < x → x ≤ z → z ≤ 1/5 → P x z)
    (large : ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → 1999/2000 ≤ z → P x z)
    {x z : ℝ} (hx : 0 ≤ x) (hz : x ≤ z) (hd : x^2+z^2 < 1) : P x z := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    exact axis z (hx.trans hz) (by nlinarith)
  rcases le_or_gt z (1/5) with a|a
  · exact small x z h hz a
  rcases le_or_gt (1999/2000) z with b|b
  · exact large x z h hz hd b
  apply check_sound plane ss input ok h hz hd
  · norm_num [coord]
    linarith
  · norm_num [coord]
    linarith

end
end CQC.Cover.Geometry
