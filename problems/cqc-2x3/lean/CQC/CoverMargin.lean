import CQC.CoverCorners

/-! Independent lower bounds at the corners moved into the verified
rectangles. A displacement is represented by an integer in units of
10^(-11). The two endpoints are each reduced by twice that displacement.
The rational square root and all logarithm choices are checked again. -/
namespace CQC.Cover.Margin
open CQC.Cover.Geometry CQC.Cover.Log CQC.Cover.Numerics CQC.Cover.Corner

def margin (x z : ℝ) : Prop :=
  1/200 < x ∧ x < z ∧ ∃ t r : ℝ, 0 < t ∧ t ≤ 1/100000000 ∧
  let a := x - 2*t
  let b := z - 2*t
  let s := a^2+b^2
  0 < a ∧ a < b ∧ s < 1 ∧ positive a b ∧
    0 < r ∧ r^2 ≤ s ∧ 0 < atanh r ∧
    2/100000000000000 ≤ t*((1-r/atanh r)/s-1/2)

theorem price {r e l s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hl : 0 ≤ l) (hu : l ≤ e)
    (h : r + s*(1/2 + (2/100000000000000)/t)*l < l) :
    0 < e ∧ 2/100000000000000 ≤ t*((1-r/e)/s-1/2) := by
  have k : 0 < s*(1/2 + (2/100000000000000)/t) := by positivity
  have hv : 0 < l := lt_of_le_of_lt (by positivity) h
  have lo : r/l < 1 - s*(1/2 + (2/100000000000000)/t) := by
    apply (div_lt_iff₀ hv).mpr
    linarith
  have hi := div_le_div_of_nonneg_left hr.le hv hu
  refine ⟨hv.trans_le hu, ?_⟩
  rw [← div_le_iff₀' ht, le_sub_iff_add_le, le_div_iff₀ hs]
  linarith

def fixed (n : Nat) : Fr := ⟨n,100000000000,by decide⟩

def rate (n : Nat) (h : 0 < n) : Fr :=
  ⟨250*n+1,500*n, Nat.mul_pos (by decide) h⟩

def reserveTest (a b r : Fr) (k m : Nat) : Bool :=
  if h : 0 < m then
    let s := (a.prod a).plus (b.prod b)
    let q := low r k
    decide (r.n < r.d) && decide (shift r k ≤ r.d+r.n) &&
      (r.plus ((s.prod (rate m h)).prod q)).less q
  else false

theorem reserve_sound {a b r : Fr} {k m : Nat} (ok : reserveTest a b r k m = true)
    (ha : 0 < a.val) (hr : 0 < r.val) :
    0 < atanh r.val ∧ 2/100000000000000 ≤
      ((m:ℝ)/100000000000)*((1-r.val/atanh r.val)/(a.val^2+b.val^2)-1/2) := by
  unfold reserveTest at ok
  split at ok
  next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    have e := Fr.less_val ok.2
    have hm : 0 < (m:ℝ) := by exact_mod_cast h
    have d : (rate m h).val = 1/2 + (2/100000000000000)/((m:ℝ)/100000000000) := by
      simp only [rate, Fr.val]
      push_cast
      field_simp
      ring
    rw [Fr.plus_val, Fr.prod_val, Fr.prod_val, Fr.plus_val, Fr.prod_val, Fr.prod_val, d] at e
    simp only [← sq] at e
    exact price hr (by positivity) (by positivity) (low r k).nonnegative
      (log_bounds ok.1.1 ok.1.2).1 e
  next => contradiction

def atPoint (x z m : Nat) (c : Hint) : Bool :=
  decide (0 < x) && decide (x < z) &&
  decide (x^2+z^2 < 100000000000^2) &&
  decide (0 < c.root) &&
  decide (c.root^2 ≤ (x^2+z^2)*10000000^2) &&
  checkLog (fixed x) (fixed z) (radius c) (fixed (z-x)) c &&
  reserveTest (fixed x) (fixed z) (radius c) c.kr m

theorem point_sound {x z m : Nat} {c : Hint} (ok : atPoint x z m c = true) :
    let a := (fixed x).val
    let b := (fixed z).val
    let r := (radius c).val
    let s := a^2+b^2
    0 < a ∧ a < b ∧ s < 1 ∧ positive a b ∧ 0 < r ∧ r^2 ≤ s ∧
      0 < atanh r ∧ 2/100000000000000 ≤ ((m:ℝ)/100000000000)*((1-r/atanh r)/s-1/2) := by
  simp only [atPoint,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hx,hz⟩,hd⟩,hr⟩,hs⟩,hc⟩,he⟩ := ok
  have ax : 0 < (fixed x).val := by unfold fixed Fr.val; dsimp; positivity
  have az : (fixed x).val < (fixed z).val := by
    unfold fixed Fr.val
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hz) (by dsimp; positivity)
  have ar : 0 < (radius c).val := by unfold radius Fr.val; dsimp; positivity
  have d : (fixed x).val^2+(fixed z).val^2 < 1 := by
    have l : (x:ℝ)^2+(z:ℝ)^2 < (100000000000:ℝ)^2 := by exact_mod_cast hd
    norm_num [fixed,Fr.val]
    linarith only [l]
  have e : (radius c).val^2 ≤ (fixed x).val^2+(fixed z).val^2 := by
    have l : (c.root:ℝ)^2 ≤ ((x:ℝ)^2+(z:ℝ)^2)*(10000000:ℝ)^2 := by exact_mod_cast hs
    norm_num [radius,fixed,Fr.val]
    linarith only [l]
  have f := checkLog_sound hc (by
    simp only [fixed,Fr.val,Nat.cast_sub hz.le]
    ring)
  exact ⟨ax, az, d, integral_sign ax az ar d e f, ar, e, reserve_sound he ax ar⟩

structure Step where
  size : Nat
  data : Hint

def test (x z : Nat) (c : Step) : Bool :=
  decide (500000 < x) && decide (x < z) && decide (0 < c.size) &&
  decide (c.size ≤ 1000) &&
  atPoint (1000*x-2*c.size) (1000*z-2*c.size) c.size c.data

theorem sound {x z : Nat} {c : Step} (ok : test x z c = true) :
    margin (coord x) (coord z) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hx,hz⟩,h0⟩,h1⟩,hi⟩ := ok
  have e (n : Nat) (h : 500000 < n) :
      (fixed (1000*n-2*c.size)).val = coord n - 2*((c.size:ℝ)/100000000000) := by
    have l : 2*c.size ≤ 1000*n := by omega
    simp only [fixed, Fr.val, coord, Nat.cast_sub l]
    push_cast
    ring
  refine ⟨?_, ?_, (c.size:ℝ)/100000000000, (radius c.data).val, by positivity, ?_, ?_⟩
  · have l : (500000:ℝ) < x := by exact_mod_cast hx
    unfold coord
    linarith only [l]
  · exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hz) (by norm_num)
  · have l : (c.size:ℝ) ≤ 1000 := by exact_mod_cast h1
    linarith only [l]
  · have l := point_sound hi
    dsimp only at l
    rw [e x hx, e z (hx.trans hz)] at l
    exact l

def certify : List Slice → List Step → Bool
  | [] => fun hs => hs.isEmpty
  | s::ss => fun hs =>
    if s.high ≤ s.edge then certify ss hs else
      (!hs.isEmpty && test s.edge s.low (hs.headD ⟨0,⟨0,0,0,0⟩⟩)) && certify ss hs.tail

theorem certify_sound (ss : List Slice) (cs : List Step) (ok : certify ss cs = true) :
    ∀ s ∈ ss, s.high ≤ s.edge ∨ margin (coord s.edge) (coord s.low) := by
  induction ss generalizing cs with
  | nil => simp
  | cons s ss ih =>
    by_cases h : s.high ≤ s.edge
    · simp only [certify, if_pos h] at ok
      intro r hr
      rcases List.mem_cons.mp hr with e | e
      · subst r; exact Or.inl h
      · exact ih cs ok r e
    · simp only [certify, if_neg h, Bool.and_eq_true] at ok
      intro r hr
      rcases List.mem_cons.mp hr with e | e
      · subst r; exact Or.inr (sound ok.1.2)
      · exact ih cs.tail ok.2 r e

end CQC.Cover.Margin
