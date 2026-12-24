import CQC.CoverNumerics

/-! Each corner is checked by natural number arithmetic and exact reduction.
The suggested lower square root and binary logarithm shifts are untrusted. -/
namespace CQC.Cover.Corner
open CQC.Cover.Numerics CQC.Cover.Geometry CQC.Cover.Log

structure Hint where
  root : Nat
  kx : Nat
  kz : Nat
  kr : Nat

def checkLog (x z r d : Fr) (c : Hint) : Bool :=
  if h : z.n < z.d then
    decide (x.n < x.d) && decide (r.n < r.d) &&
    decide (shift x c.kx ≤ x.d+x.n) && decide (shift z c.kz ≤ z.d+z.n) &&
    decide (shift r c.kr ≤ r.d+r.n) &&
    (r.prod (high z c.kz h)).less
       ((d.prod (low r c.kr)).plus (r.prod (low x c.kx)))
  else false

theorem checkLog_sound {x z r d : Fr} {c : Hint} (ok : checkLog x z r d c = true)
    (h : d.val = z.val - x.val) :
    (z.val-x.val)*atanh r.val + r.val*atanh x.val > r.val*atanh z.val := by
  unfold checkLog at ok
  split at ok
  next hz =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨hx,hr⟩, ax⟩,az⟩,ar⟩,lt⟩ := ok
    have l := Fr.less_val lt
    rw [Fr.prod_val,Fr.plus_val,Fr.prod_val,Fr.prod_val] at l
    rw [← h]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (log_bounds hz az).2 r.nonnegative)
      (lt_of_lt_of_le l (add_le_add
        (mul_le_mul_of_nonneg_left (log_bounds hr ar).1 d.nonnegative)
        (mul_le_mul_of_nonneg_left (log_bounds hx ax).1 r.nonnegative)))
  next => contradiction

def point (x : Nat) : Fr := ⟨x,100000000,by decide⟩
def radius (c : Hint) : Fr := ⟨c.root,1000000000000000000,by decide⟩

def cert (x z : Nat) (c : Hint) : Bool :=
  decide (0 < x) && decide (x < z) &&
  decide (x^2+z^2 < 100000000^2) &&
  decide (0 < c.root) &&
  decide (c.root^2 ≤ (x^2+z^2)*10000000000^2) &&
  checkLog (point x) (point z) (radius c) (point (z-x)) c

theorem cert_sound {x z : Nat} {c : Hint} (ok : cert x z c = true) :
    positive (coord x) (coord z) := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hx,hz⟩,hd⟩,hr⟩,lr⟩,check⟩ := ok
  have hs := checkLog_sound check (by
    simp only [point,Fr.val,Nat.cast_sub hz.le]
    ring)
  have d : (x:ℝ)^2 + (z:ℝ)^2 < (100000000:ℝ)^2 := by exact_mod_cast hd
  have l : (c.root:ℝ)^2 ≤ ((x:ℝ)^2+(z:ℝ)^2)*(10000000000:ℝ)^2 := by
    exact_mod_cast lr
  have e : (x:ℝ) < z := by exact_mod_cast hz
  have a : (point x).val = coord x := by norm_num [point,Fr.val,coord]
  have b : (point z).val = coord z := by norm_num [point,Fr.val,coord]
  rw [a,b] at hs
  apply integral_sign _ _ _ _ _ hs
  · unfold coord; positivity
  · unfold coord; exact div_lt_div_of_pos_right e (by norm_num)
  · unfold radius Fr.val; dsimp; positivity
  · unfold coord
    linarith only [d]
  · norm_num [coord,Fr.val,radius]
    linarith only [l]

def corners : List Slice → List Hint → Bool
  | [] => fun hs => hs.isEmpty
  | s::ss => fun hs =>
    if s.high ≤ s.edge then corners ss hs else
      (!hs.isEmpty && cert s.edge s.low (hs.headD ⟨0,0,0,0⟩)) && corners ss hs.tail

theorem corners_sound (ss : List Slice) (cs : List Hint) (ok : corners ss cs = true) :
    ∀ s ∈ ss, Right s := by
  induction ss generalizing cs with
  | nil => simp
  | cons s ss ih =>
    by_cases h : s.high ≤ s.edge
    · simp only [corners, if_pos h] at ok
      intro r hr
      rcases List.mem_cons.mp hr with e | e
      · subst r; exact Or.inl h
      · exact ih cs ok r e
    · simp only [corners, if_neg h, Bool.and_eq_true] at ok
      intro r hr
      rcases List.mem_cons.mp hr with e | e
      · subst r; exact Or.inr (Or.inr (cert_sound ok.1.2))
      · exact ih cs.tail ok.2 r e

end CQC.Cover.Corner
