import Cloning.Cubic
import Mathlib.Tactic.LinearCombination

/-! Arithmetic for the parity strategy and the exceptional translation table.
All finite computations below use kernel reduction. -/
namespace Cloning.Clifford

def word (x y z : Nat) : Nat := 4*x+2*y+z

def enc (y h e : Nat) : Nat :=
  word ((y+h)%2) ((y+e)%2) ((y+h+e)%2)

def addr (row r : Nat) : Nat :=
  let f := row / 16
  let h := row / 8 % 2
  let k := row / 4 % 2
  let a := row / 2 % 2
  let b := row % 2
  let i := r / 2
  let j := r % 2
  let pack := fun u v => 64*r + 8*u + v
  match f with
  | 0 => pack (word i j a) (word h k b)
  | 1 => pack (word i k a) (word h j b)
  | 2 => pack (enc j h a) (enc i k b)
  | _ => pack (word h k a) (word i j b)

def classes : List (List Nat) :=
  [[0,5,10,15,48,53,58,63], [16,21,26,31], [32,41], [33,40], [38,47]]

def expected (i : Nat) : List Nat :=
  if [0,5,10,15,48,53,58,63].contains i then [5,2,1,1,0]
  else if [16,21,26,31].contains i then [4,4,1,0,1]
  else if [32,41].contains i then [4,2,4,0,0]
  else if [33,40].contains i then [4,0,0,4,0]
  else if [38,47].contains i then [0,2,0,0,4]
  else [0,0,0,0,0]

def count (i r : Nat) (c : List Nat) : Nat :=
  (c.filter fun j => addr i r == addr j r).length

def row (i : Nat) (c : List Nat) : Nat :=
  count i 0 c + count i 1 c + count i 2 c + count i 3 c

def physical : Bool :=
  (List.range 64).all fun i =>
    classes.map (row i) == expected i &&
      (List.range 4).all fun r => addr i r / 64 == r

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
theorem parityRows : physical = true ∧
    ((List.range 8).map (fun i => enc (i/4) (i/2%2) (i%2))).Nodup := by
  decide +kernel

def label (i : Nat) : Nat :=
  let a := i / 4
  let b := i % 4
  if i == 0 then 0 else if a*b == 0 then 1 else if a == b then 2 else 3

def step (i j : Nat) : Nat :=
  let a := i / 4
  let b := i % 4
  let c := j / 4
  let d := j % 4
  (if i+j == 0 then 4 else 0) + (if a+c == 0 then 1 else 0) +
    (if b+d == 0 then 1 else 0) + (if (a ^^^ c) == (b ^^^ d) then 1 else 0)

def exceptionalRow (i k : Nat) : Nat :=
  (((List.range 16).filter fun j => label j == k).map (step i)).sum

def exceptional : Bool :=
  (List.range 16).all fun i =>
    (List.range 4).map (exceptionalRow i) == match label i with
    | 0 => [7,6,3,0]
    | 1 => [1,5,0,2]
    | 2 => [1,0,3,0]
    | _ => [0,2,0,2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem exceptionalRows : exceptional = true := by decide +kernel

noncomputable section

def quartic (t : ℝ) := t^4 - 17*t^3 + 88*t^2 - 156*t + 72

theorem normal (t : ℝ) :
    quartic t = (t-9)^4 + 19*(t-9)^3 + 115*(t-9)^2 + 213*(t-9) - 36 := by
  unfold quartic
  ring

theorem increasing {u v : ℝ} (hu : 9 ≤ u) (hv : u < v) : quartic u < quartic v := by
  have h : 0 ≤ u-9 := sub_nonneg.mpr hu
  have j : u-9 ≤ v-9 := sub_le_sub_right hv.le 9
  rw [normal u, normal v]
  linarith only [hv, pow_le_pow_left₀ h j 4, pow_le_pow_left₀ h j 3,
    pow_le_pow_left₀ h j 2]

theorem topRoot : ∃ t : ℝ, quartic t = 0 ∧ 1831/200 < t ∧ t < 915561/100000 ∧
    ∀ z : ℝ, quartic z = 0 → z ≤ t := by
  have hc : Continuous quartic :=
    ((((continuous_id.pow 4).sub
      (continuous_const.mul (continuous_id.pow 3))).add
      (continuous_const.mul (continuous_id.pow 2))).sub
      (continuous_const.mul continuous_id)).add continuous_const
  have hl : quartic (1831/200) < 0 := by norm_num [quartic]
  have hr : 0 < quartic (915561/100000) := by norm_num [quartic]
  obtain ⟨t, ⟨ht,hv⟩, hz⟩ :=
    intermediate_value_Icc (show (1831:ℝ)/200 ≤ 915561/100000 by norm_num)
      hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hl.le,hr.le⟩)
  refine ⟨t,hz,lt_of_le_of_ne ht ?_,lt_of_le_of_ne hv ?_,?_⟩
  · intro he
    rw [he,hz] at hl
    exact lt_irrefl _ hl
  · intro he
    rw [← he,hz] at hr
    exact lt_irrefl _ hr
  · intro z h
    by_contra! hi
    have hq := increasing (show 9 ≤ t by linarith only [ht]) hi
    linarith only [hq,h,hz]

/-- Exact eigenvector on the five physical classes. -/
theorem parityVector (t : ℝ) (lo : 9 < t) (h : quartic t = 0) :
    ∃ a b c d e : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      5*a+2*b+c+d = t*a ∧ 4*a+4*b+c+e = t*b ∧
      4*a+2*b+4*c = t*c ∧ 4*a+4*d = t*d ∧ 2*b+4*e = t*e := by
  let z := t-4
  have h1 : 0 < z := by dsimp [z]; linarith
  have h2 : 0 < z^2-4 := by dsimp [z]; nlinarith
  refine ⟨z*(z^2-4), 4*z*(z+1), 4*(z^2-4)+8*(z+1), 4*(z^2-4),
    8*(z+1), by positivity, by positivity, by positivity, by positivity,
    by positivity, ?_, ?_, ?_, ?_, ?_⟩
  all_goals unfold quartic at h
  all_goals dsimp [z]
  all_goals linarith only [h]

/-- Exact positive Perron vector for the lifted four-class comparison. -/
theorem exceptionalVector (t : ℝ) (lo : 9 < t) (h : quartic t = 0) :
    ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      7*a+6*b+3*c = t*a ∧ a+5*b+2*d = t*b ∧ a+3*c = t*c ∧
      2*b+2*d = t*d := by
  have ha : 0 < t-3 := by linarith
  have hb : 0 < t-2 := by linarith
  have hc : 0 < (t-5)*(t-2)-4 := by nlinarith
  refine ⟨(t-3)*((t-5)*(t-2)-4), (t-2)*(t-3), (t-5)*(t-2)-4, 2*(t-3),
    by positivity, by positivity, hc, by positivity, ?_, ?_, ?_, ?_⟩
  all_goals unfold quartic at h
  all_goals linarith only [h]

end
end Cloning.Clifford
