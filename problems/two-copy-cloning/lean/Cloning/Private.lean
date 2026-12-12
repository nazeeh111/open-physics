import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reduced-dimension resolvent majorants and permutation witness. -/
namespace Cloning.Private

def smallGate (i : Nat) : Nat := if i % 2 = 1 then 2 - i/2*2 + 1 else i
def swap (i : Nat) : Nat := 2*(i%2) + i/2
def otherGate (i : Nat) : Nat := swap (smallGate (swap i))

theorem gates :
    (List.range 4).map smallGate = [0,3,2,1] ∧
    (List.range 4).map otherGate = [0,1,3,2] := by decide +kernel

def single (i j : Nat) : Nat :=
  (if smallGate j = i then 1 else 0) + (if smallGate (2+j) = 2+i then 1 else 0)

theorem overlap : [single 0 0,single 0 1,single 1 0,single 1 1] = [2,0,0,0] := by decide +kernel

def point (k r : Nat) :=
  let u := k/2%2
  let v := k%2
  let p := 2*(r/2)+v
  let q := 2*u+r%2
  let a := k%4
  let pair := match k/4 with
    | 0 => 4*r+a
    | 1 => 4*smallGate p+otherGate q
    | 2 => 4*otherGate q+smallGate p
    | _ => 4*a+r
  16*r+pair

def classes := [[0,12],[4,8],[7,11]]
def row (k : Nat) :=
  classes.map fun c =>
    (c.map fun j => ((List.range 4).filter fun r => point k r == point j r).length).sum

def expected (k : Nat) :=
  if k = 0 ∨ k = 12 then [5,4,0]
  else if k = 4 ∨ k = 8 then [4,5,1]
  else if k = 7 ∨ k = 11 then [0,1,5]
  else [0,0,0]

set_option maxRecDepth 10000 in
theorem classSums : ((List.range 16).all fun k =>
    row k == expected k && (List.range 4).all fun r => point k r / 16 == r) = true := by
  decide +kernel

theorem eigen (u : ℝ) (hu : u^2 = 17) :
    5*4+4*u = (5+u)*4 ∧ 4*4 + 5*u + 1 = (5+u)*u ∧ u+5 = (5+u)*1 := by
  exact ⟨by ring, by linarith, by ring⟩

theorem majorants (t x : ℝ) (ht : 4 < t) (hl : -2 ≤ x) (hr : x ≤ 2) :
    1/(t-x) ≤ ((t-2)*(t+x)+x^2)/(t^2*(t-2)) ∧
    1/(t-x) ≤ (t+x)/(t^2-4) := by
  have hx : 0 < t-x := by linarith
  have ht2 : 0 < t^2-4 := by nlinarith
  have hd : 0 < t^2*(t-2) := mul_pos (by nlinarith) (by linarith)
  constructor
  · apply (div_le_div_iff₀ hx hd).mpr
    linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hr)]
  · apply (div_le_div_iff₀ hx ht2).mpr
    linarith only [mul_nonneg (show 0 ≤ x+2 by linarith) (sub_nonneg.mpr hr)]

theorem noMemoryScalar (t : ℝ) (h : t * (t-2) = 16) :
    1 + 16 * ((t-1)/(t*(t-2))) = t := by
  rw [h]
  ring

theorem oneSided :
    let t := (3243:ℝ)/625
    1 + 8*((t-1)/(t*(t-2)) + (t+1)/(t^2-4)) < t ∧ (t+4)/16 = 5743/10000 := by
  norm_num

end Cloning.Private
