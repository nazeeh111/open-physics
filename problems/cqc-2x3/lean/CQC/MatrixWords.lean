import Std

/-! Compact input data for the two matrix tests. A control row uses
one hexadecimal digit per coordinate, least significant digit first.
These definitions attach no mathematical validity to an input. -/
namespace CQC.Cover.Boxes.Enclose.Words

inductive Tree where
  | leaf (low high : Nat)
  | first (left right : Tree)
  | second (bottom top : Tree)

structure Input where
  nx : Nat
  nz : Nat
  nw : Nat
  nr : Nat
  tree : Tree

def count : Tree → Nat
  | .leaf _ _ => 1
  | .first l r | .second l r => count l + count r

def digit (w i : Nat) := (w >>> (4*i)) &&& 15

def keys (n w : Nat) (i j : Fin 3) : List (Fin n) :=
  (List.range n).filterMap fun k =>
    let value := digit w ((3*i.val + j.val)*n + k)
    if h : value < n then some ⟨value,h⟩ else none

theorem length_le (n w : Nat) (i j : Fin 3) :
    (keys n w i j).length ≤ n := by
  unfold keys
  apply Nat.le_trans (List.length_filterMap_le _ _)
  simp

end CQC.Cover.Boxes.Enclose.Words
