/-!
Finite certificate for the two-copy Bell-contraction rows. The three classes
are those of Ronak Patel. We change the permutation on the unused suffix zero,
so its single-Bell overlap becomes a projection. Only natural numbers and
kernel reduction are used.
-/
namespace Cloning.Permutation

/-- Pull back an output address to the input of the first mixed gate. -/
def pull : Nat → Nat
  | 0 => 7
  | 3 => 4
  | 4 => 0
  | 7 => 3
  | k => k

def flipWires (k : Nat) := (k / 2 % 2) * 4 + (k / 4 % 2) * 2 + k % 2

def other (k : Nat) := flipWires (pull (flipWires k))

/-- Twice the single-Bell overlap, in residual coordinates. -/
def overlap (g : Nat → Nat) (i j : Nat) : Nat :=
  (if g j = i then 1 else 0) + (if g (4+j) = 4+i then 1 else 0)

def projected (g : Nat → Nat) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j =>
    overlap g i j == if i == j && (i == 1 || i == 2) then 2 else 0

theorem orthogonal :
    (List.range 8).map pull = [7,1,2,4,0,5,6,3] ∧
    (List.range 8).map other = [7,1,0,3,4,2,6,5] ∧
    ((List.range 8).map pull).Nodup ∧ ((List.range 8).map other).Nodup := by
  decide +kernel

theorem coincidence : projected pull = true ∧ projected (flipWires ∘ other ∘ flipWires) = true := by
  decide +kernel

/-- Encode the address using challenge, residual data and Bell label.
The referee holds the two high bits. The two local addresses include
one final memory bit each. -/
def point (row r : Nat) : Nat :=
  let x := row / 16
  let u := row / 8 % 2
  let v := row / 4 % 2
  let i := r / 2
  let j := r % 2
  let ea := row / 2 % 2
  let eb := row % 2
  let cell := fun s t a => 4*s + 2*t + a
  let encode := fun a b => 64*r + 8*a + b
  match x with
  | 0 => encode (cell i j ea) (cell u v eb)
  | 1 => encode (pull (cell i v ea)) (other (cell u j eb))
  | 2 => encode (other (cell u j ea)) (pull (cell i v eb))
  | _ => encode (cell u v ea) (cell i j eb)

def first : List Nat := [31,47]
def second : List Nat := [3,12,51,60]
def third : List Nat := [19,28,35,44]

def multiplicity (c : List Nat) (i r : Nat) : Nat :=
  (c.filter fun j => point i r == point j r).length

def rowSum (i : Nat) (c : List Nat) : Nat :=
  multiplicity c i 0 + multiplicity c i 1 + multiplicity c i 2 + multiplicity c i 3

def target (i : Nat) : List Nat :=
  if first.contains i then [4,0,2]
  else if second.contains i then [0,5,4]
  else if third.contains i then [1,4,5]
  else [0,0,0]

def checkRows : Bool :=
  (List.range 64).all fun i => [first,second,third].map (rowSum i) == target i

/-- Every scaled insertion row uses four different addresses. -/
def labels : Bool :=
  (List.range 64).all fun i => (List.range 4).all fun r =>
    point i r / 64 == r

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem rowCertificate : checkRows = true ∧ labels = true := by
  decide +kernel

end Cloning.Permutation
