import CQC.DiskMemo

/-! Read compact subdivisions. The file format has no mathematical
authority. Soundness of the value returned by the test is independent
of how a tree was obtained. -/
namespace CQC.Cover.Boxes.Recorded.Sweep.Input
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic CQC.Cover.Vertical.Horizontal

abbrev Rows := List (List String)

def decimal (s : List Char) : Option Nat := do
  guard (!s.isEmpty)
  s.foldlM (fun a c => do
    guard (48 ≤ c.toNat ∧ c.toNat ≤ 57)
    return a * 10 + (c.toNat - 48)) 0

def signed (s : String) : Option Int :=
  match s.toList with
  | '-' :: rest => (decimal rest).map (fun n => -(n : Int))
  | chars => (decimal chars).map Int.ofNat

def split (s : String) (sep : Char) : List String :=
  let (out,last) := s.toList.foldl (fun (out,cur) c =>
    if c = sep then (String.mk cur.reverse :: out, [])
    else (out,c :: cur)) (([] : List String), ([] : List Char))
  (if last.isEmpty then out else String.mk last.reverse :: out).reverse

def order (s : String) : Option ℕ := do
  let n ← decimal s.toList
  guard (n ≤ 6000)
  return n

def mode (d : Strip) : List String → Option Probe
  | ["S",m] => do return .far d (.direct (.schur (← signed m)))
  | ["H"] => some (.far d (.direct .length))
  | ["R"] => some (.far d (.direct .right))
  | ["L"] => some (.far d (.direct .left))
  | ["K"] => some (.far d (.direct .constant))
  | ["C"] => some (.far d .cancel)
  | ["Z"] => some (.relative d)
  | _ => none

def probe : List String → Option Probe
  | "F"::a::b::m::t::n::p::q::s::v::tail => do
    let d : Strip := ⟨← signed a,← signed b,← signed m,← signed t,← order n,
        ← signed p,← signed q,← signed s,← signed v⟩
    mode d tail
  | ["M",r,n,k,m] => do return .moving (← signed r) (← order n) (← order k) (← signed m)
  | ["G",r,n,k] => do return .gain (← signed r) (← order n) (← signed k)
  | ["N",r,n] => do return .near (← signed r) (← order n)
  | ["E"] => some .rim
  | ["A"] => some .elementary
  | _ => none

def ticket (n : String) (v : List String) : Option Ticket := do
  let k ← order n
  guard (0 < k)
  match v with
  | "P"::s::tail =>
    let m ← signed s
    guard (0 < m)
    return ⟨k,.scaled m (← probe tail)⟩
  | _ => return ⟨k,← probe v⟩

def tree : ℕ → Rows → Option (Cell Ticket × Rows)
  | 0, _ => none
  | _+1, ("p"::n::v)::rest => do return (.leaf (← ticket n v), rest)
  | k+1, [axis]::rest => do
    let (left,middle) ← tree k rest
    let (right,last) ← tree k middle
    match axis with
    | "x" => return (.first left right, last)
    | "z" => return (.second left right, last)
    | "u" => return (.line left right, last)
    | _ => none
  | _, _ => none

def read (input : String) : Option (Cell Ticket) := do
  let rows := (split input '\n').map (fun t => split t ' ')
  let (c, []) ← tree 80 rows | none
  return c

variable {r : Entry} {rev : Bool} {front back : String}

def check (r : Entry) (rev : Bool) (s : String) : Bool :=
  match read s with
  | some t => Cell.cached r rev t
  | none => false

theorem covers (rows : r.kind = .unrestricted → Fifth.twoRows r = true)
    (h : check r rev front = true) :
    r.Throughout (fun e u v => Covers (shape e rev u v)) := by
  unfold check at h
  split at h
  · rw [Cell.cached_eq] at h
    exact Cell.checked rows h
  contradiction

theorem supports (rows : r.kind = .unrestricted → Fifth.twoRows r = true)
    (hb : check r true back = true) (hf : r.kind ≠ .tail → check r false front = true) :
    r.Throughout Entry.Supports := by
  intro u hu v hv hx hz hd
  exact (covers_iff r u v).mpr ⟨covers rows hb u hu v hv hx hz hd,
    fun hk => covers rows (hf hk) u hu v hv hx hz hd⟩

def controls : Bool :=
  (read "u\np 1 E\np 3 N 0 1\n").isSome &&
  (read "p 1 P 512 F 0 1 0 0 1 0 0 0 0 S 1").isSome &&
  (read "x\np 1 A").isNone && (read "u\np 1 A\np 1 E\np 1 E").isNone &&
  (read "p 0 E").isNone && (read "p 1 P -1 E").isNone && (read "").isNone

theorem controls_pass : controls = true := by decide +kernel

end CQC.Cover.Boxes.Recorded.Sweep.Input
