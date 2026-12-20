import Mathlib.Data.Nat.Bits
/-!
A homogeneous expression has four pairs of variables.
Each input in a pair has the same degree. Their exponents are
distinguished in the integer by encoding the second exponent.
-/
namespace CQC.Packing

structure Vec where
  w : ℕ
  e : ℕ
  f : ℕ
  t : ℕ
  deriving DecidableEq

def Vec.inc (a b : Vec) : Vec :=
  ⟨a.w+b.w, a.e+b.e, a.f+b.f, a.t+b.t⟩

def Vec.tag (v : Vec) : ℕ := v.w + 19*v.e + 114*v.f + 684*v.t

def zero : Vec := ⟨0,0,0,0⟩
def dims : Vec := ⟨18,5,5,3⟩
def count : ℕ := 2736
def dbits : ℕ := 512
def base : ℕ := 2^dbits
def half : ℕ := 2^(dbits-1)
def mask (n : ℕ) := (base^n-1)/(base-1)*half

inductive Formula where
  | const (k : ℕ)
  | atom (l r : Vec)
  | plus (a b : Formula)
  | minus (a b : Formula)
  | times (a b : Formula)

instance (k : ℕ) : OfNat Formula k := ⟨.const k⟩
instance : Add Formula := ⟨.plus⟩
instance : Sub Formula := ⟨.minus⟩
instance : Mul Formula := ⟨.times⟩

def Formula.deg : Formula → Vec
  | .const _ => zero
  | .atom a b => a.inc b
  | .plus a _ | .minus a _ => a.deg
  | .times a b => a.deg.inc b.deg

def Formula.ok : Formula → Bool
  | .const _ | .atom _ _ => true
  | .plus a b | .minus a b => a.ok && b.ok && decide (a.deg = b.deg)
  | .times a b => a.ok && b.ok

def Formula.weight : Formula → ℕ
  | .const k => k
  | .atom _ _ => 1
  | .plus a b | .minus a b => a.weight + b.weight
  | .times a b => a.weight * b.weight

def Formula.run : Formula → ℕ × ℕ
  | .const k => (k,0)
  | .atom _ b => (base ^ b.tag,0)
  | .plus a b => (a.run.1+b.run.1, a.run.2+b.run.2)
  | .minus a b => (a.run.1+b.run.2, a.run.2+b.run.1)
  | .times a b =>
    (a.run.1*b.run.1 + a.run.2*b.run.2, a.run.1*b.run.2 + a.run.2*b.run.1)

def Formula.pass (f : Formula) : Bool := f.ok && decide (f.deg = dims) &&
    decide (f.weight < half) &&
    decide (((mask count + f.run.1 - f.run.2) &&& mask count) = mask count)

end CQC.Packing
