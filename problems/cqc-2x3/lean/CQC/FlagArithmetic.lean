import Init

/-!
Integer certificates for the eight angular intervals. The tests use only
natural numbers, including truncated subtraction for the radical check.
-/
namespace CQC.Flag.Arithmetic

structure Row where
  i : Nat
  t : Nat
  p : Nat
  q : Nat

def rows : List Row := [
  ⟨0,75,2356,1132⟩, ⟨1,375,2202,2307⟩, ⟨2,458,2363,1701⟩,
  ⟨3,758,2238,2026⟩, ⟨4,975,2193,2120⟩, ⟨5,1100,2267,1998⟩,
  ⟨6,1463,2150,2153⟩, ⟨7,1688,2083,2230⟩ ]

structure Line where
  a : Nat
  b : Nat
  h : Nat

def makeLine (x y u v : Nat) : Line :=
  ⟨(y-v)*1000,(u-x)*1000,u*y-x*v⟩

def edges : List Line := [
  makeLine 0 210 13 149, makeLine 13 149 40 101, makeLine 40 101 68 68,
  makeLine 68 68 101 40, makeLine 101 40 149 13, makeLine 149 13 210 0 ]

def endpoint (r : Row) (e : Line) (i j : Nat) : Bool :=
  let k := (3000+r.t)*(1000+r.t)
  let x := 3000*e.a*(1000+r.t)+3000000*e.h
  let y := e.b*r.t*(3000+r.t)+r.t*r.t*e.h
  let m := 1000000*(64*x+i*j*y)
  let n := (8*r.p+r.q*i)*(8*r.p+r.q*j)*k*e.h + 8*(i+j)*577360*3000*r.t*e.h
  let z := (8000000*(i+j))^2 * e.a*e.b*3000*r.t*k
  decide (n < m ∨ (n-m)^2 < z)

def triple (r : Row) (e : Line) : Bool :=
  (0 < e.h) && endpoint r e r.i r.i && endpoint r e r.i (r.i+1) &&
    endpoint r e (r.i+1) (r.i+1)

def rowOK (r : Row) : Bool := (0 < r.p) && (0 < r.q) && (0 < r.t) && edges.all (triple r)

structure Fraction where
  n : Nat
  d : Nat

def primitive (r : Row) (i : Nat) : Fraction :=
  ⟨64000000000000*(8*r.p+3*r.q*i), 6*r.q^2*(8*r.p+r.q*i)^3⟩

def area (r : Row) : Fraction :=
  let a := primitive r r.i
  let b := primitive r (r.i+1)
  ⟨a.n*b.d-b.n*a.d,a.d*b.d⟩

def plus (u v : Fraction) : Fraction := ⟨u.n*v.d+u.d*v.n,u.d*v.d⟩

def total : Fraction := rows.foldl (fun a r => plus a (area r)) ⟨0,1⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem indices : rows.map Row.i = List.range 8 := by decide +kernel
theorem count : rows.length * edges.length * 3 = 144 := by decide +kernel
theorem root_bound : (1000000 : Nat)^2 < 3*577360^2 := by decide +kernel
theorem angular : rows.all rowOK = true := by decide +kernel
theorem area_pos : rows.all (fun r => decide (0 < (area r).n ∧ 0 < (area r).d)) = true :=
  by decide +kernel
theorem exact_area : 0 < total.d ∧ 54*100000*total.n < 19833*total.d :=
  by decide +kernel
theorem conclusion : 54*5*total.n < total.d := by decide +kernel

end CQC.Flag.Arithmetic
