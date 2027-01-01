import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The degree-two scalar certificates at the cubic endpoint

This file checks the boundary calculation from Section 6.2 of the readout
paper. The four Gram sums are evaluated with the same definitions over
real numbers and over fixed-point integer intervals.

* `existsUnique_cubic`, `singleton_forced` and `first_inactive_zero` check
  the endpoint and the singleton constraints.
* `elementary_gram` and `expansion_gram` compute the contribution of the
  inactive sites. The two local contraction identities account for active
  sites outside the intersection of a pair of supports.
* `certificate136` bounds the adjusted coefficient by 0.999967. The
  incidence and support estimates are explicit hypotheses of `square136`.
* `positive137` proves Q > 0.00001338 for every choice of the nine real
  parameters. `obstruction137` rules out the three projected tests together.

The reduction of physical lifts to real densities, global degree truncation,
operator estimates and restriction to smaller lengths are manuscript
arguments. The two projections on a single active pair are checked here.
-/

namespace QubitCapacity.Boundary

/-! ## One arithmetic expression for both interpretations -/

/-- All interval centers and radii have denominator 10^30. -/
def grid : ℤ := 1000000000000000000000000000000

/-- Integer center m and radius r. `Fits` gives their interpretation. -/
structure Box where
  m : ℤ
  r : ℤ

instance : Add Box := ⟨fun x y => ⟨x.m + y.m, x.r + y.r⟩⟩
instance : Sub Box := ⟨fun x y => ⟨x.m - y.m, x.r + y.r⟩⟩
-- The two final units cover rounding the center and rounding the radius.
instance : Mul Box := ⟨fun x y => ⟨x.m*y.m/grid,
  ((x.m.natAbs : ℤ)*y.r + (y.m.natAbs : ℤ)*x.r + x.r*y.r)/grid+2⟩⟩

/-- The two probabilities, their reciprocals and the rational scales needed
to evaluate the Gram entries. `k` embeds integers. -/
structure Params (R : Type) where
  t : R
  A : R
  B : R
  ia : R
  ib : R
  k : ℤ → R
  half : R
  micro : R
  fine : R

/-- Candidate input intervals. `valid` checks them against the cubic. -/
def input : Params Box := ⟨⟨675130870566646070889621798150,1⟩,
  ⟨756348152924984553167216348613,2⟩, ⟨81217282358338482277594550462,2⟩,
  ⟨1322142450051280956413187910601,10⟩, ⟨12312650349317323387046318078734,100⟩,
  fun n => ⟨n*grid,0⟩, ⟨grid/2,0⟩, ⟨grid/1000000,0⟩, ⟨grid/1000000000000000000,0⟩⟩

abbrev V (R : Type) := Fin 10 → R
abbrev Site := Fin 4
abbrev Pair (R : Type) := Site → Site → R
abbrev Rows (R : Type) := ℕ → Pair R

section
variable {R : Type} [Add R] [Sub R] [Mul R] (p : Params R)

def prob (i : Site) := if i = 0 then p.A else p.B
def invp (i : Site) := if i = 0 then p.ia else p.ib
def swap (i : Site) : Site := ![0,2,1,3] i
def sum4 {T : Type} [Add T] (f : Site → T) := f 0 + f 1 + f 2 + f 3

/-- The active matrix with row sums r, r, m/2-r, m/2-r. -/
def W (x z r m : R) : Pair R :=
  let y := r-x-(z+z)
  let b := (m*p.half-r)*p.half-z
  ![![x,y,z,z], ![y,x,z,z], ![z,z,b,b], ![z,z,b,b]]

/-- Coordinates in order are x₀, z₀, r₀, x₁, z₁, r₁, r₂, m₂, m₃, m₀.
We homogenize with m₀, then set m₀ = 1 in the obstruction. -/
def proj (v : V R) : Rows R
  | 0 => W p (v 0) (v 1) (v 2) (v 9)
  | 1 => W p (v 3) (v 4) (v 5) (p.k 0)
  | 2 => fun i j =>
      let l := ![v 6, v 6, v 7*p.half-v 6, v 7*p.half-v 6]
      l i * prob p j + l j * prob p i - v 7 * prob p i * prob p j
  | 3 => fun i j => v 8 * prob p i * prob p j
  | _ => fun _ _ => p.k 0

def ell (x : Pair R) (i : Site) := sum4 (x i)
def mass (x : Pair R) := sum4 (ell x)
def q (x : Pair R) (i : Site) := x i 0 - p.A * ell x i
def J (x : Pair R) := p.k 2 * (ell x 0 - p.A * mass x)
def K (x : Pair R) := x 0 0 - p.k 2 * p.A * ell x 0 + p.A*p.A*mass x

/-- Weighted sum through order three on n common inactive sites. -/
def coeff (n : ℕ) (f : ℕ → R) : R :=
  let u := p.A * (p.k 1 - p.A)
  let b := p.k ((n*(n-1)/2 : ℕ) : ℤ)
  let c := p.k ((n*(n-1)*(n-2)/6 : ℕ) : ℤ)
  (p.t*p.t)*(p.t*p.t)*(f 0 + p.k n*u*f 1+b*u*u*f 2+c*u*u*u*f 3)

/-- The four polarized Gram sums. Use equal arguments for the entries
of the paper. Separate arguments allow a change of basis at length 137. -/
def lam (n : ℕ) (x y : Rows R) :=
  coeff p (n-2) fun h => sum4 fun i => sum4 fun j =>
    x h i j*y h i j*invp p i*invp p j
def d (n : ℕ) (x y : Rows R) :=
  coeff p (n-2) fun h => sum4 fun i => sum4 fun j =>
    x h i j*y h (swap i) (swap j)*invp p i*invp p j
def c (n : ℕ) (x y : Rows R) :=
  coeff p (n-3) fun h => sum4 fun i =>
    (ell (x h) i * ell (y h) i + q p (x h) i * ell (y (h+1)) i +
      ell (x (h+1)) i * q p (y h) i + q p (x (h+1)) i * q p (y (h+1)) i) * invp p i
def e (n : ℕ) (x y : Rows R) :=
  coeff p (n-4) fun h =>
    mass (x h)*mass (y h) + J p (x h)*mass (y (h+1)) + mass (x (h+1))*J p (y h) +
    K p (x h)*mass (y (h+2)) + mass (x (h+2))*K p (y h) + J p (x (h+1))*J p (y (h+1)) +
    K p (x (h+1))*J p (y (h+2)) + J p (x (h+2))*K p (y (h+1)) + K p (x (h+2))*K p (y (h+2))

/-- The bilinear form associated with 1000 times the weighted score Q. -/
def score (x y : V R) :=
  let a := proj p x
  let b := proj p y
  let m := x 9*y 9
  let v := p.t*p.t
  let diff := e p 137 a b - v*v*m
  p.k 1000*(lam p 137 a b - m) +
  p.k 694*(p.k 2*(d p 137 a b - v*m) + p.k 201*diff) +
  p.k 129*(p.k 270*(c p 137 a b - v*m) + p.k 9045*diff)

end

/-- The four rows of the construction, in millionths. -/
def witness {R} [Add R] [Sub R] [Mul R] (p : Params R) : Rows R :=
  let f := fun n => p.k n * p.micro
  fun h => match h with
  | 0 => W p (f (-8180)) (f 32356) (f 333370) (f 1000000)
  | 1 => W p (f (-1670)) (f 1) (f (-2169)) (f 0)
  | 2 => W p (f (-43)) (f 21) (f (-58)) (f 152)
  | 3 => W p (f (-1)) (f 1) (f 6) (f 25)
  | _ => fun _ _ => p.k 0

def eps {R} [Add R] [Sub R] [Mul R] (p : Params R) :=
  e p 136 (witness p) (witness p) - p.t*p.t*(p.t*p.t)

def adjLam {R} [Add R] [Sub R] [Mul R] (p : Params R) :=
  lam p 136 (witness p) (witness p) + p.k 67 * eps p

def adjD {R} [Add R] [Sub R] [Mul R] (p : Params R) :=
  d p 136 (witness p) (witness p) - p.t*p.t + p.k 67 * eps p

def adjC {R} [Add R] [Sub R] [Mul R] (p : Params R) :=
  c p 136 (witness p) (witness p) - p.t*p.t + p.k 33 * eps p

/-! ## Integer certificates

The columns below form a unit upper triangular basis after division by
10^18. They were found by rounding the change of variables from symmetric
elimination. The proof checks their entries directly. The kernel checks
one row at a time and `score_symmetric` supplies the opposite triangle.
-/

/-- Column index first, coordinate index second. -/
def basis : Fin 10 → Fin 10 → ℤ :=
  ![![1000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1011486046792825044, 1000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0],
    ![686480595275787657, -44525310332715896, 1000000000000000000, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1000000000000000000, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 752192168616910314, 1000000000000000000, 0, 0, 0, 0, 0],
    ![4836786927934293281, 2394986371326000846, 521839217231584782, 628119940237837025,
      -83855208575271036, 1000000000000000000, 0, 0, 0, 0],
    ![2576911315637477462, 1275984981977141532, 278022043117327590, 3030425300693134299,
      1776967719428713693, 532773379111415812, 1000000000000000000, 0, 0, 0],
    ![-17526983821084545447, -6285598806373477837, -295527035601651853, -24391527091317122,
      557657223494719625, -1976291016501432267, 406789618985508821, 1000000000000000000, 0, 0],
    ![-12787972300039902725, -4748710826034758647, -324049986811834597, -12335278962836688898,
      -4091861091697433908, -1553892553771762414, -1684027026424745932, 661655207254233661,
      1000000000000000000, 0],
    ![-8288098622726628, 32328239456385859, 333323516228695462, -1797975322889469,
      -51294687408834, -2171735918212497, -80950100698220, 156295348063119, 33982632118242,
      1000000000000000000]]

def col {R} [Mul R] (p : Params R) (i : Fin 10) : V R := fun j => p.k (basis i j) * p.fine

def term (i j : Fin 10) := score input (col input i) (col input j)

-- These three comparisons express strict bounds in units of 10^(-12).
def Above (a : Box) (n : ℤ) : Bool := decide (n*1000000000000000000 < a.m-a.r)
def Below (a : Box) (n : ℤ) : Bool := decide (a.m+a.r < n*1000000000000000000)
def Small (a : Box) (n : ℤ) : Bool := decide ((a.m.natAbs:ℤ)+a.r < n*1000000000000000000)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private theorem cert136 :
    Above (eps input) 2457000 ∧ Below (eps input) 2458000 ∧
    Below (adjLam input) 999922838000 ∧ Small (adjD input) 2232000 ∧
    Small (adjC input) 129000 := by decide +kernel

def test (i j : Fin 10) : Bool :=
  if i = j then Above (term i j) 13382000000 else Small (term i j) 10000

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem cert137 : ∀ i j : Fin 10, i ≤ j → test i j = true := by
  intro i
  fin_cases i <;> decide +kernel

noncomputable section

/-- The endpoint is singled out by nonnegativity among the three cubic roots. -/
def Cubic (t : ℝ) : Prop := 0 ≤ t ∧ t^3 + 3*t^2 - t - 1 = 0

def realP (t : ℝ) : Params ℝ :=
  let A := (1+3*t)/4
  let B := (1-t)/4
  ⟨t, A, B, 1/A, 1/B, fun n => (n : ℝ), 1/2, 1/1000000, 1/1000000000000000000⟩

theorem cubic_bracket {t : ℝ} (ht : Cubic t) :
    (675130870566646070889621798149 : ℝ) ≤ (grid : ℝ)*t ∧
    (grid : ℝ)*t ≤ 675130870566646070889621798151 := by
  obtain ⟨ht, he⟩ := ht
  have h : 2/3 ≤ t := by
    by_contra! hn
    have h1 : t*t ≤ t*(2/3) := mul_le_mul_of_nonneg_left hn.le ht
    have h2 : t^2*t ≤ t^2*(2/3) := mul_le_mul_of_nonneg_left hn.le (sq_nonneg _)
    nlinarith only [h1, h2, he, hn]
  have sgn (x : ℝ) (hx : 2/3 ≤ x) :
      0 < t^2 + t*x + x^2 + 3*(t+x) - 1 := by
    have htx := mul_nonneg ht (show 0 ≤ x by linarith)
    linarith [sq_nonneg t, sq_nonneg x]
  have fac (x : ℝ) :
      (t-x)*(t^2 + t*x + x^2 + 3*(t+x) - 1) = -(x^3+3*x^2-x-1) := by
    linarith only [he]
  norm_num [grid]
  constructor
  · let x : ℝ := 675130870566646070889621798149/1000000000000000000000000000000
    have hx := sgn x (by norm_num [x])
    have hp : 0 < -(x^3+3*x^2-x-1) := by norm_num [x]
    rw [← fac] at hp
    have hh := pos_of_mul_pos_left hp hx.le
    unfold x at hh
    linarith only [hh]
  · let x : ℝ := 675130870566646070889621798151/1000000000000000000000000000000
    have hx := sgn x (by norm_num [x])
    have hp : -(x^3+3*x^2-x-1) < 0 := by norm_num [x]
    rw [← fac] at hp
    have hh := neg_of_mul_neg_left hp hx.le
    unfold x at hh
    linarith only [hh]

variable {t : ℝ}

/-! ## Singletons and the first inactive mass -/

theorem range_cubic (ht : Cubic t) : 2/3 < t ∧ t < 1 := by
  obtain ⟨hl, hu⟩ := cubic_bracket ht
  norm_num [grid] at hl hu
  constructor <;> linarith

theorem existsUnique_cubic : ∃! t : ℝ, Cubic t := by
  let f := fun x : ℝ => x^3 + 3*x^2 - x - 1
  have hf : Continuous f :=
    (((continuous_id.pow 3).add (continuous_const.mul (continuous_id.pow 2))).sub
      continuous_id).sub continuous_const
  have h0 : 0 ∈ Set.Icc (f 0) (f 1) := by norm_num [f, Set.mem_Icc]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc zero_le_one hf.continuousOn h0
  have h : Cubic x := ⟨hx.1, hfx⟩
  refine ⟨x,h,?_⟩
  intro y hy
  have hx' := (range_cubic h).1
  have hy' := (range_cubic hy).1
  have hp : 0 < x^2+x*y+y^2+3*(x+y)-1 := by
    linarith [sq_nonneg x, sq_nonneg y, mul_nonneg h.1 hy.1]
  have he : (y-x)*(x^2+x*y+y^2+3*(x+y)-1) = 0 := by
    linarith only [h.2, hy.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.ne')

theorem prob_pos (ht : Cubic t) : 0 < (realP t).A ∧ 0 < (realP t).B := by
  obtain ⟨hl,hu⟩ := range_cubic ht
  dsimp [realP]
  constructor <;> linarith

def kappa (t s : ℝ) := t^2 * (((realP t).ia + (realP t).ib)*s^2 +
  2*(realP t).ib*(1/2-s)^2)

/-- Completing the singleton square with the cubic equation imposed. -/
theorem kappa_square (ht : Cubic t) (s : ℝ) :
    let A := (realP t).A
    let B := (realP t).B
    A*B*(3*A+B)*(kappa t s-1) = t^2*((3*A+B)*s-A)^2 := by
  let A := (realP t).A
  let B := (realP t).B
  have ha : 0 < A := (prob_pos ht).1
  have hb : 0 < B := (prob_pos ht).2
  have balance : t^2*(A+B)-2*B*(3*A+B) = 0 := by
    dsimp [A,B,realP]
    linarith only [ht.2]
  have k : kappa t s = t^2*((1/A+1/B)*s^2 + 2*(1/B)*(1/2-s)^2) := rfl
  dsimp only
  calc
    _ = t^2*((3*A+B)*s-A)^2 + A/2*(t^2*(A+B)-2*B*(3*A+B)) := by
      change A*B*(3*A+B)*(kappa t s-1) = _
      rw [k]
      field_simp
      ring
    _ = _ := by rw [balance, mul_zero, add_zero]

theorem singleton_forced (ht : Cubic t) {s : ℝ} (hk : kappa t s ≤ 1) :
    let A := (realP t).A
    let B := (realP t).B
    kappa t s = 1 ∧ s = A/(3*A+B) ∧ s ≠ A := by
  let A := (realP t).A
  let B := (realP t).B
  have ha : 0 < A := (prob_pos ht).1
  have hb : 0 < B := (prob_pos ht).2
  have ht' : 0 < t := by linarith only [(range_cubic ht).1]
  have hp : 0 < A*B*(3*A+B) := by positivity
  have hd : 1 < 3*A+B := by
    dsimp [A,B,realP]
    linarith only [ht']
  have he := kappa_square ht s
  have hs : t^2*((3*A+B)*s-A)^2 ≤ 0 := by
    rw [← he]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hk)
  have hs' := nonpos_of_mul_nonpos_right hs (sq_pos_of_pos ht')
  have h : (3*A+B)*s = A := by nlinarith only [hs']
  have he' : A*B*(3*A+B)*(kappa t s - 1) = 0 := by
    rw [he, h, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hp.ne'), ?_, ?_⟩
  · exact (eq_div_iff (show 3*A+B ≠ 0 by positivity)).mpr (by rw [mul_comm]; exact h)
  · intro hh
    have gt := mul_lt_mul_of_pos_right hd ha
    change s = A at hh
    rw [hh] at h
    linarith only [h,gt]

/-- A saturated singleton leaves no linear slack against a disjoint pair.
Here z is the pair's diagonal and m is its first inactive mass. -/
theorem first_inactive_zero (ht : Cubic t) {s z m : ℝ} (hk : kappa t s ≤ 1)
    (h : ∀ u : ℝ, z + 2*u*(t^3+t^2*m*(t*(s-(realP t).A))) + u^2 ≤
      1 + 2*u*t^3 + u^2) : m = 0 := by
  have hs := (singleton_forced ht hk).2.2
  have hp : 0 < t := by linarith only [(range_cubic ht).1]
  by_contra hm
  let d := t^2*m*(t*(s-(realP t).A))
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne') hm)
    (mul_ne_zero hp.ne' (sub_ne_zero.mpr hs))
  let u := (2-z)/(2*d)
  have hu : u*(2*d) = 2-z := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hd)
  unfold d at hu
  linarith only [hu, h u]

/-! ## Active marginals and the combinatorial coefficients -/

theorem ell_W (t x z r m : ℝ) :
    ell (W (realP t) x z r m) = ![r,r,m/2-r,m/2-r] := by
  let y := r-x-(z+z)
  let b := (m*(1/2)-r)*(1/2)-z
  funext i
  fin_cases i
  · change x+y+z+z=r
    unfold y
    ring
  · change y+x+z+z=r
    unfold y
    ring
  · change z+z+b+b=m/2-r
    unfold b
    ring
  · change z+z+b+b=m/2-r
    unfold b
    ring

theorem mass_W (t x z r m : ℝ) : mass (W (realP t) x z r m) = m := by
  rw [mass, ell_W]
  change r+r+(m/2-r)+(m/2-r)=m
  ring

theorem W_symmetric (t x z r m : ℝ) (i j : Site) :
    W (realP t) x z r m i j = W (realP t) x z r m j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Adding the active Pauli swaps 0 with 1 and 2 with 3. -/
def shift : Site → Site := ![1,0,3,2]

theorem W_shift (t x z r m : ℝ) (i j : Site) :
    W (realP t) x z r m (shift i) (shift j) = W (realP t) x z r m i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem witness_shift (t : ℝ) (h : ℕ) (i j : Site) :
    witness (realP t) h (shift i) (shift j) = witness (realP t) h i j := by
  match h with
  | 0 | 1 | 2 | 3 => exact W_shift t _ _ _ _ i j
  | _+4 => rfl

theorem sum4_eq (f : Site → ℝ) : sum4 f = ∑ i, f i := by
  rw [Fin.sum_univ_four]
  rfl

private theorem choose_three (n : ℕ) :
    n.choose 3 = n*(n-1)*(n-2)/6 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, mul_comm, mul_assoc, mul_left_comm]

/-- Each matched subset of size h contributes the hth power of the variance. -/
theorem coeff_eq (t : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    coeff (realP t) n f =
    t^4 * ∑ h : Fin 4, (n.choose h.val : ℝ) *
      ((realP t).A*(1-(realP t).A))^h.val * f h.val := by
  rw [Fin.sum_univ_four]
  change coeff (realP t) n f =
    t^4 * ((n.choose 0 : ℝ) * ((realP t).A*(1-(realP t).A))^0 * f 0 +
    (n.choose 1 : ℝ) * ((realP t).A*(1-(realP t).A))^1 * f 1 +
    (n.choose 2 : ℝ) * ((realP t).A*(1-(realP t).A))^2 * f 2 +
    (n.choose 3 : ℝ) * ((realP t).A*(1-(realP t).A))^3 * f 3)
  rw [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right, choose_three]
  simp only [coeff, realP, Int.cast_ofNat, Int.cast_natCast]
  ring

/-- The minimizing singleton coefficient and its density in local error order. -/
def singleton (t : ℝ) := (realP t).A / (3*(realP t).A+(realP t).B)

def density (t : ℝ) : Site → ℝ :=
  let a := t*singleton t / (realP t).A
  let b := t*singleton t / (realP t).B
  let c := t*(1/2-singleton t) / (realP t).B
  ![a,b,c,c]

theorem singleton_exact (ht : Cubic t) : kappa t (singleton t) = 1 := by
  obtain ⟨ha,hb⟩ := prob_pos ht
  have hd : 0 < 3*(realP t).A + (realP t).B := by positivity
  have h := kappa_square ht (singleton t)
  have hs : (3*(realP t).A+(realP t).B)*singleton t = (realP t).A := by
    unfold singleton
    rw [mul_comm, div_mul_cancel₀ _ hd.ne']
  dsimp only at h
  rw [hs, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))

theorem singleton_mean (ht : Cubic t) :
    sum4 (fun i => prob (realP t) i*density t i) = t := by
  let A := (realP t).A
  let B := (realP t).B
  let s := singleton t
  have ha : 0 < A := (prob_pos ht).1
  have hb : 0 < B := (prob_pos ht).2
  change A*(t*s/A)+B*(t*s/B)+B*(t*(1/2-s)/B)+B*(t*(1/2-s)/B)=t
  field_simp
  ring

theorem singleton_centered (ht : Cubic t) :
    sum4 (fun i => prob (realP t) i * ((if i = 0 then 1 else 0) - (realP t).A) *
      density t i) = t*(singleton t - (realP t).A) := by
  let A := (realP t).A
  let B := (realP t).B
  let s := singleton t
  have ha : 0 < A := (prob_pos ht).1
  have hb : 0 < B := (prob_pos ht).2
  change A*(1-A)*(t*s/A)+B*(0-A)*(t*s/B)+B*(0-A)*(t*(1/2-s)/B)+
    B*(0-A)*(t*(1/2-s)/B)=t*(s-A)
  field_simp
  ring

theorem singleton_shift (ht : Cubic t) (i : Site) :
    (density t i + density t (shift i))/2 = 1/t := by
  let A := (realP t).A
  let B := (realP t).B
  let s := singleton t
  have ha : 0 < A := (prob_pos ht).1
  have hb : 0 < B := (prob_pos ht).2
  have ht' : 0 < t := by linarith only [(range_cubic ht).1]
  have hd : 0 < 3*A+B := by positivity
  have bal : t^2*(A+B)=2*B*(3*A+B) := by
    dsimp [A,B,realP]
    linarith only [ht.2]
  have h1 : (t*s/A + t*s/B)/2 = 1/t := by
    change (t*(A/(3*A+B))/A + t*(A/(3*A+B))/B)/2 = 1/t
    field_simp
    linarith only [congrArg (fun v : ℝ => A*(3*A+B)*v) bal]
  have h2 : t*(1/2-s)/B = 1/t := by
    change t*(1/2-A/(3*A+B))/B = 1/t
    field_simp
    linarith only [bal]
  have h3 : (t*(1/2-s)/B+t*(1/2-s)/B)/2 = 1/t := by rw [h2]; ring
  fin_cases i
  · exact h1
  · exact (congrArg (fun x : ℝ => x/2) (add_comm (t*s/B) (t*s/A))).trans h1
  · exact h3
  · exact h3

/-- On a shared active label the singleton–pair Gram entry is t. -/
theorem shared_singleton (ht : Cubic t) (x z r : ℝ) :
    t^2*sum4 (fun i => ell (W (realP t) x z r 1) i * density t i) = t := by
  have h1 : density t 0 + density t 1 = 2*(1/t) := by
    have h : (density t 0 + density t 1)/2 = 1/t := singleton_shift ht 0
    linarith only [h]
  have h2 : density t 2 + density t 3 = 2*(1/t) := by
    have h : (density t 2 + density t 3)/2 = 1/t := singleton_shift ht 2
    linarith only [h]
  have ht' : 0 < t := by linarith only [(range_cubic ht).1]
  simp only [ell_W]
  change t^2*(r*density t 0+r*density t 1+
    (1/2-r)*density t 2+(1/2-r)*density t 3)=t
  rw [← mul_add, add_assoc, ← mul_add, h1, h2]
  field_simp
  ring

/-! ## Projection on the two active coordinates

For an inactive term of order two, the degree-three truncation retains the
constant and the one-coordinate components on the active sites. At order
three only the constant survives. The following checks concern the local
weighted space on the two active sites.
-/

theorem prob_sum (t : ℝ) : (∑ i, prob (realP t) i) = 1 := by
  rw [← sum4_eq]
  change (1+3*t)/4 + (1-t)/4 + (1-t)/4 + (1-t)/4 = 1
  ring

private theorem prob_inv (ht : Cubic t) (i : Site) :
    prob (realP t) i * invp (realP t) i = 1 := by
  unfold prob invp
  split
  · exact mul_one_div_cancel (prob_pos ht).1.ne'
  · exact mul_one_div_cancel (prob_pos ht).2.ne'

private theorem invp_pos (ht : Cubic t) (i : Site) : 0 < invp (realP t) i := by
  unfold invp
  split
  · exact one_div_pos.mpr (prob_pos ht).1
  · exact one_div_pos.mpr (prob_pos ht).2

def linearPart (t : ℝ) (l : Site → ℝ) (m : ℝ) : Pair ℝ :=
  let p := prob (realP t)
  fun i j => l i*p j + l j*p i - m*p i*p j

def constantPart (t m : ℝ) : Pair ℝ :=
  let p := prob (realP t)
  fun i j => m*p i*p j

def projectOne (t : ℝ) (x : Pair ℝ) := linearPart t (ell x) (mass x)
def projectZero (t : ℝ) (x : Pair ℝ) := constantPart t (mass x)

theorem projected_two (t : ℝ) (v : V ℝ) (x z : ℝ) :
    projectOne t (W (realP t) x z (v 6) (v 7)) = proj (realP t) v 2 := by
  rw [projectOne, ell_W, mass_W]
  simp only [proj, linearPart, realP, div_eq_mul_inv, one_mul]

theorem projected_three (t : ℝ) (v : V ℝ) (x z r : ℝ) :
    projectZero t (W (realP t) x z r (v 8)) = proj (realP t) v 3 := by
  rw [projectZero, mass_W]
  rfl

theorem projectOne_marginal (t : ℝ) (x : Pair ℝ) (i : Site) :
    ell (projectOne t x) i = ell x i := by
  rw [ell, sum4_eq]
  simp only [projectOne, linearPart, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, prob_sum, mass, sum4_eq]
  ring

theorem projectZero_mass (t : ℝ) (x : Pair ℝ) : mass (projectZero t x) = mass x := by
  have h (i : Site) : ell (projectZero t x) i = mass x * prob (realP t) i := by
    rw [ell, sum4_eq]
    simp only [projectZero, constantPart, ← Finset.mul_sum, prob_sum, mul_one]
  rw [mass, sum4_eq]
  simp only [h, ← Finset.mul_sum, prob_sum, mul_one]

def activeInner (t : ℝ) (x y : Pair ℝ) :=
  ∑ i, ∑ j, x i j*y i j*invp (realP t) i*invp (realP t) j

private theorem projection_le (ht : Cubic t) (x y : Pair ℝ)
    (h : activeInner t y (x-y) = 0) : activeInner t y y ≤ activeInner t x x := by
  have hp : 0 ≤ activeInner t (x-y) (x-y) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (mul_self_nonneg _) (invp_pos ht i).le) (invp_pos ht j).le
  have he : activeInner t x x = activeInner t y y + 2*activeInner t y (x-y) +
      activeInner t (x-y) (x-y) := by
    simp only [activeInner, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.sub_apply]
    ring
  linarith only [he, hp, h]

private theorem projectOne_orthogonal (ht : Cubic t) (x : Pair ℝ)
    (hs : ∀ i j, x i j = x j i) : activeInner t (projectOne t x) (x-projectOne t x) = 0 := by
  let p := prob (realP t)
  let b := invp (realP t)
  let z := x-projectOne t x
  have hz (i : Site) : ∑ j, z i j = 0 := by
    simp only [z, Pi.sub_apply, Finset.sum_sub_distrib, ← sum4_eq]
    exact sub_eq_zero.mpr (projectOne_marginal t x i).symm
  have hsym (i j : Site) : z j i = z i j := by
    simp only [z, Pi.sub_apply, projectOne, linearPart]
    rw [hs j i]
    ring
  let F := fun i j => ell x i * b i * z i j
  have hF : ∑ i, ∑ j, F i j = 0 := by
    simp only [F, ← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero]
  have hG : ∑ i, ∑ j, F j i = 0 := by rw [Finset.sum_comm]; exact hF
  calc
    _ = ∑ i, ∑ j, (F i j + F j i - mass x * z i j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (ell x i*p j + ell x j*p i - mass x*p i*p j)*z i j*b i*b j = _
      have hi : p i * b i = 1 := prob_inv ht i
      have hj : p j * b j = 1 := prob_inv ht j
      calc
        _ = F i j*(p j*b j) + F j i*(p i*b i) - mass x*z i j*(p i*b i)*(p j*b j) := by
          unfold F
          rw [hsym i j]
          ring
        _ = _ := by rw [hi,hj]; ring
    _ = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz,
        mul_zero, Finset.sum_const_zero, hF, hG, add_zero, sub_zero]

theorem projectOne_contracts (ht : Cubic t) (x : Pair ℝ) (hs : ∀ i j, x i j = x j i) :
    activeInner t (projectOne t x) (projectOne t x) ≤ activeInner t x x :=
  projection_le ht x _ (projectOne_orthogonal ht x hs)

theorem projectZero_contracts (ht : Cubic t) (x : Pair ℝ) :
    activeInner t (projectZero t x) (projectZero t x) ≤ activeInner t x x := by
  apply projection_le ht
  let y := projectZero t x
  let z := x-y
  have hz : ∑ i, ∑ j, z i j = 0 := by
    simp only [z, y, Pi.sub_apply, Finset.sum_sub_distrib, ← sum4_eq]
    exact sub_eq_zero.mpr (projectZero_mass t x).symm
  calc
    _ = ∑ i, ∑ j, mass x * z i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      let p := prob (realP t)
      let b := invp (realP t)
      change mass x*p i*p j * z i j * b i * b j = _
      have hi : p i*b i = 1 := prob_inv ht i
      have hj : p j*b j = 1 := prob_inv ht j
      calc
        _ = mass x*z i j*(p i*b i)*(p j*b j) := by ring
        _ = _ := by rw [hi,hj]; ring
    _ = 0 := by simp only [← Finset.mul_sum, hz, mul_zero]

/-! ## Orthogonality on inactive sites -/

def centered (t : ℝ) (i : Site) := (if i = 0 then 1 else 0) - (realP t).A
def variance (t : ℝ) := (realP t).A * (1-(realP t).A)

private theorem center_sum (t : ℝ) (f : Site → ℝ) :
    ∑ i, f i * centered t i = f 0 - (realP t).A * ∑ i, f i := by
  rw [← sum4_eq, ← sum4_eq]
  let A := (realP t).A
  change f 0*(1-A)+f 1*(0-A)+f 2*(0-A)+f 3*(0-A)=f 0-A*(f 0+f 1+f 2+f 3)
  ring

theorem centered_mean (t : ℝ) : ∑ i, prob (realP t) i * centered t i = 0 := by
  rw [center_sum, prob_sum, mul_one]
  exact sub_self _

theorem centered_variance (t : ℝ) :
    ∑ i, prob (realP t) i * centered t i * centered t i = variance t := by
  rw [center_sum t (fun i => prob (realP t) i * centered t i), centered_mean,
    mul_zero, sub_zero]
  rfl

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def law (t : ℝ) (w : ι → Site) := ∏ i, prob (realP t) (w i)
def atom (t : ℝ) (s : Finset ι) (w : ι → Site) := ∏ i ∈ s, centered t (w i)

/-- Different centered products are orthogonal. No assumption on the number
of inactive coordinates enters the calculation. -/
theorem inactive_orthogonal (t : ℝ) (s u : Finset ι) :
    ∑ w, law t w * atom t s w * atom t u w =
      if s = u then variance t ^ s.card else 0 := by
  let f := fun (i : ι) (j : Site) => prob (realP t) j *
    (if i ∈ s then centered t j else 1) * (if i ∈ u then centered t j else 1)
  have h : (∑ w, law t w * atom t s w * atom t u w) = ∏ i, ∑ j, f i j := by
    rw [Fintype.prod_sum (κ := fun _ : ι => Site)]
    simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_mem, law, atom]
  rw [h]
  by_cases he : s = u
  · rw [if_pos he]
    calc
      _ = ∏ i, if i ∈ s then variance t else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ s
        · simp only [f, ← he, if_pos hi, centered_variance]
        · simp only [f, ← he, if_neg hi, mul_one, prob_sum]
      _ = _ := by rw [Fintype.prod_ite_mem s (fun _ => variance t), Finset.prod_const]
  · rw [if_neg he]
    have hne : ∃ i, ¬ (i ∈ s ↔ i ∈ u) := by
      by_contra! hh
      exact he (Finset.ext hh)
    obtain ⟨i,hi⟩ := hne
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hs : i ∈ s
    · have hu : i ∉ u := fun hu => hi (iff_of_true hs hu)
      simp only [f, if_pos hs, if_neg hu, mul_one, centered_mean]
    · have hu : i ∈ u := by
        by_contra hh
        exact hi (iff_of_false hs hh)
      simp only [f, if_neg hs, if_pos hu, mul_one, centered_mean]

def elementary (t : ℝ) (h : ℕ) (w : ι → Site) :=
  ∑ s ∈ (Finset.univ : Finset ι).powersetCard h, atom t s w

/-- The orthogonality weights in the four Gram coefficients are the
binomial multiplicity times the appropriate variance power. -/
theorem elementary_gram (t : ℝ) (h k : ℕ) :
    ∑ w : ι → Site, law t w * elementary t h w * elementary t k w =
      if h = k then ((Fintype.card ι).choose h : ℝ) * variance t ^ h else 0 := by
  let sets := fun n => (Finset.univ : Finset ι).powersetCard n
  calc
    _ = ∑ s ∈ sets h, ∑ u ∈ sets k, ∑ w, law t w * atom t s w * atom t u w := by
      unfold elementary
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv => rhs; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = ∑ s ∈ sets h, (if h = k then variance t ^ h else 0) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hc : s.card = h := (Finset.mem_powersetCard.mp hs).2
      simp only [inactive_orthogonal, Finset.sum_ite_eq, sets, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, hc]
    _ = _ := by
      by_cases he : h = k <;> simp [he, sets, Finset.card_powersetCard]

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def expansion (t : ℝ) (f : ℕ → ℝ) (w : ι → Site) :=
  ∑ h : Fin 4, f h * elementary t h w

/-- The exact weighted product of two expansions through degree three.
The support determines the number of inactive coordinates in ι. -/
theorem expansion_gram (t : ℝ) (f g : ℕ → ℝ) :
    t^4 * (∑ w : ι → Site, law t w * expansion t f w * expansion t g w) =
      coeff (realP t) (Fintype.card ι) (fun h => f h * g h) := by
  rw [coeff_eq]
  apply congrArg (fun v : ℝ => t^4 * v)
  calc
    _ = ∑ h : Fin 4, ∑ k : Fin 4, f h * g k *
        (∑ w : ι → Site, law t w * elementary t h w * elementary t k w) := by
      simp only [expansion, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv => rhs; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = _ := by
      simp only [elementary_gram, Fin.val_inj, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, variance]
      apply Finset.sum_congr rfl
      intro h _
      ring

end

/-! ## Local contractions for supports meeting in one site or none -/

theorem centered_row (t : ℝ) (x : Pair ℝ) (i : Site) :
    ∑ j, x i j * centered t j = q (realP t) x i := by
  rw [center_sum, ← sum4_eq]
  rfl

theorem cross_contraction (t : ℝ) (x y : Pair ℝ) (i : Site) :
    (∑ j, ∑ k, (x i j + y i j*centered t k)*(x i k + y i k*centered t j)) =
      ell x i * ell x i + q (realP t) x i * ell y i + ell y i * q (realP t) x i +
        q (realP t) y i * q (realP t) y i := by
  rw [← centered_row, ← centered_row]
  simp only [ell, sum4_eq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

abbrev Two := Site × Site
def active (x : Pair ℝ) (s : Two) := x s.1 s.2
def first (t : ℝ) (s : Two) := centered t s.1 + centered t s.2
def second (t : ℝ) (s : Two) := centered t s.1 * centered t s.2

private theorem active_mass (x : Pair ℝ) : ∑ s, active x s = mass x := by
  rw [Fintype.sum_prod_type]
  simp only [active, ← sum4_eq]
  rfl

theorem first_moment (t : ℝ) (x : Pair ℝ) (hs : ∀ i j, x i j = x j i) :
    ∑ s, active x s * first t s = J (realP t) x := by
  have h : ∑ i, ∑ j, x i j * centered t i = ell x 0 - (realP t).A*mass x := by
    simp only [← Finset.sum_mul, ← sum4_eq (x _)]
    change ∑ i, ell x i * centered t i = _
    rw [center_sum, ← sum4_eq]
    rfl
  have h' : ∑ i, ∑ j, x i j * centered t j = ell x 0 - (realP t).A*mass x := by
    rw [Finset.sum_comm, ← h]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  rw [Fintype.sum_prod_type]
  simp only [active, first, mul_add, Finset.sum_add_distrib, h, h', J, realP, Int.cast_ofNat]
  ring

theorem second_moment (t : ℝ) (x : Pair ℝ) (hs : ∀ i j, x i j = x j i) :
    ∑ s, active x s * second t s = K (realP t) x := by
  have hx : ∑ i, x i 0 = ell x 0 := by
    simp_rw [fun i => hs i 0]
    rw [← sum4_eq]
    rfl
  have hq : ∑ i, q (realP t) x i = ell x 0 - (realP t).A*mass x := by
    simp only [q, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, mass, sum4_eq]
  calc
    _ = ∑ i, q (realP t) x i * centered t i := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [← centered_row, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [active, second]
      ring
    _ = _ := by
      rw [center_sum, hq]
      simp only [q, K, realP, Int.cast_ofNat]
      ring

/-- Matching all inactive coordinates outside a disjoint pair leaves two
unmatched active coordinates on each side. Their nine terms expand as follows. -/
theorem disjoint_contraction (t : ℝ) (x y z : Pair ℝ)
    (hx : ∀ i j, x i j = x j i) (hy : ∀ i j, y i j = y j i) (hz : ∀ i j, z i j = z j i) :
    let p := realP t
    (∑ a, ∑ b, (active x a + active y a*first t b + active z a*second t b) *
      (active x b + active y b*first t a + active z b*second t a)) =
    mass x*mass x + J p x*mass y + mass y*J p x +
    K p x*mass z + mass z*K p x + J p y*J p y + K p y*J p z + J p z*K p y + K p z*K p z := by
  dsimp only
  rw [← active_mass x, ← active_mass y, ← active_mass z, ← first_moment t x hx,
    ← first_moment t y hy, ← first_moment t z hz, ← second_moment t x hx,
    ← second_moment t y hy, ← second_moment t z hz]
  simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-! ## Soundness of the interval evaluation -/

/-- A fixed-point integer interval, interpreted with the common denominator grid. -/
def Fits (a : Box) (x : ℝ) : Prop := |(grid:ℝ)*x - (a.m:ℝ)| ≤ (a.r:ℝ)

private theorem grid_pos : 0 < (grid:ℝ) := by norm_num [grid]

private theorem round_bounds (z : ℤ) :
    (grid:ℝ)*((z/grid:ℤ):ℝ) ≤ (z:ℝ) ∧ (z:ℝ) ≤ (grid:ℝ)*(((z/grid:ℤ):ℝ)+1) := by
  have hs : 0 < grid := by decide
  have hh : grid*(z/grid) ≤ z ∧ z ≤ grid*(z/grid+1) := by
    constructor
    · rw [mul_comm]
      exact Int.ediv_mul_le z hs.ne'
    · rw [mul_comm]
      exact (Int.lt_ediv_add_one_mul_self z hs).le
  exact_mod_cast hh

namespace Fits

variable {a b : Box} {x y : ℝ}

theorem add (hx : Fits a x) (hy : Fits b y) : Fits (a+b) (x+y) := by
  change |(grid:ℝ)*(x+y)-((a.m+b.m:ℤ):ℝ)| ≤ ((a.r+b.r:ℤ):ℝ)
  push_cast
  rw [show (grid:ℝ)*(x+y) - ((a.m:ℝ)+b.m) = ((grid:ℝ)*x-a.m)+((grid:ℝ)*y-b.m) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem sub (hx : Fits a x) (hy : Fits b y) : Fits (a-b) (x-y) := by
  change |(grid:ℝ)*(x-y)-((a.m-b.m:ℤ):ℝ)| ≤ ((a.r+b.r:ℤ):ℝ)
  push_cast
  rw [show (grid:ℝ)*(x-y) - ((a.m:ℝ)-b.m) = ((grid:ℝ)*x-a.m)-((grid:ℝ)*y-b.m) by ring]
  exact (abs_sub _ _).trans (add_le_add hx hy)

theorem mul (hx : Fits a x) (hy : Fits b y) : Fits (a*b) (x*y) := by
  let w : ℤ := (a.m.natAbs:ℤ)*b.r + (b.m.natAbs:ℤ)*a.r + a.r*b.r
  change |(grid:ℝ)*(x*y)-((a.m*b.m/grid:ℤ):ℝ)| ≤ ((w/grid+2:ℤ):ℝ)
  have hw : (w:ℝ) = |(a.m:ℝ)| *b.r + |(b.m:ℝ)| *a.r + (a.r:ℝ)*b.r := by
    simp only [w, Int.natCast_natAbs, Int.cast_add, Int.cast_mul, Int.cast_abs]
  have hprod : |(grid:ℝ)*((grid:ℝ)*(x*y)) - ((a.m*b.m:ℤ):ℝ)| ≤ (w:ℝ) := by
    rw [hw, Int.cast_mul]
    rw [show (grid:ℝ)*((grid:ℝ)*(x*y))-(a.m:ℝ)*b.m =
        (a.m:ℝ)*((grid:ℝ)*y-b.m)+(b.m:ℝ)*((grid:ℝ)*x-a.m) +
        ((grid:ℝ)*x-a.m)*((grid:ℝ)*y-b.m) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hm := round_bounds (a.m*b.m)
  have hr := (round_bounds w).2
  have hl := abs_le.mp hprod
  rw [abs_le, Int.cast_add, Int.cast_ofNat]
  constructor
  · apply le_of_mul_le_mul_left _ grid_pos
    linarith only [hl.1, hm.1, hr, grid_pos]
  · apply le_of_mul_le_mul_left _ grid_pos
    linarith only [hl.2, hm.2, hr]

theorem sum {f : Site → Box} {g : Site → ℝ} (h : ∀ i, Fits (f i) (g i)) :
    Fits (sum4 f) (sum4 g) :=
  (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem lower {n : ℤ} (hx : Fits a x) (hn : n*1000000000000000000 < a.m-a.r) :
    (n:ℝ)/1000000000000 < x := by
  have h : (n:ℝ)*1000000000000000000 < (a.m:ℝ) - a.r := by exact_mod_cast hn
  have h'' := (abs_le.mp hx).1
  norm_num [grid] at h''
  linarith only [h, h'']

theorem upper {n : ℤ} (hx : Fits a x) (hn : a.m+a.r < n*1000000000000000000) :
    x < (n:ℝ)/1000000000000 := by
  have h : (a.m:ℝ) + a.r < (n:ℝ)*1000000000000000000 := by exact_mod_cast hn
  have h' := (abs_le.mp hx).2
  norm_num [grid] at h'
  linarith only [h, h']

theorem absolute {n : ℤ} (hx : Fits a x)
    (hn : (a.m.natAbs:ℤ)+a.r < n*1000000000000000000) :
    |x| < (n:ℝ)/1000000000000 := by
  rw [Int.natCast_natAbs] at hn
  rw [abs_lt]
  constructor
  · have hm : (-n)*1000000000000000000 < a.m - a.r := by linarith [neg_le_abs a.m]
    have ht := hx.lower hm
    rw [Int.cast_neg, neg_div] at ht
    exact ht
  · exact hx.upper (by linarith [le_abs_self a.m])

end Fits

private theorem fit_recip {x : ℝ} (h : 0 < x) (a : Box)
    (hl : ((a.m:ℝ)-a.r)*x ≤ (grid:ℝ)) (hu : (grid:ℝ) ≤ ((a.m:ℝ)+a.r)*x) :
    Fits a (1/x) := by
  rw [Fits, abs_le, mul_one_div]
  exact ⟨by linarith only [(le_div_iff₀ h).mpr hl], by linarith only [(div_le_iff₀ h).mpr hu]⟩

structure Valid (t : ℝ) : Prop where
  t0 : Fits input.t (realP t).t
  A : Fits input.A (realP t).A
  B : Fits input.B (realP t).B
  ia : Fits input.ia (realP t).ia
  ib : Fits input.ib (realP t).ib

theorem valid {t : ℝ} (ht : Cubic t) : Valid t := by
  obtain ⟨hl, hu⟩ := cubic_bracket ht
  norm_num [grid] at hl hu
  constructor
  · norm_num [Fits, input, realP, grid, abs_le]
    constructor <;> linarith
  · norm_num [Fits, input, realP, grid, abs_le]
    constructor <;> linarith
  · norm_num [Fits, input, realP, grid, abs_le]
    constructor <;> linarith
  · apply fit_recip (x := (1+3*t)/4) <;> norm_num [input, grid] <;> linarith
  · apply fit_recip (x := (1-t)/4) <;> norm_num [input, grid] <;> linarith

theorem fit_k (t : ℝ) (n : ℤ) : Fits (input.k n) ((realP t).k n) := by
  simp [Fits, input, realP, mul_comm]
theorem fit_half (t : ℝ) : Fits input.half (realP t).half := by
  norm_num [Fits, input, realP, grid]
theorem fit_micro (t : ℝ) : Fits input.micro (realP t).micro := by
  norm_num [Fits, input, realP, grid]
theorem fit_fine (t : ℝ) : Fits input.fine (realP t).fine := by
  norm_num [Fits, input, realP, grid]

theorem fit_prob (h : Valid t) (i : Site) :
    Fits (prob input i) (prob (realP t) i) := by
  unfold prob
  split
  · exact h.A
  · exact h.B

theorem fit_invp (h : Valid t) (i : Site) :
    Fits (invp input i) (invp (realP t) i) := by
  unfold invp
  split
  · exact h.ia
  · exact h.ib

def Agree (a : Rows Box) (x : Rows ℝ) := ∀ h i j, Fits (a h i j) (x h i j)

private theorem fit_W {a b d e : Box} {x z r m : ℝ}
    (hx : Fits a x) (hz : Fits b z) (hr : Fits d r) (hm : Fits e m) (i j : Site) :
    Fits (W input a b d e i j) (W (realP t) x z r m i j) := by
  have hy := (hr.sub hx).sub (hz.add hz)
  have hh := (((hm.mul (fit_half t)).sub hr).mul (fit_half t)).sub hz
  fin_cases i <;> fin_cases j <;> first | exact hx | exact hy | exact hz | exact hh

theorem agree_witness (t : ℝ) : Agree (witness input) (witness (realP t)) := by
  have f (n : ℤ) := (fit_k t n).mul (fit_micro t)
  intro h i j
  match h with
  | 0 => exact fit_W (f (-8180)) (f 32356) (f 333370) (f 1000000) i j
  | 1 => exact fit_W (f (-1670)) (f 1) (f (-2169)) (f 0) i j
  | 2 => exact fit_W (f (-43)) (f 21) (f (-58)) (f 152) i j
  | 3 => exact fit_W (f (-1)) (f 1) (f 6) (f 25) i j
  | _+4 => exact fit_k t 0

theorem agree_col (h : Valid t) (u : Fin 10) :
    Agree (proj input (col input u)) (proj (realP t) (col (realP t) u)) := by
  have f (i : Fin 10) : Fits (col input u i) (col (realP t) u i) :=
    (fit_k t _).mul (fit_fine t)
  intro k i j
  match k with
  | 0 => exact fit_W (f 0) (f 1) (f 2) (f 9) i j
  | 1 => exact fit_W (f 3) (f 4) (f 5) (fit_k t 0) i j
  | 2 =>
    let l := fun {R} [Mul R] [Sub R] (p : Params R) (v : V R) =>
      ![v 6, v 6, v 7*p.half-v 6, v 7*p.half-v 6]
    have g (a : Site) : Fits (l input (col input u) a) (l (realP t) (col (realP t) u) a) := by
      have b := ((f 7).mul (fit_half t)).sub (f 6)
      fin_cases a <;> first | exact f 6 | exact b
    exact (((g i).mul (fit_prob h j)).add ((g j).mul (fit_prob h i))).sub
      (((f 7).mul (fit_prob h i)).mul (fit_prob h j))
  | 3 => exact ((f 8).mul (fit_prob h i)).mul (fit_prob h j)
  | _+4 => exact fit_k t 0

private theorem fit_coeff (h : Valid t) (n : ℕ) {f : ℕ → Box} {g : ℕ → ℝ}
    (a : ∀ i, Fits (f i) (g i)) : Fits (coeff input n f) (coeff (realP t) n g) := by
  have u := h.A.mul ((fit_k t 1).sub h.A)
  have v := h.t0.mul h.t0
  have b := fit_k t ((n*(n-1)/2 : ℕ) : ℤ)
  have c := fit_k t ((n*(n-1)*(n-2)/6 : ℕ) : ℤ)
  exact (v.mul v).mul ((((a 0).add (((fit_k t n).mul u).mul (a 1))).add
    (((b.mul u).mul u).mul (a 2))).add ((((c.mul u).mul u).mul u).mul (a 3)))

namespace Agree

variable {a b : Rows Box} {x y : Rows ℝ}

theorem ell_fit (ha : Agree a x) (k : ℕ) (i : Site) :
    Fits (ell (a k) i) (ell (x k) i) := Fits.sum (ha k i)
theorem mass_fit (ha : Agree a x) (k : ℕ) :
    Fits (mass (a k)) (mass (x k)) := Fits.sum (ha.ell_fit k)
theorem q_fit (ha : Agree a x) (h : Valid t) (k : ℕ) (i : Site) :
    Fits (q input (a k) i) (q (realP t) (x k) i) :=
  (ha k i 0).sub (h.A.mul (ha.ell_fit k i))
theorem J_fit (ha : Agree a x) (h : Valid t) (k : ℕ) :
    Fits (J input (a k)) (J (realP t) (x k)) :=
  (fit_k t 2).mul ((ha.ell_fit k 0).sub (h.A.mul (ha.mass_fit k)))
theorem K_fit (ha : Agree a x) (h : Valid t) (k : ℕ) :
    Fits (K input (a k)) (K (realP t) (x k)) :=
  ((ha k 0 0).sub (((fit_k t 2).mul h.A).mul (ha.ell_fit k 0))).add
    ((h.A.mul h.A).mul (ha.mass_fit k))

theorem lam_fit (ha : Agree a x) (hb : Agree b y) (h : Valid t) (n : ℕ) :
    Fits (lam input n a b) (lam (realP t) n x y) := by
  unfold lam
  apply fit_coeff h
  intro k
  apply Fits.sum
  intro i
  apply Fits.sum
  intro j
  exact (((ha k i j).mul (hb k i j)).mul (fit_invp h i)).mul (fit_invp h j)

theorem d_fit (ha : Agree a x) (hb : Agree b y) (h : Valid t) (n : ℕ) :
    Fits (d input n a b) (d (realP t) n x y) := by
  unfold d
  apply fit_coeff h
  intro k
  apply Fits.sum
  intro i
  apply Fits.sum
  intro j
  exact (((ha k i j).mul (hb k (swap i) (swap j))).mul (fit_invp h i)).mul (fit_invp h j)

theorem c_fit (ha : Agree a x) (hb : Agree b y) (h : Valid t) (n : ℕ) :
    Fits (c input n a b) (c (realP t) n x y) := by
  unfold c
  apply fit_coeff h
  intro k
  apply Fits.sum
  intro i
  exact (((((ha.ell_fit k i).mul (hb.ell_fit k i)).add
    ((ha.q_fit h k i).mul (hb.ell_fit (k+1) i))).add
    ((ha.ell_fit (k+1) i).mul (hb.q_fit h k i))).add
    ((ha.q_fit h (k+1) i).mul (hb.q_fit h (k+1) i))).mul (fit_invp h i)

theorem e_fit (ha : Agree a x) (hb : Agree b y) (h : Valid t) (n : ℕ) :
    Fits (e input n a b) (e (realP t) n x y) := by
  unfold e
  apply fit_coeff h
  intro k
  exact (((((((((ha.mass_fit k).mul (hb.mass_fit k)).add
    ((ha.J_fit h k).mul (hb.mass_fit (k+1)))).add
    ((ha.mass_fit (k+1)).mul (hb.J_fit h k))).add
    ((ha.K_fit h k).mul (hb.mass_fit (k+2)))).add
    ((ha.mass_fit (k+2)).mul (hb.K_fit h k))).add
    ((ha.J_fit h (k+1)).mul (hb.J_fit h (k+1)))).add
    ((ha.K_fit h (k+1)).mul (hb.J_fit h (k+2)))).add
    ((ha.J_fit h (k+2)).mul (hb.K_fit h (k+1)))).add
    ((ha.K_fit h (k+2)).mul (hb.K_fit h (k+2)))

end Agree

theorem fit_term (h : Valid t) (i j : Fin 10) :
    Fits (term i j) (score (realP t) (col (realP t) i) (col (realP t) j)) := by
  have a := agree_col h i
  have b := agree_col h j
  have m := ((fit_k t (basis i 9)).mul (fit_fine t)).mul
    ((fit_k t (basis j 9)).mul (fit_fine t))
  have v := h.t0.mul h.t0
  have w := (a.e_fit b h 137).sub ((v.mul v).mul m)
  have l := (fit_k t 1000).mul ((a.lam_fit b h 137).sub m)
  have dd := (fit_k t 2).mul ((a.d_fit b h 137).sub (v.mul m))
  have cc := (fit_k t 270).mul ((a.c_fit b h 137).sub (v.mul m))
  exact (l.add ((fit_k t 694).mul (dd.add ((fit_k t 201).mul w)))).add
    ((fit_k t 129).mul (cc.add ((fit_k t 9045).mul w)))

/-- The mixed coefficient is symmetric because the label swap preserves p. -/
private theorem swap_sum (f : Site → ℝ) : sum4 (fun i => f (swap i)) = sum4 f := by
  change f 0 + f 2 + f 1 + f 3 = f 0 + f 1 + f 2 + f 3
  ring

private theorem d_sym (p : Params ℝ) (n : ℕ) (x y : Rows ℝ) : d p n x y = d p n y x := by
  have hs (i : Site) : swap (swap i) = i := by fin_cases i <;> rfl
  have hi (i : Site) : invp p (swap i) = invp p i := by fin_cases i <;> rfl
  apply congrArg (coeff p (n-2))
  funext h
  let f := fun i j => x h i j*y h (swap i) (swap j)*invp p i*invp p j
  calc
    _ = sum4 (fun i => sum4 (fun j => f (swap i) (swap j))) := by
      have h1 : sum4 (fun i => sum4 (fun j => f (swap i) (swap j))) =
          sum4 (fun i => sum4 (f (swap i))) :=
        congrArg sum4 (funext fun i => swap_sum (f (swap i)))
      exact (h1.trans (swap_sum (fun i => sum4 (f i)))).symm
    _ = _ := by
      apply congrArg sum4
      funext i
      apply congrArg sum4
      funext j
      simp only [f, hs, hi]
      ring

theorem score_symmetric (p : Params ℝ) (x y : V ℝ) : score p x y = score p y x := by
  have hl (a b : Rows ℝ) : lam p 137 a b = lam p 137 b a := by
    apply congrArg (coeff p (137-2))
    funext h
    apply congrArg sum4
    funext i
    apply congrArg sum4
    funext j
    ring
  have hc (a b : Rows ℝ) : c p 137 a b = c p 137 b a := by
    apply congrArg (coeff p (137-3))
    funext h
    apply congrArg sum4
    funext i
    ring
  have he (a b : Rows ℝ) : e p 137 a b = e p 137 b a := by
    apply congrArg (coeff p (137-4))
    funext h
    ring
  simp only [score]
  rw [hl (proj p x) (proj p y), d_sym p 137 (proj p x) (proj p y),
    hc (proj p x) (proj p y), he (proj p x) (proj p y), mul_comm (x 9) (y 9)]

/-! ## The bilinear expansion of the projected score -/

abbrev Idx := Fin 10

def Lin (u : V ℝ) (x : ℝ) (a : V ℝ) : Prop := x = ∑ i, u i * a i
def Quad (u : V ℝ) (x : ℝ) (a : Idx → V ℝ) : Prop :=
  x = ∑ i, ∑ j, u i*u j*a i j

namespace Lin

variable {u a b : V ℝ} {x y : ℝ}

theorem add (hx : Lin u x a) (hy : Lin u y b) :
    Lin u (x+y) (fun i => a i + b i) := by
  rw [Lin, show x = _ from hx, show y = _ from hy]
  simp only [mul_add, Finset.sum_add_distrib]

theorem sub (hx : Lin u x a) (hy : Lin u y b) :
    Lin u (x-y) (fun i => a i - b i) := by
  rw [Lin, show x = _ from hx, show y = _ from hy]
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem scale (hx : Lin u x a) (c : ℝ) :
    Lin u (x*c) (fun i => a i*c) := by
  rw [Lin, show x = _ from hx, Finset.sum_mul]
  simp only [mul_assoc]

theorem left (c : ℝ) (hx : Lin u x a) :
    Lin u (c*x) (fun i => c*a i) := by
  simpa only [mul_comm c] using hx.scale c

theorem sum {f : Site → ℝ} {g : Idx → Site → ℝ} (h : ∀ i, Lin u (f i) (fun k => g k i)) :
    Lin u (sum4 f) (fun k => sum4 (g k)) :=
  (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem pair (hx : Lin u x a) (hy : Lin u y b) :
    Quad u (x*y) (fun i j => a i*b j) := by
  rw [Quad, show x = _ from hx, show y = _ from hy, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Lin

namespace Quad

variable {u : V ℝ} {a b : Idx → V ℝ} {x y : ℝ}

theorem add (hx : Quad u x a) (hy : Quad u y b) :
    Quad u (x+y) (fun i j => a i j + b i j) := by
  rw [Quad, show x = _ from hx, show y = _ from hy]
  simp only [mul_add, Finset.sum_add_distrib]

theorem sub (hx : Quad u x a) (hy : Quad u y b) :
    Quad u (x-y) (fun i j => a i j - b i j) := by
  rw [Quad, show x = _ from hx, show y = _ from hy]
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem scale (hx : Quad u x a) (c : ℝ) :
    Quad u (x*c) (fun i j => a i j*c) := by
  rw [Quad, show x = _ from hx]
  simp only [Finset.sum_mul, mul_assoc]

theorem left (c : ℝ) (hx : Quad u x a) :
    Quad u (c*x) (fun i j => c*a i j) := by
  simpa only [mul_comm c] using hx.scale c

theorem sum {f : Site → ℝ} {g : Idx → Idx → Site → ℝ}
    (h : ∀ i, Quad u (f i) (fun j k => g j k i)) :
    Quad u (sum4 f) (fun j k => sum4 (g j k)) :=
  (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem coeff_sum (p : Params ℝ) (n : ℕ) {f : ℕ → ℝ} {g : Idx → Idx → ℕ → ℝ}
    (a : ∀ i, Quad u (f i) (fun j k => g j k i)) :
    Quad u (coeff p n f) (fun j k => coeff p n (g j k)) := by
  let v := p.A * (p.k 1 - p.A)
  let b := p.k ((n*(n-1)/2 : ℕ) : ℤ)
  let c := p.k ((n*(n-1)*(n-2)/6 : ℕ) : ℤ)
  exact Quad.left (p.t*p.t*(p.t*p.t))
    ((((a 0).add (Quad.left (p.k n*v) (a 1))).add
      (Quad.left (b*v*v) (a 2))).add (Quad.left (c*v*v*v) (a 3)))

end Quad

def comb (t : ℝ) (u : V ℝ) : V ℝ := fun i => ∑ k, u k*col (realP t) k i

def Span (u : V ℝ) (x : Rows ℝ) (a : Idx → Rows ℝ) :=
  ∀ h i j, Lin u (x h i j) (fun k => a k h i j)

private theorem span_W {u a b d e : V ℝ} {x z r m : ℝ} (p : Params ℝ)
    (hx : Lin u x a) (hz : Lin u z b) (hr : Lin u r d) (hm : Lin u m e) (i j : Site) :
    Lin u (W p x z r m i j) (fun k => W p (a k) (b k) (d k) (e k) i j) := by
  have hy := (hr.sub hx).sub (hz.add hz)
  have hh := (((hm.scale p.half).sub hr).scale p.half).sub hz
  fin_cases i <;> fin_cases j <;> first | exact hx | exact hy | exact hz | exact hh

private theorem span_proj (t : ℝ) (u : V ℝ) :
    Span u (proj (realP t) (comb t u)) (fun i => proj (realP t) (col (realP t) i)) := by
  let p := realP t
  have f (i : Idx) : Lin u (comb t u i) (fun j => col p j i) := rfl
  have z : Lin u (p.k 0) (fun _ => p.k 0) := by simp [p, realP, Lin]
  intro k i j
  match k with
  | 0 => exact span_W p (f 0) (f 1) (f 2) (f 9) i j
  | 1 => exact span_W p (f 3) (f 4) (f 5) z i j
  | 2 =>
    let l := fun (v : V ℝ) => ![v 6, v 6, v 7*p.half-v 6, v 7*p.half-v 6]
    have g (a : Site) : Lin u (l (comb t u) a) (fun b => l (col p b) a) := by
      have b := ((f 7).scale p.half).sub (f 6)
      fin_cases a <;> first | exact f 6 | exact b
    exact (((g i).scale (prob p j)).add ((g j).scale (prob p i))).sub
      (((f 7).scale (prob p i)).scale (prob p j))
  | 3 => exact ((f 8).scale (prob p i)).scale (prob p j)
  | _+4 => exact z

namespace Span

variable {u : V ℝ} {a : Idx → Rows ℝ} {x : Rows ℝ}

theorem ell_lin (h : Span u x a) (k : ℕ) (i : Site) :
    Lin u (ell (x k) i) (fun j => ell (a j k) i) := by
  unfold ell
  apply Lin.sum
  exact h k i

theorem mass_lin (h : Span u x a) (k : ℕ) :
    Lin u (mass (x k)) (fun j => mass (a j k)) := by
  unfold mass
  apply Lin.sum
  exact h.ell_lin k

theorem q_lin (h : Span u x a) (p : Params ℝ) (k : ℕ) (i : Site) :
    Lin u (q p (x k) i) (fun j => q p (a j k) i) :=
  (h k i 0).sub (Lin.left p.A (h.ell_lin k i))

theorem J_lin (h : Span u x a) (p : Params ℝ) (k : ℕ) :
    Lin u (J p (x k)) (fun j => J p (a j k)) :=
  Lin.left (p.k 2) ((h.ell_lin k 0).sub (Lin.left p.A (h.mass_lin k)))

theorem K_lin (h : Span u x a) (p : Params ℝ) (k : ℕ) :
    Lin u (K p (x k)) (fun j => K p (a j k)) :=
  ((h k 0 0).sub (Lin.left (p.k 2*p.A) (h.ell_lin k 0))).add
    (Lin.left (p.A*p.A) (h.mass_lin k))

theorem lam_quad (h : Span u x a) (p : Params ℝ) (n : ℕ) :
    Quad u (lam p n x x) (fun i j => lam p n (a i) (a j)) := by
  unfold lam
  apply Quad.coeff_sum
  intro k
  apply Quad.sum
  intro i
  apply Quad.sum
  intro j
  exact (((h k i j).pair (h k i j)).scale (invp p i)).scale (invp p j)

theorem d_quad (h : Span u x a) (p : Params ℝ) (n : ℕ) :
    Quad u (d p n x x) (fun i j => d p n (a i) (a j)) := by
  unfold d
  apply Quad.coeff_sum
  intro k
  apply Quad.sum
  intro i
  apply Quad.sum
  intro j
  exact (((h k i j).pair (h k (swap i) (swap j))).scale (invp p i)).scale (invp p j)

theorem c_quad (h : Span u x a) (p : Params ℝ) (n : ℕ) :
    Quad u (c p n x x) (fun i j => c p n (a i) (a j)) := by
  unfold c
  apply Quad.coeff_sum
  intro k
  apply Quad.sum
  intro i
  exact (((((h.ell_lin k i).pair (h.ell_lin k i)).add
    ((h.q_lin p k i).pair (h.ell_lin (k+1) i))).add
    ((h.ell_lin (k+1) i).pair (h.q_lin p k i))).add
    ((h.q_lin p (k+1) i).pair (h.q_lin p (k+1) i))).scale (invp p i)

theorem e_quad (h : Span u x a) (p : Params ℝ) (n : ℕ) :
    Quad u (e p n x x) (fun i j => e p n (a i) (a j)) := by
  unfold e
  apply Quad.coeff_sum
  intro k
  exact (((((((((h.mass_lin k).pair (h.mass_lin k)).add
    ((h.J_lin p k).pair (h.mass_lin (k+1)))).add
    ((h.mass_lin (k+1)).pair (h.J_lin p k))).add
    ((h.K_lin p k).pair (h.mass_lin (k+2)))).add
    ((h.mass_lin (k+2)).pair (h.K_lin p k))).add
    ((h.J_lin p (k+1)).pair (h.J_lin p (k+1)))).add
    ((h.K_lin p (k+1)).pair (h.J_lin p (k+2)))).add
    ((h.J_lin p (k+2)).pair (h.K_lin p (k+1)))).add
    ((h.K_lin p (k+2)).pair (h.K_lin p (k+2)))

end Span

theorem score_expand (t : ℝ) (u : V ℝ) :
    score (realP t) (comb t u) (comb t u) =
      ∑ i, ∑ j, u i * u j * score (realP t) (col (realP t) i) (col (realP t) j) := by
  let p := realP t
  have h := span_proj t u
  have b : Lin u (comb t u 9) (fun i => col p i 9) := rfl
  have m := b.pair b
  let v := p.t*p.t
  have w := (h.e_quad p 137).sub (Quad.left (v*v) m)
  have l := Quad.left (p.k 1000) ((h.lam_quad p 137).sub m)
  have dd := Quad.left (p.k 2) ((h.d_quad p 137).sub (Quad.left v m))
  have cc := Quad.left (p.k 270) ((h.c_quad p 137).sub (Quad.left v m))
  exact (l.add (Quad.left (p.k 694) (dd.add (Quad.left (p.k 201) w)))).add
    (Quad.left (p.k 129) (cc.add (Quad.left (p.k 9045) w)))

/-! ## Positive definiteness after a rational change of basis -/

private theorem triangular : ∀ i j : Idx, j < i → basis j i = 0 := by decide +kernel

private theorem diag : ∀ i : Idx, basis i i = 1000000000000000000 := by decide +kernel

private theorem col_diag (t : ℝ) (i : Idx) : col (realP t) i i = 1 := by
  norm_num [col, realP, diag]

private theorem col_zero (t : ℝ) {i j : Idx} (h : j < i) : col (realP t) j i = 0 := by
  norm_num [col, realP, triangular i j h]

theorem comb_last (t : ℝ) (u : V ℝ) : comb t u 9 = u 9 := by
  unfold comb
  rw [Finset.sum_eq_single 9]
  · rw [col_diag, mul_one]
  · intro i _ hi
    have h : i < 9 := by omega
    rw [col_zero t h, mul_zero]
  · simp

theorem comb_surjective (t : ℝ) : Function.Surjective (comb t) := by
  let B : Matrix Idx Idx ℝ := Matrix.of fun i j => col (realP t) j i
  have hb : B.BlockTriangular id := by
    intro i j hij
    exact col_zero t hij
  have hd : B.det = 1 := by
    rw [Matrix.det_of_upperTriangular hb]
    simp [B, col_diag]
  have hs : Function.Surjective B.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det B).mpr (by rw [hd]; exact isUnit_one))
  intro x
  obtain ⟨u, hu⟩ := hs x
  refine ⟨u, ?_⟩
  rw [← hu]
  funext i
  simp only [comb, Matrix.mulVec, dotProduct, B, Matrix.of_apply, mul_comm]

private theorem dominant (a : Idx → V ℝ)
    (hd : ∀ i, 13382/1000000 < a i i)
    (ho : ∀ i j, i ≠ j → |a i j| < 1/100000000) (u : V ℝ) :
    133818/10000000 * (∑ i, u i ^ 2) ≤ ∑ i, ∑ j, u i * u j * a i j := by
  let D : ℝ := 13382/1000000
  let δ : ℝ := 1/100000000
  have bd (i j : Idx) :
      (if i = j then D*u i^2 else 0) - δ*u i^2 - δ*u j^2 ≤ u i*u j*a i j := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      have hh := mul_le_mul_of_nonneg_left (hd i).le (sq_nonneg (u i))
      unfold D δ
      nlinarith only [hh, sq_nonneg (u i)]
    · rw [if_neg h]
      have hab : |u i * u j| ≤ u i^2 + u j^2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (u i + u j), sq_nonneg (u i - u j)]
      have hh := mul_le_mul hab (ho i j h).le (abs_nonneg _) (by positivity)
      rw [← abs_mul] at hh
      unfold δ
      linarith only [(abs_le.mp hh).1]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => bd i j
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.mul_sum] at h
  apply le_trans _ h
  unfold D δ
  apply le_of_eq
  ring

private theorem term_diag (h : Valid t) (hc : ∀ i j : Idx, i ≤ j → test i j = true) (i : Idx) :
    13382/1000000 < score (realP t) (col (realP t) i) (col (realP t) i) := by
  have h' := hc i i le_rfl
  rw [test, if_pos rfl, Above] at h'
  exact lt_of_eq_of_lt (by norm_num)
    ((fit_term h i i).lower (n := 13382000000) (of_decide_eq_true h'))

private theorem term_off (h : Valid t) (hc : ∀ i j : Idx, i ≤ j → test i j = true)
    (i j : Idx) (hij : i ≠ j) :
    |score (realP t) (col (realP t) i) (col (realP t) j)| < 1/100000000 := by
  have one (a b : Idx) (hab : a < b) :
      |score (realP t) (col (realP t) a) (col (realP t) b)| < 1/100000000 := by
    have h' := hc a b hab.le
    rw [test, if_neg hab.ne, Small] at h'
    exact lt_of_lt_of_eq ((fit_term h a b).absolute (n := 10000) (of_decide_eq_true h'))
      (by norm_num)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact one i j hlt
  · rw [score_symmetric]
    exact one j i hlt

private theorem score_lower_of_cert (ht : Cubic t) (hc : ∀ i j : Idx, i ≤ j → test i j = true)
    (x : V ℝ) (hx : x 9 = 1) :
    1338/100000 < score (realP t) x x := by
  obtain ⟨u, rfl⟩ := comb_surjective t x
  rw [comb_last] at hx
  have hs : 1 ≤ ∑ i, u i^2 := by
    have h' := Finset.single_le_sum (f := fun i => u i^2)
      (fun i _ => sq_nonneg (u i)) (Finset.mem_univ (9 : Idx))
    simpa only [hx, one_pow] using h'
  rw [score_expand]
  have h := valid ht
  exact lt_of_lt_of_le (by linarith only [hs])
    (dominant (fun i j => score (realP t) (col (realP t) i) (col (realP t) j))
      (term_diag h hc) (term_off h hc) u)

/-! ## The two finite-length certificates at the cubic endpoint -/

/-- The displayed 136-site witness has mean one and vanishing first inactive mass. -/
theorem witness_mass (t : ℝ) :
    mass (witness (realP t) 0) = 1 ∧ mass (witness (realP t) 1) = 0 := by
  simp only [witness, mass_W]
  norm_num [realP]

/-- The four adjusted coefficients in the 136-site construction. -/
theorem certificate136 (ht : Cubic t) :
    2457/1000000000 < eps (realP t) ∧ eps (realP t) < 2458/1000000000 ∧
    adjLam (realP t) + 4*|adjD (realP t)| + 268*|adjC (realP t)| < 999967/1000000 := by
  obtain ⟨a,b,f,g,k⟩ := cert136
  have h := valid ht
  have w := agree_witness t
  have v := h.t0.mul h.t0
  have z : Fits (eps input) (eps (realP t)) := (w.e_fit w h 136).sub (v.mul v)
  have l : Fits (adjLam input) (adjLam (realP t)) :=
    (w.lam_fit w h 136).add ((fit_k t 67).mul z)
  have dd : Fits (adjD input) (adjD (realP t)) :=
    ((w.d_fit w h 136).sub v).add ((fit_k t 67).mul z)
  have cc : Fits (adjC input) (adjC (realP t)) :=
    ((w.c_fit w h 136).sub v).add ((fit_k t 33).mul z)
  have h1 := z.lower (n := 2457000) (of_decide_eq_true a)
  have h2 := z.upper (n := 2458000) (of_decide_eq_true b)
  have h3 := l.upper (n := 999922838000) (of_decide_eq_true f)
  have h4 := dd.absolute (n := 2232000) (of_decide_eq_true g)
  have h5 := cc.absolute (n := 129000) (of_decide_eq_true k)
  norm_num at h1 h2 h3 h4 h5
  exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3,h4,h5]⟩

/-- Cauchy–Schwarz on the 136 incidence sums, in real coordinates. -/
theorem incidence136 {ι : Type} [Fintype ι] (v : Fin 136 → ι → ℝ) :
    (∑ a, (∑ i, v i a)^2) ≤ 136 * ∑ i, ∑ a, (v i a)^2 := by
  rw [Finset.sum_comm (f := fun i a => (v i a)^2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  let m := (∑ i, v i a)/136
  have h : 0 ≤ ∑ i, ((v i a)^2 - 2*m*v i a + m^2) := by
    apply Finset.sum_nonneg
    intro i _
    nlinarith only [sq_nonneg (v i a - m)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  unfold m at h
  linarith only [h]

/-- Expectation of the difference of second moments against a unit vector.
The only operator estimates needed here are the supplied bounds on s-U and j
and the incidence inequality for s,j,r, as derived from `incidence136`. -/
theorem square136 (ht : Cubic t) {U s j r : ℝ}
    (hu : 0 ≤ U) (hs : |s-U| ≤ 4*U) (hj : |j| ≤ 268*U)
    (hi : 4*(s+j+r) ≤ 136*(2*s+j)) :
    let p := realP t
    let x := witness p
    (lam p 136 x x - 1)*U + (d p 136 x x - t^2)*(s-U) +
      (c p 136 x x - t^2)*j + eps p*r ≤ -(33/1000000)*U := by
  obtain ⟨he, _, hb⟩ := certificate136 ht
  have hr : r ≤ 67*s + 33*j := by linarith only [hi]
  have he' : 0 ≤ eps (realP t) := by linarith only [he]
  have re := mul_le_mul_of_nonneg_left hr he'
  have se : adjD (realP t)*(s-U) ≤ |adjD (realP t)| *(4*U) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have je : adjC (realP t)*j ≤ |adjC (realP t)| *(268*U) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
  have h := mul_le_mul_of_nonneg_right hb.le hu
  dsimp only
  have k (n : ℤ) : (realP t).k n = (n:ℝ) := rfl
  have tk : (realP t).t = t := rfl
  simp only [adjLam, adjD, adjC, k, tk, Int.cast_ofNat] at h se je
  linarith only [re, se, je, h]

/-- The weighted average of the three necessary tests, after the
degree-three projection. The last coordinate of x is the constant one. -/
def Q (t : ℝ) (x : V ℝ) :=
  let p := realP t
  let w := proj p x
  lam p 137 w w - 1 +
    694/1000 * (2*(d p 137 w w - t^2) + 201*(e p 137 w w - t^4)) +
    129/1000 * (270*(c p 137 w w - t^2) + 9045*(e p 137 w w - t^4))

theorem score_eq_Q (t : ℝ) (x : V ℝ) (hx : x 9 = 1) :
    score (realP t) x x = 1000*Q t x := by
  have k (n : ℤ) : (realP t).k n = (n:ℝ) := rfl
  have tk : (realP t).t = t := rfl
  simp only [score, Q, hx, k, tk, Int.cast_ofNat]
  ring

/-- A strict lower bound holds for every choice of the nine free real entries. -/
theorem positive137 (ht : Cubic t) (x : V ℝ) (hx : x 9 = 1) :
    1338/100000000 < Q t x := by
  have h := score_lower_of_cert ht cert137 x hx
  rw [score_eq_Q t x hx] at h
  linarith only [h]

/-- The single pair, the 68 disjoint singlets and the all-Z test cannot
simultaneously satisfy their necessary inequalities at length 137. -/
theorem obstruction137 (ht : Cubic t) (x : V ℝ) (hx : x 9 = 1) :
    let p := realP t
    let w := proj p x
    ¬(lam p 137 w w ≤ 1 ∧
      lam p 137 w w + 2*(d p 137 w w - t^2) + 201*(e p 137 w w - t^4) ≤ 1 ∧
      lam p 137 w w + 270*(c p 137 w w - t^2) + 9045*(e p 137 w w - t^4) ≤ 1) := by
  dsimp only
  rintro ⟨hl, hd, hc⟩
  have h := positive137 ht x hx
  unfold Q at h
  linarith only [h, hl, hd, hc]

end
end QubitCapacity.Boundary
