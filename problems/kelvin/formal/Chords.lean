import Std

/-!
# Six chords and sharp linear bounds on seven points

Write a,b,c for the three inner sites, x,y,z for the corresponding outer
sites, and g for the centroid.  Each pair is stored exactly once.  The
six-chord bound holds for arbitrary labels.  For optimality it suffices
to test fifteen binary cuts and six assignments with three labels.

All computations are in Lean's standard library over an arbitrary linearly
ordered commutative ring.  No enumeration of all partitions is needed.
-/

namespace Chords
open Lean.Grind

universe u v w

structure Seven (α : Type u) where
  a : α
  b : α
  c : α
  x : α
  y : α
  z : α
  g : α

inductive Edge
  | ab | ac | ax | ay | az | ag | bc | bx | by' | bz | bg
  | cx | cy | cz | cg | xy | xz | xg | yz | yg | zg
  deriving DecidableEq

abbrev Data (K : Type v) := Edge → K

def pairs {α : Type u} {K : Type v} (f : α → α → K) (u : Seven α) : Data K
  | .ab => f u.a u.b
  | .ac => f u.a u.c
  | .ax => f u.a u.x
  | .ay => f u.a u.y
  | .az => f u.a u.z
  | .ag => f u.a u.g
  | .bc => f u.b u.c
  | .bx => f u.b u.x
  | .by' => f u.b u.y
  | .bz => f u.b u.z
  | .bg => f u.b u.g
  | .cx => f u.c u.x
  | .cy => f u.c u.y
  | .cz => f u.c u.z
  | .cg => f u.c u.g
  | .xy => f u.x u.y
  | .xz => f u.x u.z
  | .xg => f u.x u.g
  | .yz => f u.y u.z
  | .yg => f u.y u.g
  | .zg => f u.z u.g

/-- The first three tests have a,b,c as middle points.
The last three have g as middle point. -/
inductive Chord
  | ma | mb | mc | gx | gy | gz
  deriving DecidableEq

def chords : List Chord := [.ma, .mb, .mc, .gx, .gy, .gz]

theorem chord_mem (i : Chord) : i ∈ chords := by cases i <;> decide

/-- The two short edges precede the long edge. -/
def chord : Chord → Edge × Edge × Edge
  | .ma => (.ay, .az, .yz)
  | .mb => (.bx, .bz, .xz)
  | .mc => (.cx, .cy, .xy)
  | .gx => (.xg, .ag, .ax)
  | .gy => (.yg, .bg, .by')
  | .gz => (.zg, .cg, .cz)

section Algebra
variable {K : Type v} [CommRing K]
variable {α : Type u} [DecidableEq α]

def total {ι : Type w} (f : ι → K) : List ι → K
  | [] => 0
  | j :: js => f j + total f js

def diff (K : Type v) [CommRing K] (a b : α) : K := if a = b then 0 else 1

def cut (K : Type v) [CommRing K] (u : Seven α) : Data K := pairs (diff K) u

def event (K : Type v) [CommRing K] (u : Seven α) : K :=
  if u.a ≠ u.b ∧ u.a ≠ u.c ∧ u.b ≠ u.c then 1 else 0

def surplus (d : Data K) (t : Edge × Edge × Edge) : K := d t.1 + d t.2.1 - d t.2.2

def test (d : Data K) (i : Chord) : K := surplus d (chord i)

def six (d : Data K) : K := total (test d) chords

def Balanced (d : Data K) : Prop := ∀ i, test d i = 0

theorem total_zero {ι : Type w} (f : ι → K) (js : List ι)
    (h : ∀ j, f j = 0) : total f js = 0 := by
  induction js with
  | nil => rfl
  | cons i is ih => rw [total, h, ih, Semiring.add_zero]

end Algebra

section Order
variable {K : Type v} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {ι : Type w} {α : Type u} [DecidableEq α]

omit [Std.LawfulOrderLT K] in
theorem total_mono (f g : ι → K) (js : List ι) (h : ∀ j, f j ≤ g j) :
    total f js ≤ total g js := by
  induction js with
  | nil => simp [total]
  | cons i is ih => exact OrderedAdd.add_le_add (h i) ih

omit [Std.LawfulOrderLT K] in
theorem total_nonneg (f : ι → K) (js : List ι) (h : ∀ j, 0 ≤ f j) :
    0 ≤ total f js := by
  have le := total_mono (fun _ => (0 : K)) f js h
  rw [total_zero _ _ (fun _ => rfl)] at le
  exact le

theorem le_total (f : ι → K) (js : List ι) (h : ∀ j, 0 ≤ f j) (i : ι)
    (hi : i ∈ js) : f i ≤ total f js := by
  induction js with
  | nil => exact (List.not_mem_nil hi).elim
  | cons j js ih =>
    rw [total]
    rcases List.mem_cons.mp hi with h' | h'
    · have := total_nonneg f js h
      grind
    · have := h j
      have := ih h'
      grind

theorem triangle (p q r : α) : 0 ≤ diff K p q + diff K q r - diff K p r := by
  unfold diff
  grind

theorem middle (p q r : α)
    (h : diff K p q + diff K q r - diff K p r < 1) : q = p ∨ q = r := by
  unfold diff at h
  grind

theorem test_nonneg (u : Seven α) (i : Chord) : 0 ≤ test (cut K u) i := by
  cases i <;> simp only [test, chord, surplus, cut, pairs, diff] <;> grind

/-- If all six triangle surpluses are below one, at least two of the
three inner labels coincide. -/
theorem collision (u : Seven α) (h : ∀ i, test (cut K u) i < 1) :
    u.a = u.b ∨ u.a = u.c ∨ u.b = u.c := by
  have ha := h .ma
  have hb := h .mb
  have hc := h .mc
  have hx := h .gx
  have hy := h .gy
  have hz := h .gz
  simp only [test, chord, surplus, cut, pairs] at ha hb hc hx hy hz
  have ea : u.a = u.y ∨ u.a = u.z := by unfold diff at ha; grind
  have eb : u.b = u.x ∨ u.b = u.z := by unfold diff at hb; grind
  have ec : u.c = u.x ∨ u.c = u.y := by unfold diff at hc; grind
  have ex : u.g = u.x ∨ u.g = u.a := by unfold diff at hx; grind
  have ey : u.g = u.y ∨ u.g = u.b := by unfold diff at hy; grind
  have ez : u.g = u.z ∨ u.g = u.c := by unfold diff at hz; grind
  grind only

/-- The six-chord inequality. No geometric assumption enters this theorem. -/
theorem six_chords (u : Seven α) : event K u ≤ six (cut K u) := by
  have nn := test_nonneg (K := K) u
  have hn := total_nonneg _ chords nn
  unfold six event
  split
  · rename_i distinct
    apply Std.not_lt.mp
    intro h
    have ht : ∀ i, test (cut K u) i < 1 := by
      intro i
      have := le_total _ chords nn i (chord_mem i)
      grind
    have := collision u ht
    grind
  · exact hn

end Order

/-! ## An explicit decomposition using fifteen cuts

The name of a split lists the sites on its side away from g.
The corresponding dual triangle gives twice its coefficient in
any data vector on which all six chord tests vanish.
-/

inductive Split
  | x | y | z | cy | cx | bz | bx | az | ay
  | cxy | bxz | ayz | bcx | acy | abz
  deriving DecidableEq

def splits : List Split :=
  [.x, .y, .z, .cy, .cx, .bz, .bx, .az, .ay, .cxy, .bxz, .ayz, .bcx, .acy, .abz]

theorem split_mem (s : Split) : s ∈ splits := by cases s <;> decide

def binary : Split → Seven Nat
  | .x   => ⟨0, 0, 0, 1, 0, 0, 0⟩
  | .y   => ⟨0, 0, 0, 0, 1, 0, 0⟩
  | .z   => ⟨0, 0, 0, 0, 0, 1, 0⟩
  | .cy  => ⟨0, 0, 1, 0, 1, 0, 0⟩
  | .cx  => ⟨0, 0, 1, 1, 0, 0, 0⟩
  | .bz  => ⟨0, 1, 0, 0, 0, 1, 0⟩
  | .bx  => ⟨0, 1, 0, 1, 0, 0, 0⟩
  | .az  => ⟨1, 0, 0, 0, 0, 1, 0⟩
  | .ay  => ⟨1, 0, 0, 0, 1, 0, 0⟩
  | .cxy => ⟨0, 0, 1, 1, 1, 0, 0⟩
  | .bxz => ⟨0, 1, 0, 1, 0, 1, 0⟩
  | .ayz => ⟨1, 0, 0, 0, 1, 1, 0⟩
  | .bcx => ⟨0, 1, 1, 1, 0, 0, 0⟩
  | .acy => ⟨1, 0, 1, 0, 1, 0, 0⟩
  | .abz => ⟨1, 1, 0, 0, 0, 1, 0⟩

def triangleEdges : Split → Edge × Edge × Edge
  | .x   => (.bx, .cx, .bc)
  | .y   => (.ay, .cy, .ac)
  | .z   => (.az, .bz, .ab)
  | .cy  => (.ac, .cx, .ax)
  | .cx  => (.bc, .cy, .by')
  | .bz  => (.ab, .bx, .ax)
  | .bx  => (.bc, .bz, .cz)
  | .az  => (.ab, .ay, .by')
  | .ay  => (.ac, .az, .cz)
  | .cxy => (.xg, .yg, .xy)
  | .bxz => (.xg, .zg, .xz)
  | .ayz => (.yg, .zg, .yz)
  | .bcx => (.bg, .cg, .bc)
  | .acy => (.ag, .cg, .ac)
  | .abz => (.ag, .bg, .ab)

/-- Each of these has three distinct inner labels and exactly one nonzero test. -/
def witness : Chord → Seven Nat
  | .ma => ⟨0, 1, 2, 2, 2, 1, 2⟩
  | .mb => ⟨0, 1, 2, 2, 0, 0, 0⟩
  | .mc => ⟨0, 1, 2, 1, 0, 1, 1⟩
  | .gx => ⟨0, 1, 2, 2, 0, 1, 1⟩
  | .gy => ⟨0, 1, 2, 2, 0, 1, 2⟩
  | .gz => ⟨0, 1, 2, 2, 0, 1, 0⟩

section Algebra
variable {K : Type v} [CommRing K] {ι : Type w}

def dual (d : Data K) (s : Split) : K := surplus d (triangleEdges s)

theorem binary_event (K : Type v) [CommRing K] (s : Split) : event K (binary s) = 0 := by
  cases s <;> rfl

theorem witness_event (K : Type v) [CommRing K] (i : Chord) : event K (witness i) = 1 := by
  cases i <;> rfl

theorem witness_test (K : Type v) [CommRing K] (i j : Chord) :
    test (cut K (witness i)) j = if i = j then 1 else 0 := by
  cases i <;> cases j <;>
    simp [test, surplus, chord, cut, pairs, diff, witness] <;> grind

/-- Sums of scaled edge vectors, calculated separately at each edge. -/
def combination (js : List ι) (w : ι → K) (d : ι → Data K) : Data K :=
  fun e => total (fun j => w j * d j e) js

/-- A linear functional on the twenty-one coordinates. -/
structure Linear (B : Data K → K) : Prop where
  add : ∀ d e : Data K, B (fun p => d p + e p) = B d + B e
  scale : ∀ (a : K) (d : Data K), B (fun p => a * d p) = a * B d

theorem Linear.zero {B : Data K → K} (h : Linear B) : B (fun _ => 0) = 0 := by
  simpa only [Semiring.zero_mul] using h.scale 0 (fun _ => 0)

theorem Linear.sub {B : Data K → K} (h : Linear B) (d e : Data K) :
    B (fun p => d p - e p) = B d - B e := by
  have neg := h.scale (-1) e
  rw [show (fun p => d p - e p) = (fun p => d p + (-1) * e p) from by
    funext p; grind, h.add, neg]
  grind

theorem Linear.combination {B : Data K → K} (h : Linear B)
    (js : List ι) (w : ι → K) (d : ι → Data K) :
    B (Chords.combination js w d) = total (fun j => w j * B (d j)) js := by
  induction js with
  | nil => exact h.zero
  | cons i is ih =>
    change B (fun p => w i * d i p + Chords.combination is w d p) =
      w i * B (d i) + total _ is
    rw [h.add, h.scale, ih]

theorem test_linear (K : Type v) [CommRing K] (i : Chord) :
    Linear (fun d : Data K => test d i) := by
  constructor
  · intro d e
    simp only [test, surplus]
    grind
  · intro a d
    simp only [test, surplus]
    grind

def weighted (w : Chord → K) (d : Data K) : K :=
  total (fun i => w i * test d i) chords

private theorem zero_plus (x : K) : 0 + x = x := by grind

theorem weighted_witness (w : Chord → K) (i : Chord) :
    weighted w (cut K (witness i)) = w i := by
  cases i <;> simp [weighted, chords, total, witness_test,
    Semiring.mul_zero, Semiring.mul_one, Semiring.add_zero, zero_plus]

/-- Removing one multiple of each witness puts arbitrary pair data
in the common kernel of the six tests. -/
def remainder (d : Data K) : Data K :=
  fun e => d e - combination chords (test d) (fun i => cut K (witness i)) e

theorem balanced_remainder (d : Data K) : Balanced (remainder d) := by
  intro i
  have hl := test_linear K i
  unfold remainder
  have h₁ := hl.sub d (combination chords (test d) (fun j => cut K (witness j)))
  have h₂ := hl.combination chords (test d) (fun j => cut K (witness j))
  rw [h₁, h₂]
  cases i <;> simp [chords, total, witness_test, Semiring.mul_zero, Semiring.mul_one,
    Semiring.add_zero, zero_plus] <;> grind

set_option maxHeartbeats 3000000 in
/-- Twice any balanced vector is the sum of the fifteen cuts
weighted by the corresponding triangle surpluses. -/
theorem expand (d : Data K) (h : Balanced d) :
    combination splits (dual d) (fun j => cut K (binary j)) = fun p => d p + d p := by
  have ha := h .ma
  have hb := h .mb
  have hc := h .mc
  have hx := h .gx
  have hy := h .gy
  have hz := h .gz
  simp only [test, surplus, chord] at ha hb hc hx hy hz
  funext p
  cases p <;>
    simp [combination, splits, total, binary, cut, pairs, diff, dual, triangleEdges,
      surplus, Semiring.mul_zero, Semiring.mul_one, Semiring.add_zero,
      zero_plus] <;> grind

end Algebra

/-! ## Optimality with no symmetry assumption -/

section Optimality
variable {K : Type v} [CommRing K] [LE K] [LT K]
variable {B : Data K → K} {lengths : Data K}

/-- Each coefficient in the expansion of the reference lengths is strictly positive. -/
def Strict (d : Data K) : Prop := ∀ s, 0 < dual d s

/-- The only labelings used to constrain the competing functional. -/
structure Probes (B : Data K → K) : Prop where
  binary_bound : ∀ s, 0 ≤ B (cut K (binary s))
  witness_bound : ∀ i, 1 ≤ B (cut K (witness i))

omit [LT K] in
theorem probes_of_majorant (h : ∀ u : Seven Nat, event K u ≤ B (cut K u)) : Probes B := by
  constructor
  · intro s
    have h' := h (binary s)
    rw [binary_event] at h'
    exact h'
  · intro i
    have h' := h (witness i)
    rw [witness_event] at h'
    exact h'

variable [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- A nonnegative sum can vanish only when each term vanishes.
Here all fifteen coefficients are positive. -/
theorem kill_binary (hb : Linear B) (hp : Probes B)
    (hbal : Balanced lengths) (hs : Strict lengths) (hc : B lengths = 0) :
    ∀ s, B (cut K (binary s)) = 0 := by
  let terms := fun s => dual lengths s * B (cut K (binary s))
  have eq := hb.combination splits (dual lengths) (fun s => cut K (binary s))
  rw [expand lengths hbal, hb.add, hc, Semiring.add_zero] at eq
  have hsum : total terms splits = 0 := eq.symm
  have nn : ∀ s, 0 ≤ terms s := by
    intro s
    have pos := hs s
    exact OrderedRing.mul_nonneg (by grind) (hp.binary_bound s)
  intro s
  have small := le_total terms splits nn s (split_mem s)
  rw [hsum] at small
  have nonneg := hp.binary_bound s
  by_cases h : B (cut K (binary s)) = 0
  · exact h
  · have pos : 0 < B (cut K (binary s)) := by grind
    have bad : 0 < terms s := OrderedRing.mul_pos (hs s) pos
    grind

theorem kill_balanced (hb : Linear B) (hk : ∀ s, B (cut K (binary s)) = 0)
    (d : Data K) (h : Balanced d) : B d = 0 := by
  have eq := hb.combination splits (dual d) (fun s => cut K (binary s))
  rw [expand d h, hb.add] at eq
  rw [total_zero _ _ (by intro i; rw [hk i, Semiring.mul_zero])] at eq
  grind

def coefficients (B : Data K → K) : Chord → K := fun i => B (cut K (witness i))

/-- The weights are determined by the six single-failure assignments. -/
theorem representation (hb : Linear B)
    (hk : ∀ s, B (cut K (binary s)) = 0) (d : Data K) :
    B d = weighted (coefficients B) d := by
  have h := kill_balanced hb hk _ (balanced_remainder d)
  unfold remainder at h
  rw [hb.sub, hb.combination] at h
  unfold weighted coefficients
  rw [show (fun i => B (cut K (witness i)) * test d i) =
          (fun i => test d i * B (cut K (witness i))) from by funext i; grind]
  grind

theorem optimal_of_probes (hb : Linear B) (hp : Probes B)
    (hbal : Balanced lengths) (hs : Strict lengths) (hc : B lengths = 0) :
    (∀ i, 1 ≤ coefficients B i) ∧ (∀ d, B d = weighted (coefficients B) d) :=
  ⟨hp.witness_bound, representation hb (kill_binary hb hp hbal hs hc)⟩

theorem weighted_ge (w : Chord → K) (hw : ∀ i, 1 ≤ w i) (d : Data K)
    (hd : ∀ i, 0 ≤ test d i) : six d ≤ weighted w d := by
  apply total_mono
  intro i
  have h := OrderedRing.mul_le_mul_of_nonneg_right (hw i) (hd i)
  rw [Semiring.one_mul] at h
  exact h

theorem weighted_le (w : Chord → K) (hw : ∀ i, 1 ≤ w i) (d : Data K)
    (hd : ∀ i, test d i ≤ 0) : weighted w d ≤ six d := by
  apply total_mono
  intro i
  have n := hd i
  have h := OrderedRing.mul_le_mul_of_nonneg_right (hw i)
    (show 0 ≤ -(test d i) by grind)
  rw [Semiring.one_mul, Ring.mul_neg] at h
  grind

/-- On every labeling, including those using more than three distinct labels,
the six-chord functional is pointwise least. -/
theorem optimal {α : Type u} [DecidableEq α] (hb : Linear B)
    (hmaj : ∀ u : Seven Nat, event K u ≤ B (cut K u))
    (hbal : Balanced lengths) (hs : Strict lengths) (hc : B lengths = 0) (u : Seven α) :
    event K u ≤ six (cut K u) ∧ six (cut K u) ≤ B (cut K u) := by
  obtain ⟨hw, repr⟩ := optimal_of_probes hb (probes_of_majorant hmaj) hbal hs hc
  rw [repr (cut K u)]
  exact ⟨six_chords u, weighted_ge _ hw _ (test_nonneg u)⟩

/-- The comparison reverses on data with nonpositive chord surpluses.
This includes any transformation superadditive on the six length pairs. -/
theorem reverse_comparison (hb : Linear B) (hp : Probes B)
    (hbal : Balanced lengths) (hs : Strict lengths) (hc : B lengths = 0)
    (d : Data K) (hd : ∀ i, test d i ≤ 0) : B d ≤ six d := by
  obtain ⟨hw, repr⟩ := optimal_of_probes hb hp hbal hs hc
  rw [repr d]
  exact weighted_le _ hw d hd

end Optimality


/-! ## Euclidean geometry in Gram coordinates

The affine embedding sends (u,v) to an origin plus u times one vector
and v times another.  Their squared lengths and scalar product are A,C
and B, respectively.  The reference points below have the medians
and midpoints of the six-chord construction.  The determinant condition
is exactly the nondegeneracy of the Gram matrix for independent vectors.
-/

section Geometry
variable {K : Type v} [CommRing K]

def sites (K : Type v) [CommRing K] : Seven (K × K) :=
  ⟨(0, 0), (3, 0), (0, 3), (3, 3), (-3, 3), (3, -3), (1, 1)⟩

def squared (A B C : K) : Data K :=
  pairs (fun p q =>
    A * (p.1 - q.1) ^ 2 + 2 * B * (p.1 - q.1) * (p.2 - q.2) +
    C * (p.2 - q.2) ^ 2) (sites K)

def ratio (K : Type v) [CommRing K] : Chord → K
  | .ma | .mb | .mc => 1
  | .gx | .gy | .gz => 2

theorem chord_squares (A B C : K) (i : Chord) :
    let d := squared A B C
    let t := chord i
    let r := ratio K i
    d t.1 = r * r * d t.2.1 ∧ d t.2.2 = (r + 1) * (r + 1) * d t.2.1 := by
  cases i <;> simp only [ratio, chord, squared, pairs, sites] <;> grind

def discriminant (q : Data K) (t : Edge × Edge × Edge) : K :=
  4 * q t.1 * q t.2.1 -
    (q t.2.2 - q t.1 - q t.2.1) * (q t.2.2 - q t.1 - q t.2.1)

/-- Four times the square of the two-dimensional determinant of
the two side vectors in the integer reference triangle. -/
def areaFactor (K : Type v) [CommRing K] : Split → K
  | .bcx | .acy | .abz => 36
  | .cxy | .bxz | .ayz => 576
  | _ => 324

set_option maxHeartbeats 1800000 in
theorem triangle_discriminant (A B C : K) (s : Split) :
    discriminant (squared A B C) (triangleEdges s) = areaFactor K s * (A * C - B * B) := by
  cases s <;> simp only [discriminant, triangleEdges, areaFactor, squared, pairs, sites] <;>
    grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

private theorem square_mono {x y : K} (hx : 0 ≤ x) (le : x ≤ y) : x * x ≤ y * y := by
  have l := OrderedRing.mul_le_mul_of_nonneg_left le hx
  have r := OrderedRing.mul_le_mul_of_nonneg_right le (show 0 ≤ y by grind)
  grind

private theorem square_lt {x y : K} (hx : 0 ≤ x) (lt : x < y) : x * x < y * y := by
  have l := OrderedRing.mul_le_mul_of_nonneg_left (show x ≤ y by grind) hx
  have r := OrderedRing.mul_lt_mul_of_pos_right lt (show 0 < y by grind)
  grind

private theorem eq_root {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x = y * y) : x = y := by
  have l : ¬ x < y := fun lt => (show False from by have := square_lt hx lt; grind)
  have r : ¬ y < x := fun lt => (show False from by have := square_lt hy lt; grind)
  grind

private theorem zero_surplus {x y z r : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hr : 0 ≤ r) (hx2 : x * x = r * r * (y * y))
    (hz2 : z * z = (r + 1) * (r + 1) * (y * y)) : x + y - z = 0 := by
  have xeq : x = r * y := eq_root hx (OrderedRing.mul_nonneg hr hy) (by rw [hx2]; grind)
  have p : 0 ≤ r + 1 := by grind
  have zeq : z = (r + 1) * y := eq_root hz (OrderedRing.mul_nonneg p hy) (by rw [hz2]; grind)
  rw [xeq, zeq]
  grind

private theorem strict_surplus {x y z : K} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < 4 * (x * x) * (y * y) -
      (z * z - x * x - y * y) * (z * z - x * x - y * y)) : 0 < x + y - z := by
  apply Std.not_le.mp
  intro le
  have s := square_mono (show 0 ≤ x + y by grind) (show x + y ≤ z by grind)
  rw [show (x + y) * (x + y) = x * x + y * y + (x * y + x * y) from by grind] at s
  have xy := OrderedRing.mul_nonneg hx hy
  have t := square_mono (show 0 ≤ x * y + x * y by grind)
    (show x * y + x * y ≤ z * z - x * x - y * y by grind)
  rw [show (x * y + x * y) * (x * y + x * y) = 4 * (x * x) * (y * y) from by grind] at t
  grind

/-- Exact Gram input for the Euclidean distances of the seven sites.
The six equalities and fifteen strict inequalities are conclusions. -/
structure Euclidean (d : Data K) (A B C : K) : Prop where
  nonneg : ∀ p, 0 ≤ d p
  square : ∀ p, d p * d p = squared A B C p
  det : 0 < A * C - B * B

theorem Euclidean.balanced {d : Data K} {A B C : K} (h : Euclidean d A B C) :
    Balanced d := by
  intro i
  have hr : 0 ≤ ratio K i := by cases i <;> simp only [ratio] <;> grind
  have e := chord_squares A B C i
  apply zero_surplus (h.nonneg _) (h.nonneg _) (h.nonneg _) hr
  · rw [h.square, h.square]
    exact e.1
  · rw [h.square, h.square]
    exact e.2

theorem Euclidean.strict {d : Data K} {A B C : K} (h : Euclidean d A B C) : Strict d := by
  intro s
  have hp : 0 < areaFactor K s := by cases s <;> simp only [areaFactor] <;> grind
  have e := OrderedRing.mul_pos hp h.det
  rw [← triangle_discriminant] at e
  unfold discriminant at e
  unfold dual surplus
  apply strict_surplus (h.nonneg _) (h.nonneg _)
  simp only [h.square]
  exact e

/-- The seven-point theorem in Gram coordinates. It suffices to test
the twenty-one explicit labelings on a proposed functional. -/
theorem euclidean_optimal {d : Data K} {A B C : K} (geometry : Euclidean d A B C)
    (F : Data K → K) (linear : Linear F) (checks : Probes F) (cancel : F d = 0) :
    (∀ i, 1 ≤ coefficients F i) ∧
    (∀ v, F v = weighted (coefficients F) v) :=
  optimal_of_probes linear checks geometry.balanced geometry.strict cancel

end Geometry

/-! ## The exact class of majorants and the scope of sharpness -/

section Functionals
variable {K : Type v} [CommRing K] {ι : Type w}

private theorem sum_linear (js : List ι) (F : ι → Data K → K) (h : ∀ i, Linear (F i)) :
    Linear (fun d => total (fun i => F i d) js) := by
  induction js with
  | nil =>
    constructor
    · intro d e
      exact (Semiring.add_zero 0).symm
    · intro a d
      exact (Semiring.mul_zero a).symm
  | cons j js ih =>
    constructor
    · intro d e
      have eq := ih.add d e
      simp only [total, (h j).add]
      rw [eq]
      grind
    · intro a d
      have eq := ih.scale a d
      simp only [total, (h j).scale]
      rw [eq]
      grind

theorem six_linear (K : Type v) [CommRing K] : Linear (six (K := K)) :=
  sum_linear chords (fun i d => test d i) (test_linear K)

theorem six_zero {d : Data K} (h : Balanced d) : six d = 0 :=
  total_zero (test d) chords h

def edges : List Edge :=
  [.ab, .ac, .ax, .ay, .az, .ag, .bc, .bx, .by', .bz, .bg, .cx, .cy,
   .cz, .cg, .xy, .xz, .xg, .yz, .yg, .zg]

/-- The coefficient array can have either sign and need not respect
any permutation of the seven sites. -/
def pairing (b d : Data K) : K := total (fun e => b e * d e) edges

theorem pairing_linear (b : Data K) : Linear (pairing b) := by
  apply sum_linear edges (fun e d => b e * d e)
  intro e
  constructor
  · intro x y
    grind
  · intro t x
    grind

theorem unique_weights (F : Data K → K) (w : Chord → K)
    (repr : ∀ d, F d = weighted w d) : coefficients F = w := by
  funext i
  unfold coefficients
  rw [repr, weighted_witness]

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Equivalence for arbitrary coefficients on the twenty-one unordered pairs.
The zero first-order cost is required at just one nondegenerate triangle. -/
theorem classification {d : Data K} {A B C : K} (geo : Euclidean d A B C) (b : Data K) :
    (pairing b d = 0 ∧ ∀ u : Seven Nat, event K u ≤ pairing b (cut K u)) ↔
    ∃ w : Chord → K, (∀ i, 1 ≤ w i) ∧ (∀ v, pairing b v = weighted w v) := by
  constructor
  · rintro ⟨cancel, major⟩
    exact ⟨_, euclidean_optimal geo _ (pairing_linear b) (probes_of_majorant major) cancel⟩
  · rintro ⟨w, hw, repr⟩
    constructor
    · rw [repr]
      unfold weighted
      exact total_zero _ _ (by intro i; rw [geo.balanced i, Semiring.mul_zero])
    · intro u
      rw [repr]
      have lower := six_chords (K := K) u
      have upper := weighted_ge w hw _ (test_nonneg u)
      grind

/-- Increasing the six coefficients cannot improve the upper estimate
on a superadditive transform of the six chord lengths. -/
theorem superadditive_comparison {d : Data K} {A B C : K} (geo : Euclidean d A B C)
    (F : Data K → K) (linear : Linear F) (checks : Probes F) (cancel : F d = 0)
    (f : K → K) (superadd : ∀ x y, 0 ≤ x → 0 ≤ y → f x + f y ≤ f (x + y)) :
    F (fun e => f (d e)) ≤ six (fun e => f (d e)) := by
  apply reverse_comparison linear checks geo.balanced geo.strict cancel
  intro i
  have h := geo.balanced i
  unfold test surplus at h ⊢
  have eq : d (chord i).2.2 = d (chord i).1 + d (chord i).2.1 := by grind
  have le := superadd _ _ (geo.nonneg (chord i).1) (geo.nonneg (chord i).2.1)
  change f (d (chord i).1) + f (d (chord i).2.1) - f (d (chord i).2.2) ≤ 0
  rw [eq]
  grind

end Functionals

/-! ## Direct planar interpretation of the Gram hypotheses

Use a as origin o and write b = o + 3u and c = o + 3v.
Independence of u,v is the ordinary nonzero two-by-two determinant.
The other four sites are fixed by the centroid and midpoint equations.
-/

section Plane
variable {K : Type v} [CommRing K]

def embed (o u v p : K × K) : K × K :=
  (o.1 + p.1 * u.1 + p.2 * v.1, o.2 + p.1 * u.2 + p.2 * v.2)

def planarSquare (o u v p q : K × K) : K :=
  ((embed o u v p).1 - (embed o u v q).1) ^ 2 +
  ((embed o u v p).2 - (embed o u v q).2) ^ 2

def dot (u v : K × K) : K := u.1 * v.1 + u.2 * v.2

theorem gram_formula (o u v : K × K) :
    pairs (planarSquare o u v) (sites K) = squared (dot u u) (dot u v) (dot v v) := by
  unfold squared
  apply congrArg (fun f => pairs f (sites K))
  funext p q
  simp only [planarSquare, embed, dot]
  grind

/-- In each coordinate the origin drops out of the three midpoint and
three centroid equations. -/
theorem incidence (o u v : K) :
    let p := fun q : K × K => o + q.1 * u + q.2 * v
    let s := sites K
    p s.a + p s.b + p s.c = 3 * p s.g ∧
    p s.x + 2 * p s.a = 3 * p s.g ∧ p s.y + 2 * p s.b = 3 * p s.g ∧
    p s.z + 2 * p s.c = 3 * p s.g ∧
    p s.y + p s.z = 2 * p s.a ∧ p s.x + p s.z = 2 * p s.b ∧
    p s.x + p s.y = 2 * p s.c := by
  simp only [sites]
  grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem planar_geometry (o u v : K × K) (independent : u.1 * v.2 ≠ u.2 * v.1)
    (d : Data K) (nonneg : ∀ e, 0 ≤ d e)
    (distances : ∀ e, d e * d e = pairs (planarSquare o u v) (sites K) e) :
    Euclidean d (dot u u) (dot u v) (dot v v) := by
  constructor
  · exact nonneg
  · intro e
    rw [distances, gram_formula]
  · let t := u.1 * v.2 - u.2 * v.1
    have nz : t ≠ 0 := by unfold t; grind
    have det : dot u u * dot v v - dot u v * dot u v = t * t := by
      unfold t dot
      grind
    rw [det]
    by_cases pos : 0 < t
    · exact OrderedRing.mul_pos pos pos
    · have neg : 0 < -t := by grind
      have h := OrderedRing.mul_pos neg neg
      rw [show -t * -t = t * t from by grind] at h
      exact h

/-- A coordinate form requiring only ordinary nonnegative distances
and a nonzero two-dimensional determinant. -/
theorem planar_classification (o u v : K × K) (independent : u.1 * v.2 ≠ u.2 * v.1)
    (d : Data K) (nonneg : ∀ e, 0 ≤ d e)
    (distances : ∀ e, d e * d e = pairs (planarSquare o u v) (sites K) e) (b : Data K) :
    (pairing b d = 0 ∧ ∀ l : Seven Nat, event K l ≤ pairing b (cut K l)) ↔
    ∃ w : Chord → K, (∀ i, 1 ≤ w i) ∧ (∀ r, pairing b r = weighted w r) :=
  classification (planar_geometry o u v independent d nonneg distances) b

end Plane

/-! ## A rational nondegenerate example

The inner triangle has sides 68, 85 and 87. Its three medians have
lengths 127/2, 131/2 and 79. All twenty-one distances are rational.
-/
def rationalLengths : Data Rat
  | .ab => 68
  | .ac => 85
  | .ax => 127
  | .ay | .az | .bc => 87
  | .ag => 127 / 3
  | .bx | .bz => 85
  | .by' => 131
  | .bg => 131 / 3
  | .cx | .cy => 68
  | .cz => 158
  | .cg => 158 / 3
  | .xy => 136
  | .xz => 170
  | .xg => 254 / 3
  | .yz => 174
  | .yg => 262 / 3
  | .zg => 316 / 3

theorem rational_geometry : Euclidean rationalLengths (4624 / 9) (2140 / 9) (7225 / 9) := by
  constructor
  · intro e
    cases e <;> decide +kernel
  · intro e
    cases e <;> decide +kernel
  · decide +kernel

end Chords

#print axioms Chords.six_chords
#print axioms Chords.expand
#print axioms Chords.balanced_remainder
#print axioms Chords.optimal_of_probes
#print axioms Chords.optimal
#print axioms Chords.reverse_comparison
#print axioms Chords.Euclidean.balanced
#print axioms Chords.Euclidean.strict
#print axioms Chords.euclidean_optimal
#print axioms Chords.six_linear
#print axioms Chords.six_zero
#print axioms Chords.pairing_linear
#print axioms Chords.unique_weights
#print axioms Chords.classification
#print axioms Chords.superadditive_comparison
#print axioms Chords.gram_formula
#print axioms Chords.incidence
#print axioms Chords.planar_geometry
#print axioms Chords.planar_classification
#print axioms Chords.rational_geometry
