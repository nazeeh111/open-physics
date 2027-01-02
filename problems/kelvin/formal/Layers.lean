import Std

/-!
# Gaussian layers and exponential clocks

This file proves the finite algebra of the layer allocation in
`transport.tex` and the mixed gain in `radialmap.tex`. All layer sums
are over explicit lists. A repeated index counts with its multiplicity.
The inequalities work in any linearly ordered commutative ring, so
they also apply in ordered fields without having to round quotients.

The Gaussian representation, rearrangement inequalities, enclosure of
the integrals and geometric deficit remain analytic or numerical inputs.
-/

namespace Layers
open Lean.Grind
open OrderedRing

universe u v w z
variable {K : Type u} [CommRing K] {ι : Type v} {κ : Type w} {τ : Type z}

def total (is : List ι) (f : ι → K) := (is.map f).sum

private theorem same (is : List ι) {f g : ι → K}
    (h : ∀ i, i ∈ is → f i = g i) : total is f = total is g :=
  congrArg List.sum (List.map_congr_left h)

private theorem plus (is : List ι) (f g : ι → K) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

private theorem factor (is : List ι) (a : K) (f : ι → K) :
    total is (fun i => a * f i) = a * total is f := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

private theorem factorRight (is : List ι) (a : K) (f : ι → K) :
    total is (fun i => f i * a) = total is f * a := by
  rw [CommRing.mul_comm (total is f), ← factor]
  exact same is (fun _ _ => CommRing.mul_comm _ _)

private theorem zero (is : List ι) : total is (fun _ => (0 : K)) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

private theorem swap (is : List ι) (js : List κ) (f : ι → κ → K) :
    total is (fun i => total js (f i)) =
      total js (fun j => total is (fun i => f i j)) := by
  induction is with
  | nil => exact (zero (K := K) js).symm
  | cons i is ih =>
    change total js (f i) + total is (fun a => total js (f a)) =
      total js (fun j => f i j + total is (fun a => f a j))
    rw [plus, ih]

/-- A rate is a mixture of the layer values g on a given time row. -/
def rate (js : List κ) (A : ι → κ → K) (g : κ → K) (i : ι) : K :=
  total js (fun j => A i j * g j)

def column (is : List ι) (A : ι → κ → K) (j : κ) : K :=
  total is (fun i => A i j)

/-- The first conclusion gives unit instantaneous mass. The second
gives the correct marginal even when the columns are not balanced.
The common time-stratum weight can be applied to both sides. -/
theorem conservation (is : List ι) (js : List κ) (A : ι → κ → K)
    (hr : ∀ i, i ∈ is → total js (A i) = 1) :
    (∀ i, i ∈ is → rate js A (fun _ => 1) i = 1) ∧
    (∀ g : κ → K, total is (rate js A g) =
      total js (fun j => column is A j * g j)) := by
  constructor
  · intro i hi
    unfold rate
    simp only [Semiring.mul_one]
    exact hr i hi
  · intro g
    unfold rate
    rw [swap]
    exact same js (fun j _ => factorRight is (g j) (fun i => A i j))

theorem balanced (is : List ι) (js : List κ) (A : ι → κ → K)
    (hr : ∀ i, i ∈ is → total js (A i) = 1)
    (hc : ∀ j, j ∈ js → column is A j = 1) (g : κ → K) :
    total is (rate js A g) = total js g := by
  rw [(conservation is js A hr).2 g]
  apply same
  intro j hj
  rw [hc j hj, Semiring.one_mul]

def pairs (js : List κ) (d : κ → κ → K) :=
  total js (fun j => total js (d j))

/-- Expand a product of two mixtures, retaining both off-diagonal orders. -/
theorem product (js : List κ) (b g h : κ → K) :
    total js (fun j => b j * g j) * total js (fun j => b j * h j) =
      pairs js (fun j k => (b j * b k) * (g j * h k)) := by
  unfold pairs
  rw [← factorRight]
  apply same
  intro j _
  rw [← factor]
  exact same js (fun k _ => by grind)

def weight (ts : List τ) (w : τ → K) (b : τ → κ → K) (j k : κ) :=
  total ts (fun t => w t * (b t j * b t k))

def quadratic (js : List κ) (b : κ → K) (d : κ → κ → K) :=
  pairs js (fun j k => b j * b k * d j k)

private theorem transpose (ts : List τ) (js : List κ) (F : τ → κ → κ → K) :
    total ts (fun t => pairs js (F t)) =
      pairs js (fun j k => total ts (fun t => F t j k)) := by
  unfold pairs
  rw [swap]
  exact same js (fun j _ => swap ts js (fun t k => F t j k))

theorem collect (ts : List τ) (js : List κ) (w : τ → K)
    (b : τ → κ → K) (d : κ → κ → K) :
    total ts (fun t => w t * quadratic js (b t) d) =
      pairs js (fun j k => weight ts w b j k * d j k) := by
  let F := fun t j k => w t * (b t j * b t k) * d j k
  calc
    _ = total ts (fun t => pairs js (F t)) := by
      apply same
      intro t _
      unfold quadratic pairs
      rw [← factor]
      apply same
      intro j _
      rw [← factor]
      exact same js (fun k _ => by unfold F; grind)
    _ = _ := by
      rw [transpose]
      exact same js (fun j _ => same js
        (fun k _ => factorRight ts (d j k) (fun t => w t * (b t j * b t k))))

section Ordered
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [Std.LawfulOrderLT K] in
private theorem mono (is : List ι) {f g : ι → K}
    (h : ∀ i, i ∈ is → f i ≤ g i) : total is f ≤ total is g := by
  induction is with
  | nil => exact Std.le_refl _
  | cons i is ih =>
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hi := h i (List.mem_cons_self ..)
    simp only [total, List.map_cons, List.sum_cons] at *
    exact OrderedAdd.add_le_add hi ht

/-- The column extrema bound a nonnegative profile against the
undeformed sum. No column normalization is imposed in this estimate. -/
theorem envelope (is : List ι) (js : List κ) (A : ι → κ → K)
    (hr : ∀ i, i ∈ is → total js (A i) = 1) {l u : K}
    (hc : ∀ j, j ∈ js → l ≤ column is A j ∧ column is A j ≤ u)
    (g : κ → K) (hg : ∀ j, j ∈ js → 0 ≤ g j) :
    l * total js g ≤ total is (rate js A g) ∧
    total is (rate js A g) ≤ u * total js g := by
  rw [(conservation is js A hr).2 g, ← factor, ← factor]
  exact ⟨mono js (fun j h => mul_le_mul_of_nonneg_right (hc j h).1 (hg j h)),
    mono js (fun j h => mul_le_mul_of_nonneg_right (hc j h).2 (hg j h))⟩

private theorem prod_mono {a b c d : K} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ c) (hcd : c ≤ d) : a*c ≤ b*d :=
  Std.le_trans (mul_le_mul_of_nonneg_right hab hc)
    (mul_le_mul_of_nonneg_left hcd (Std.le_trans ha hab))

/-- Lower estimates of the exponential bin weights and cumulative
hazards propagate to every entry of the mixed matrix. -/
theorem weight_mono (ts : List τ) {w₀ w : τ → K} {b₀ b : τ → κ → K}
    (hw : ∀ t, t ∈ ts → 0 ≤ w₀ t ∧ w₀ t ≤ w t)
    (hb : ∀ t, t ∈ ts → ∀ j, 0 ≤ b₀ t j ∧ b₀ t j ≤ b t j)
    (j k : κ) : weight ts w₀ b₀ j k ≤ weight ts w b j k := by
  apply mono
  intro t ht
  obtain ⟨wpos,wle⟩ := hw t ht
  obtain ⟨jpos,jle⟩ := hb t ht j
  obtain ⟨kpos,kle⟩ := hb t ht k
  exact prod_mono wpos wle (mul_nonneg jpos kpos) (prod_mono jpos jle kpos kle)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- A lower bound on the smaller triangle suffices for all ordered
pairs, including both copies of an off-diagonal contribution. -/
theorem triangle (ts : List τ) (js : List Nat) (w : τ → K)
    (b : τ → Nat → K) (W : K)
    (h : ∀ j, j ∈ js → ∀ k, k ∈ js → k ≤ j → W ≤ weight ts w b j k)
    (j : Nat) (hj : j ∈ js) (k : Nat) (hk : k ∈ js) :
    W ≤ weight ts w b j k := by
  rcases Nat.le_total k j with u|u
  · exact h j hj k hk u
  · have eq : weight ts w b j k = weight ts w b k j :=
      same ts (fun _ _ => by grind)
    rw [eq]
    exact h k hk j hj u

/-- Entrywise nonnegativity is essential. Positive semidefiniteness
of the deficit matrix would not justify this step. -/
theorem contraction (js : List κ) (A D : κ → κ → K) (W : K)
    (hw : ∀ j, j ∈ js → ∀ k, k ∈ js → W ≤ A j k)
    (hd : ∀ j, j ∈ js → ∀ k, k ∈ js → 0 ≤ D j k) :
    W * pairs js D ≤ pairs js (fun j k => A j k * D j k) := by
  unfold pairs
  rw [← factor]
  apply mono
  intro j hj
  rw [← factor]
  exact mono js (fun k hk => mul_le_mul_of_nonneg_right (hw j hj k hk) (hd j hj k hk))

/-- In the application nrm is 1/N² and shrink is (159/160)⁵.
The comparison of Gaussian kernels supplies hδ and the mixed
rearrangement inequalities supply hd. -/
theorem mixed_gain (ts : List τ) (js : List κ) (w : τ → K)
    (b : τ → κ → K) (D : κ → κ → K) (W nrm shrink δ : K)
    (hw : ∀ j, j ∈ js → ∀ k, k ∈ js → W ≤ weight ts w b j k)
    (hd : ∀ j, j ∈ js → ∀ k, k ∈ js → 0 ≤ D j k)
    (hW : 0 ≤ W) (hn : 0 ≤ nrm) (hδ : shrink*δ ≤ nrm*pairs js D) :
    W*shrink*δ ≤ nrm*total ts (fun t => w t * quadratic js (b t) D) := by
  rw [collect]
  have h := mul_le_mul_of_nonneg_left (contraction js (weight ts w b) D W hw hd) hn
  rw [Semiring.mul_assoc W shrink δ]
  rw [show nrm*(W*pairs js D)=W*(nrm*pairs js D) by grind] at h
  exact Std.le_trans (mul_le_mul_of_nonneg_left hδ hW) h

/-- A row of nonnegative weights with sum one preserves both endpoints
of a pointwise bound on the layer probabilities. -/
theorem rate_range (js : List κ) (A : ι → κ → K) (g : κ → K) (i : ι)
    (hr : total js (A i) = 1)
    (hp : ∀ j, j ∈ js → 0 ≤ A i j)
    (hg : ∀ j, j ∈ js → 0 ≤ g j ∧ g j ≤ 1) :
    0 ≤ rate js A g i ∧ rate js A g i ≤ 1 := by
  unfold rate
  constructor
  · rw [← zero (K := K) js]
    exact mono js (fun j hj => mul_nonneg (hp j hj) (hg j hj).1)
  · rw [← hr]
    apply mono
    intro j hj
    have h := mul_le_mul_of_nonneg_left (hg j hj).2 (hp j hj)
    rw [Semiring.mul_one] at h
    exact h

/-- Apply the lower triangle from gain.py directly. Rows of the
time allocation need not satisfy any independence condition. -/
theorem certified_gain (ts : List τ) (js : List Nat)
    (w₀ w : τ → K) (b₀ b : τ → Nat → K) (D : Nat → Nat → K)
    (W nrm shrink δ : K)
    (hw : ∀ t, t ∈ ts → 0 ≤ w₀ t ∧ w₀ t ≤ w t)
    (hb : ∀ t, t ∈ ts → ∀ j, 0 ≤ b₀ t j ∧ b₀ t j ≤ b t j)
    (hmin : ∀ j, j ∈ js → ∀ k, k ∈ js → k ≤ j → W ≤ weight ts w₀ b₀ j k)
    (hd : ∀ j, j ∈ js → ∀ k, k ∈ js → 0 ≤ D j k)
    (hW : 0 ≤ W) (hn : 0 ≤ nrm) (hδ : shrink*δ ≤ nrm*pairs js D) :
    W*shrink*δ ≤ nrm*total ts (fun t => w t * quadratic js (b t) D) := by
  refine mixed_gain ts js w b D W nrm shrink δ ?_ hd hW hn hδ
  intro j hj k hk
  exact Std.le_trans (triangle ts js w₀ b₀ W hmin j hj k hk) (weight_mono ts hw hb j k)

/-- Cancelling the first moments leaves the gain in the quadratic
interaction. The two residual scores can have either sign. -/
theorem cancel (v a b l r i j c : K) (first : l = v*r)
    (residual : v*(b-c*(r-j)) ≤ a-c*(l-i)) :
    c*(v*j-i) ≤ a-v*b := by
  rw [first] at residual
  grind

/-! In the radial and clock sums a signed multiplier times an interval
requires its upper endpoint if the multiplier is negative. -/
section Chords
variable [DecidableLE K]

def lower (x lo hi : K) : K := if 0 ≤ x then lo*x else hi*x
def upper (x lo hi : K) : K := if 0 ≤ x then hi*x else lo*x

private theorem lower_mul {lo hi t : K} (h : lo ≤ t ∧ t ≤ hi) (x : K) :
    lower x lo hi ≤ t*x := by
  unfold lower
  split
  · exact mul_le_mul_of_nonneg_right h.1 (by assumption)
  · exact mul_le_mul_of_nonpos_right h.2 (by grind)

private theorem upper_mul {lo hi t : K} (h : lo ≤ t ∧ t ≤ hi) (x : K) :
    t*x ≤ upper x lo hi := by
  unfold upper
  split
  · exact mul_le_mul_of_nonneg_right h.2 (by assumption)
  · exact mul_le_mul_of_nonpos_right h.1 (by grind)

private theorem lower_bound {lo hi t x y : K} (h : lo ≤ t ∧ t ≤ hi)
    (ht : 0 ≤ t) (hx : x ≤ y) : lower x lo hi ≤ t*y :=
  Std.le_trans (lower_mul h x) (mul_le_mul_of_nonneg_left hx ht)

def clip (V x : K) : K := if x ≤ 0 then 0 else if V ≤ x then V else x

/-- Clipping the enclosed right weight to [0,V] is safe in both
directions. The score may decrease along the panel. -/
theorem radial (V x lo hi a b A B : K) (hv : 0 ≤ x ∧ x ≤ V)
    (hx : lo ≤ x ∧ x ≤ hi) (ha : a ≤ A) (hb : b ≤ B) :
    V*a + lower (b-a) (clip V lo) (clip V hi) ≤ (V-x)*A + x*B := by
  have hc : clip V lo ≤ x ∧ x ≤ clip V hi := by unfold clip; grind
  have hw := lower_mul hc (b-a)
  have hl := mul_le_mul_of_nonneg_left ha (show 0 ≤ V-x by grind)
  have hr := mul_le_mul_of_nonneg_left hb hv.1
  grind

/-- The two time-chord endpoints and their weighted sum may all have
different signs. Here z is exp(-duration), t is exp(-start), and
b is the exponential mean over the time interval. -/
theorem clock (t tl th z zl zh b bl bh p q P Q : K)
    (ht : tl ≤ t ∧ t ≤ th) (ht₀ : 0 ≤ t)
    (hz : zl ≤ z ∧ z ≤ zh) (hb : bl ≤ b ∧ b ≤ bh)
    (h₀ : bh ≤ 1) (h₁ : zh ≤ bl) (hp : p ≤ P) (hq : q ≤ Q) :
    lower (lower p (1-bh) (1-bl) + lower q (bl-zh) (bh-zl)) tl th
      ≤ t*((1-b)*P+(b-z)*Q) := by
  apply lower_bound ht ht₀
  apply OrderedAdd.add_le_add
  · exact lower_bound (by grind) (by grind) hp
  · exact lower_bound (by grind) (by grind) hq

/-- Radial stretch cost. A chord with slope d and intercept e is
integrated using the trace a+2b. Only the trace coefficient is
assumed nonnegative. -/
theorem cost (a b value d e trace lo hi : K) (h : value ≤ d*a+e*b)
    (hd : 0 ≤ d) (ht : a+2*b ≤ trace) (hb : lo ≤ b ∧ b ≤ hi) :
    value ≤ d*trace + upper (e-2*d) lo hi := by
  have h₁ := mul_le_mul_of_nonneg_left ht hd
  have h₂ := upper_mul hb (e-2*d)
  grind

end Chords

/-! ## Consequences of the two certificates

The reported lower values of W come from the full integer output of
gain.py. Keep all 12 decimal places for the final comparison. The
hypotheses express the analytic transfer after clearing denominators.
-/

def gainNumerator (K : Type u) [CommRing K] : K := 712 * 159^5 * 160931136
def gainDenominator (K : Type u) [CommRing K] : K := 100 * 160^5 * 1000000000000

/-- The free-column allocation, with its cost upper bound. -/
theorem free_bound (perimeter base W C : K)
    (transfer : gainDenominator K * base + gainNumerator K * W ≤
      gainDenominator K * (C * perimeter))
    (hbase : 5305131527638 ≤ 1000000000000 * base)
    (hw : 43385469044 ≤ 1000000000000 * W)
    (hc : 0 ≤ C ∧ 1000000000000 * C ≤ 1024125381010) :
    5180205279700 < 1000000000000 * perimeter := by
  apply Classical.byContradiction
  intro hn
  have ht := mul_le_mul_of_nonneg_left
    (show 1000000000000 * perimeter ≤ 5180205279700 by grind) hc.1
  unfold gainDenominator gainNumerator at transfer
  grind

/-- The doubly stochastic allocation needs no cost correction. -/
theorem balanced_bound (perimeter base W : K)
    (transfer : gainDenominator K * base + gainNumerator K * W ≤
      gainDenominator K * perimeter)
    (hbase : 5178702815699 ≤ 1000000000000 * base)
    (hw : 186231241927 ≤ 1000000000000 * W) :
    5178909619405 < 1000000000000 * perimeter := by
  unfold gainDenominator gainNumerator at transfer
  grind

end Ordered

/-! ## Integer table checks

The test is pure. It compares the whole vector of column sums with a
separate proposed vector. No files are opened on import.
-/

def columns (n : Nat) (M : List (List Nat)) : List Nat :=
  M.foldl (List.zipWith Nat.add) (List.replicate n 0)

def checkTable (n scale lo hi : Nat) (M : List (List Nat)) (q : List Nat) : Bool :=
  M.length == n &&
  M.all (fun r => r.length == n && r.all (fun x => 0 < x) && r.sum == scale) &&
  columns n M == q && q.length == n && q.sum == n*scale &&
  q.all (fun x => lo ≤ x && x ≤ hi) && q.contains lo && q.contains hi

private theorem accumulate (M : List (List Nat)) (j : Nat) (a : List Nat) (t : Nat)
    (ha : a[j]? = some t) (h : ∀ r, r ∈ M → j < r.length) :
    (M.foldl (List.zipWith Nat.add) a)[j]? =
      some (t + (M.map (fun r => r[j]?.getD 0)).sum) := by
  induction M generalizing a t with
  | nil => simpa using ha
  | cons r M ih =>
    have hr := List.getElem?_eq_getElem (h r (List.mem_cons_self ..))
    have h₁ : (List.zipWith Nat.add a r)[j]? = some (t + r[j]?.getD 0) := by
      rw [List.getElem?_zipWith, ha, hr]; rfl
    have h₂ := ih _ _ h₁ (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simpa only [List.foldl_cons, List.map_cons, List.sum_cons, Nat.add_assoc] using h₂

/-- Acceptance proves positivity, every exact row and column marginal,
and attainment of the two claimed column extrema. -/
theorem checked {n scale lo hi : Nat} {M : List (List Nat)} {q : List Nat}
    (h : checkTable n scale lo hi M q = true) :
    M.length = n ∧
    (∀ r, r ∈ M → r.length=n ∧ (∀ x, x ∈ r → 0 < x) ∧ r.sum=scale) ∧
    q.length = n ∧ q.sum = n*scale ∧
    (∀ j, j < n → q[j]? = some ((M.map (fun r => r[j]?.getD 0)).sum)) ∧
    (∀ x, x ∈ q → lo ≤ x ∧ x ≤ hi) ∧ lo ∈ q ∧ hi ∈ q := by
  simp only [checkTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hm,hr⟩,hc⟩,hn⟩,hs⟩,hb⟩,hl⟩,hu⟩ := h
  refine ⟨hm, fun r ht => ⟨(hr r ht).1.1, (hr r ht).1.2, (hr r ht).2⟩,
    hn, hs, ?_, hb, hl, hu⟩
  intro j hj
  have ha : (List.replicate n 0 : List Nat)[j]? = some 0 := by
    simp [hj]
  have h' := accumulate M j _ _ ha (fun r ht => by rw [(hr r ht).1.1]; exact hj)
  rw [← hc]
  simpa only [columns, Nat.zero_add] using h'

end Layers

#print axioms Layers.conservation
#print axioms Layers.balanced
#print axioms Layers.envelope
#print axioms Layers.rate_range
#print axioms Layers.product
#print axioms Layers.collect
#print axioms Layers.cancel
#print axioms Layers.certified_gain
#print axioms Layers.radial
#print axioms Layers.clock
#print axioms Layers.cost
#print axioms Layers.free_bound
#print axioms Layers.balanced_bound
#print axioms Layers.checked

/-
Read-only replay from the Kelvin directory, using Python 3.11 or newer.
The two concrete table theorems are temporary. Lean receives all 5,000
entries as natural-number literals and checks the full column vectors
computed separately by Python. The two table proofs use kernel reduction.

python3 -B - <<'PY'
from pathlib import Path
from hashlib import sha256
from subprocess import run
import json

src = Path('formal/Layers.lean').read_text()
src += '\nset_option maxHeartbeats 3000000\nset_option maxRecDepth 6000\n'
for name, lo, hi in [('allocation', 10**9, 10**9), ('free', 394768299, 1549485549)]:
    data = Path('investigations/transportclock', name+'.txt').read_bytes()
    rows = [list(map(int, line.split())) for line in data.splitlines()]
    cols = list(map(sum, zip(*rows, strict=True)))
    assert len(rows) == len(cols) == 50 and min(map(min, rows)) > 0
    assert all(sum(row) == 10**9 for row in rows)
    assert (min(cols), max(cols)) == (lo, hi)
    print(name, sha256(data).hexdigest(), '50 x 50', lo, hi, flush=True)
    src += f'def {name}Data : List (List Nat) := {json.dumps(rows)}\n'
    src += f'theorem {name}Marginals : Layers.checkTable 50 1000000000 '
    src += f'{lo} {hi} {name}Data {json.dumps(cols)} = true := by decide +kernel\n'
    src += f'#print axioms {name}Marginals\n'
run(['lean', '-j1', '--stdin'], input=src, text=True, check=True)
PY
-/
