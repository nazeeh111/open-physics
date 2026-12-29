import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Fin

/-!
# Three-site certificates for parallel polynomial factorization

A row of degree q stores its first two site counts. The third
is q minus their sum. A plan consists of rows and integer
multiplicities. A price is an affine function of the two counts.
Every admissible plan with the same inventory and number of slots
has the same total price.

The principal results are window_optimum, integer_hull,
six_rows_iff, necessary_checks, six_rows_gap and raised_log_floor.
The six-row test needs three anchors with doubled area one and at
most three opposite corners in the domain. Zero repetitions are
allowed by the interpolation and the local inequalities. Store
only positive repetitions in a Plan.

The input bounds on logarithms are hypotheses. All costs, including
the objective, are in units of the chosen dyadic logarithm scale.
The earlier price method uses an eight-unit quadratic regularizer.
The six-row method also works with the four-unit regularizer in
raised, independently of the earlier supporting-plane checks.
-/

noncomputable section
open Finset
namespace TrianglePrice

abbrev Point := ℤ × ℤ
abbrev Domain := Point → Prop
abbrev Cost := Point → ℝ

def dot (a v : Point) : ℤ := a.1 * v.1 + a.2 * v.2

def sq (v : Point) : ℤ := dot v v

def det (v w : Point) : ℤ := v.1 * w.2 - v.2 * w.1

def area (a b c : Point) := det (b-a) (c-a)

def scale (n : ℤ) (u : Point) : Point := (n*u.1,n*u.2)

def move (u v : Point) (n : ℤ) : Point := u + scale n v

def turn (a : Point) : Point := (a.2,-a.1)

def third (q : ℤ) (v : Point) := q - v.1 - v.2

def Counts (q : ℤ) (v : Point) : Prop := 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ 0 ≤ third q v

structure Row where
  normal : Point
  limit : ℤ

def Holds (r : Row) (v : Point) : Prop := dot r.normal v ≤ r.limit

def Inside (rows : Finset Row) : Domain := fun v => ∀ r ∈ rows, Holds r v

structure Plane where
  base : ℤ
  slope : Point

def eval (p : Plane) (v : Point) : ℤ := p.base + dot p.slope v

structure Price where
  plane : Plane
  den : ℤ
  positive : 0 < den

def quote (p : Price) (v : Point) : ℝ := (eval p.plane v : ℝ) / p.den

def Aff (f : Cost) : Prop :=
  ∃ C X Y : ℝ, ∀ v : Point, f v = C + X * v.1 + Y * v.2

structure Coeff where
  x : ℤ
  y : ℤ
  z : ℤ

structure Oracle where
  lo : Point → ℤ
  hi : Point → ℤ
  test : Point → Coeff

variable {q k : ℤ} {n h : ℕ} {D M : Domain} {a b c u v w z : Point}
variable {f g : Cost} {p : Price} {o : Oracle}

theorem counts_range (hu : Counts q u) :
    u.1 ≤ q ∧ u.2 ≤ q ∧ u.1 + u.2 ≤ q := by
  unfold Counts third at hu
  omega

theorem sq_range (hu : Counts q u) : 0 ≤ sq u ∧ sq u ≤ q^2 := by
  have ht := (counts_range hu).2.2
  obtain ⟨hx,hy,_⟩ := hu
  unfold sq dot
  constructor
  · exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · linarith only [mul_nonneg hx hy, pow_le_pow_left₀ (add_nonneg hx hy) ht 2]

theorem dot_add (a u v : Point) : dot a (u+v) = dot a u + dot a v := by
  simp only [dot,Prod.fst_add,Prod.snd_add]
  ring

theorem dot_sub (a u v : Point) : dot a (u-v) = dot a u - dot a v := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

theorem dot_scale (a v : Point) (t : ℤ) : dot a (scale t v) = t * dot a v := by
  simp only [dot,scale]
  ring

theorem dot_move (a u v : Point) (t : ℤ) :
    dot a (move u v t) = dot a u + t * dot a v := by rw [move,dot_add,dot_scale]

theorem dot_turn (a : Point) : dot a (turn a) = 0 := by
  simp only [dot,turn]
  ring

theorem eval_aff (p : Plane) : Aff (fun v => (eval p v : ℝ)) := by
  refine ⟨p.base,p.slope.1,p.slope.2,?_⟩
  intro v
  simp only [eval,dot,Int.cast_add,Int.cast_mul]
  ring

theorem const_aff (t : ℝ) : Aff (fun _ => t) := by
  exact ⟨t,0,0,by simp⟩

theorem add_aff (hf : Aff f) (hg : Aff g) : Aff (fun u => f u + g u) := by
  obtain ⟨c,x,y,h⟩ := hf
  obtain ⟨d,r,s,j⟩ := hg
  exact ⟨c+d,x+r,y+s,fun v => by simp only [h,j]; ring⟩

theorem times_aff (t : ℝ) (hf : Aff f) : Aff (fun u => t * f u) := by
  obtain ⟨c,x,y,h⟩ := hf
  exact ⟨t*c,t*x,t*y,fun v => by simp only [h]; ring⟩

theorem quote_aff (p : Price) : Aff (quote p) := by
  unfold quote
  simpa only [div_eq_inv_mul] using times_aff (p.den : ℝ)⁻¹ (eval_aff p.plane)

theorem quote_den (p : Price) : (0 : ℝ) < p.den := by exact_mod_cast p.positive

theorem quote_touch {g : Point → ℤ} (h : eval p.plane v = p.den * g v) :
    quote p v = g v := by
  rw [quote,div_eq_iff (quote_den p).ne',h,Int.cast_mul,mul_comm]

/-! ## Compressed plans and arbitrary competitors

Each record represents a positive number of identical slots. We
allow separate record counts in the chosen and competing plans.
-/

structure Plan (n : ℕ) where
  row : Fin n → Point
  times : Fin n → ℤ

def Feasible (D : Domain) (k : ℤ) (m : Point) (S : Plan n) : Prop :=
  (∀ i, D (S.row i) ∧ 0 < S.times i) ∧
  (∑ i, S.times i) = k ∧
  (∑ i, S.times i * (S.row i).1) = m.1 ∧
  (∑ i, S.times i * (S.row i).2) = m.2

def total (S : Plan n) (f : Cost) : ℝ := ∑ i, (S.times i : ℝ) * f (S.row i)

def sumInt (S : Plan n) (g : Point → ℤ) : ℤ := ∑ i, S.times i * g (S.row i)

def Used (S : Plan n) (M : Domain) : Prop := ∀ i, M (S.row i)

def Optimal (D : Domain) (k : ℤ) (m : Point) (f : Cost) (S : Plan n) : Prop :=
  Feasible D k m S ∧ ∀ (r : ℕ) (T : Plan r), Feasible D k m T → total S f ≤ total T f

section Totals

variable {S : Plan n} {T : Plan h} {m : Point}

theorem third_sum (q : ℤ) (hs : Feasible D k m S) :
    (∑ i, S.times i * third q (S.row i)) = third (k*q) m := by
  simp only [third,mul_sub,sum_sub_distrib,← sum_mul,hs.2.1,hs.2.2.1,hs.2.2.2]

theorem cast_total (S : Plan n) (g : Point → ℤ) :
    (sumInt S g : ℝ) = total S (fun v => g v) := by
  simp only [sumInt,Int.cast_sum,Int.cast_mul,total]

theorem total_mono (hs : Feasible D k m S) (le : ∀ i, f (S.row i) ≤ g (S.row i)) :
    total S f ≤ total S g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i)
    (Int.cast_nonneg.mpr (hs.1 i).2.le)

theorem total_eq (S : Plan n) (eq : ∀ i, f (S.row i) = g (S.row i)) :
    total S f = total S g := sum_congr rfl fun i _ => congrArg (fun t => (S.times i : ℝ)*t) (eq i)

theorem total_plus (S : Plan n) (f g : Cost) :
    total S (fun v => f v + g v) = total S f + total S g := by
  simp only [total,mul_add,sum_add_distrib]

theorem total_shift (hs : Feasible D k m S) (f : Cost) (C : ℝ) :
    total S (fun v => f v + C) = total S f + k*C := by
  simp only [total,mul_add,sum_add_distrib,← sum_mul,← Int.cast_sum,hs.2.1]

theorem total_affine (hs : Feasible D k m S) {C X Y : ℝ}
    (eq : ∀ v : Point, f v = C + X * v.1 + Y * v.2) :
    total S f = k * C + (m.1 : ℝ)*X + (m.2 : ℝ)*Y := by
  have one (i) : (S.times i : ℝ)*f (S.row i) =
      (S.times i : ℝ)*C + ((S.times i * (S.row i).1 : ℤ) : ℝ)*X +
        ((S.times i * (S.row i).2 : ℤ) : ℝ)*Y := by
    rw [eq,Int.cast_mul,Int.cast_mul]
    ring
  simp only [total,one,sum_add_distrib,← sum_mul,← Int.cast_sum,
    hs.2.1,hs.2.2.1,hs.2.2.2]

/-- Every plane has the same sum over the same inventory. -/
theorem affine_invariant (hf : Aff f) (hs : Feasible D k m S) (ht : Feasible D k m T) :
    total S f = total T f := by
  obtain ⟨C,X,Y,eq⟩ := hf
  rw [total_affine hs eq,total_affine ht eq]

/-- A lower affine function, tight on the chosen rows, certifies
optimality even among uncompressed assignments. -/
theorem optimal_price (hs : Feasible D k m S) (used : Used S M)
    (hg : Aff g) (valid : ∀ v, D v → g v ≤ f v) (tight : ∀ v, M v → g v = f v) :
    Optimal D k m f S := by
  refine ⟨hs,?_⟩
  intro r T ht
  have eq : total S g = total S f := total_eq S (fun i => tight _ (used i))
  rw [← eq,affine_invariant hg hs ht]
  exact total_mono ht (fun i => valid _ (ht.1 i).1)

end Totals

/-! ## Turning pointwise log bounds into integer supports

At a row w, the oracle gives a lower and upper integer, a single
point reaching the lower bound and three rounded log distances.
Each coefficient may be rounded downward by as much as two units.
The sum of the three coordinates remains q when we change rows.
-/

def score (q : ℤ) (v : Point) (A B C : ℝ) : ℝ :=
  (v.1 : ℝ)*A + (v.2 : ℝ)*B + (third q v : ℝ)*C

structure Witness (D : Domain) (q : ℤ) (f : Cost) (o : Oracle) (w : Point)
    (A B C : ℝ) : Prop where
  below : ∀ u, D u → score q u A B C ≤ f u
  attained : (o.lo w : ℝ) ≤ score q w A B C
  first : (o.test w).x ≤ A ∧ A ≤ (o.test w).x + 2
  second : (o.test w).y ≤ B ∧ B ≤ (o.test w).y + 2
  last : (o.test w).z ≤ C ∧ C ≤ (o.test w).z + 2

structure Reliable (D : Domain) (q : ℤ) (f : Cost) (o : Oracle) : Prop where
  counts : ∀ u, D u → Counts q u
  high : ∀ u, D u → f u ≤ o.hi u
  width : ∀ u, D u → o.hi u - o.lo u ≤ 2
  probe : ∀ w, D w → ∃ A B C, Witness D q f o w A B C

def err (q : ℤ) : ℤ := 8*q^2 + 2

def margin (q : ℤ) : ℤ := 6*q^2 + err q

def height (o : Oracle) (w : Point) : ℤ := o.hi w + 8*sq w

def grad (o : Oracle) (w : Point) : Point :=
  ((o.test w).x - (o.test w).z + 16*w.1, (o.test w).y - (o.test w).z + 16*w.2)

def support (o : Oracle) (w : Point) : Plane :=
  ⟨height o w - dot (grad o w) w, grad o w⟩

theorem reliable_bounds (h : Reliable D q f o) (hu : D u) :
    (o.lo u : ℝ) ≤ f u ∧ f u ≤ o.hi u ∧ (o.hi u : ℝ) - f u ≤ 2 := by
  obtain ⟨_,_,_,p⟩ := h.probe u hu
  have low := p.attained.trans (p.below u hu)
  have width : (o.hi u : ℝ) - o.lo u ≤ 2 := by exact_mod_cast h.width u hu
  exact ⟨low,h.high _ hu,le_trans (sub_le_sub le_rfl low) width⟩

theorem cost_height (h : Reliable D q f o) (hu : D u) :
    f u ≤ height o u ∧ (height o u : ℝ) ≤ f u + err q ∧
    height o u - err q ≤ o.lo u := by
  have rng := sq_range (h.counts _ hu)
  have lo : height o u - err q ≤ o.lo u := by
    have w := h.width u hu
    unfold height err
    omega
  have hi : o.hi u ≤ height o u := by unfold height; omega
  have upper : (height o u : ℝ) - err q ≤ o.lo u := by exact_mod_cast lo
  exact ⟨(h.high _ hu).trans (Int.cast_le.mpr hi),
    sub_le_iff_le_add.mp (upper.trans (reliable_bounds h hu).1),lo⟩

theorem support_touch (o : Oracle) (w : Point) : eval (support o w) w = height o w := by
  simp [eval,support]

/-- Against a step of t integers, the error in a difference of two
coefficients is at most two times t squared. Integrality is essential. -/
theorem rounded_step {A C : ℝ} {a c : ℤ} (ha : (a : ℝ) ≤ A ∧ A ≤ a + 2)
    (hc : (c : ℝ) ≤ C ∧ C ≤ c + 2) (t : ℤ) :
    ((a : ℝ) - c) * t ≤ (A - C) * t + 2 * ((t:ℝ)*t) := by
  rcases lt_trichotomy t 0 with neg | zero | pos
  · have h1 : (t : ℝ) ≤ -1 := by exact_mod_cast (show t ≤ -1 by omega)
    have h2 : (t : ℝ) ≤ 0 := by exact_mod_cast neg.le
    have h3 : A - C - ((a : ℝ) - c) ≤ 2 := by linarith only [ha.2,hc.1]
    linarith only [mul_le_mul_of_nonpos_right h3 h2, mul_le_mul_of_nonpos_right h1 h2]
  · simp [zero]
  · have h1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have h2 : (0:ℝ) ≤ t := by exact_mod_cast pos.le
    have h3 : (a : ℝ) - c - (A - C) ≤ 2 := by linarith only [ha.1,hc.2]
    linarith only [mul_le_mul_of_nonneg_right h3 h2, mul_le_mul_of_nonneg_right h1 h2]

theorem support_diff (o : Oracle) (v w : Point) :
    height o v - eval (support o w) v =
    o.hi v - o.hi w + 8*sq (v-w) -
    ((o.test w).x-(o.test w).z) * (v.1-w.1) -
    ((o.test w).y-(o.test w).z) * (v.2-w.2) := by
  simp only [eval,support,height,dot,sq,grad,Prod.fst_sub,Prod.snd_sub]
  ring

theorem support_gap (h : Reliable D q f o) (hw : D w) (hv : D v) :
    6 * sq (v-w) - 2 ≤ height o v - eval (support o w) v := by
  obtain ⟨A,B,C,t⟩ := h.probe w hw
  have qty : (o.hi w : ℝ) - o.lo w ≤ 2 := by exact_mod_cast h.width w hw
  have h1 := rounded_step t.first t.last (v.1-w.1)
  have h2 := rounded_step t.second t.last (v.2-w.2)
  rw [support_diff]
  have upper := (t.below v hv).trans (h.high _ hv)
  have lower := t.attained
  simp only [score,third,Int.cast_sub] at h1 h2 upper lower
  apply (Int.cast_le (R := ℝ)).mp
  simp only [sq,dot,Prod.fst_sub,Prod.snd_sub]
  push_cast
  linarith only [h1,h2,upper,lower,qty]

theorem sq_positive (hne : v ≠ w) : 1 ≤ sq (v-w) := by
  have h : (v-w).1 ≠ 0 ∨ (v-w).2 ≠ 0 := by
    by_contra! fail
    exact hne (Prod.ext (sub_eq_zero.mp fail.1) (sub_eq_zero.mp fail.2))
  unfold sq dot
  rcases h with h | h
  · have hp := mul_self_pos.mpr h
    have hn := mul_self_nonneg (v-w).2
    omega
  · have hp := mul_self_pos.mpr h
    have hn := mul_self_nonneg (v-w).1
    omega

/-- Four units of strict separation are available at every
different integer count row. -/
theorem support_strict (h : Reliable D q f o) (hw : D w) (hv : D v) (hne : v ≠ w) :
    eval (support o w) v + 4 ≤ height o v := by
  have := support_gap h hw hv
  have := sq_positive hne
  omega

theorem support_valid (h : Reliable D q f o) (hw : D w) (hv : D v) :
    eval (support o w) v ≤ height o v := by
  by_cases h1 : v = w
  · rw [h1,support_touch]
  have := support_strict h hw hv h1
  omega

/-! ## Affine coordinates on one, two or three anchors

The numerator of each triangular coordinate is a signed doubled
area. We bound it by q squared using the containing count simplex.
-/

theorem simplex_det (hu : Counts q u) (hv : Counts q v) :
    -q^2 ≤ det u v ∧ det u v ≤ q^2 := by
  have bu := counts_range hu
  have bv := counts_range hv
  have hq : 0 ≤ q := hu.1.trans bu.1
  have h1 := mul_le_mul bu.1 bv.2.1 hv.2.1 hq
  have h2 := mul_le_mul bu.2.1 bv.1 hv.1 hq
  unfold det
  constructor <;> linarith only [h1,h2,mul_nonneg hu.1 hv.2.1,mul_nonneg hu.2.1 hv.1]

theorem area_rotate (a b c : Point) : area a b c = area b c a := by
  simp only [area,det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem area_zero (b c : Point) : area 0 b c = det b c := by simp [area]

theorem area_bound (ha : Counts q a) (hb : Counts q b) (hc : Counts q c) (hq : 1 ≤ q) :
    -q^2 ≤ area a b c ∧ area a b c ≤ q^2 := by
  have identity :
      q * area a b c =
      third q a * det b c + a.1 * det (third q b,b.2) (third q c,c.2) * (-1) +
        a.2 * det (b.1,third q b) (c.1,third q c) * (-1) := by
    simp only [area,det,third,Prod.fst_sub,Prod.snd_sub]
    ring
  have x (p : Point) (h : Counts q p) : Counts q (third q p,p.2) := by
    simp only [Counts,third] at *
    omega
  have y (p : Point) (h : Counts q p) : Counts q (p.1,third q p) := by
    simp only [Counts,third] at *
    omega
  have g0 := simplex_det hb hc
  have g1 := simplex_det (x _ hb) (x _ hc)
  have g2 := simplex_det (y _ hb) (y _ hc)
  have sum : third q a + a.1 + a.2 = q := by unfold third; ring
  have times : (third q a + a.1 + a.2)*q^2 = q*q^2 := by rw [sum]
  constructor <;> apply (mul_le_mul_left (show 0 < q by omega)).mp <;>
    linarith only [identity,times,
      mul_le_mul_of_nonneg_left g0.1 ha.2.2,mul_le_mul_of_nonneg_left g0.2 ha.2.2,
      mul_le_mul_of_nonneg_left g1.1 ha.1,mul_le_mul_of_nonneg_left g1.2 ha.1,
      mul_le_mul_of_nonneg_left g2.1 ha.2.1,mul_le_mul_of_nonneg_left g2.2 ha.2.1]

theorem area_aff (b c : Point) : Aff (fun v => (area v b c : ℝ)) := by
  refine ⟨det b c,b.2-c.2,c.1-b.1,?_⟩
  intro v
  simp only [area,det,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_mul]
  ring

theorem area_sum (a b c v : Point) :
    area v b c + area v c a + area v a b = area a b c := by
  simp only [area,det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem area_x (a b c v : Point) :
    area v b c * a.1 + area v c a * b.1 + area v a b * c.1 = area a b c * v.1 := by
  simp only [area,det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem area_y (a b c v : Point) :
    area v b c * a.2 + area v c a * b.2 + area v a b * c.2 = area a b c * v.2 := by
  simp only [area,det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem area_duplicate (a b : Point) : area a a b = 0 ∧ area a b a = 0 ∧ area b a a = 0 := by
  simp only [area,det,Prod.fst_sub,Prod.snd_sub]
  constructor
  · ring
  constructor <;> ring

/-- Three signed areas determine the affine extension of three
values. We only divide by a nonzero integer. -/
def interp (a b c : Point) (f : Cost) (v : Point) : ℝ :=
  ((area v b c : ℝ)*f a + (area v c a : ℝ)*f b + (area v a b : ℝ)*f c) /
    (area a b c : ℝ)

theorem interp_aff (a b c : Point) (f : Cost) : Aff (interp a b c f) := by
  have h1 := times_aff (f a) (area_aff b c)
  have h2 := times_aff (f b) (area_aff c a)
  have h3 := times_aff (f c) (area_aff a b)
  unfold interp
  simpa only [div_eq_inv_mul,mul_comm (f a),mul_comm (f b),mul_comm (f c)] using
    times_aff (area a b c : ℝ)⁻¹ (add_aff (add_aff h1 h2) h3)

def InTriple (a b c : Point) (v : Point) : Prop := v = a ∨ v = b ∨ v = c

theorem interp_touch (ht : area a b c ≠ 0) (f : Cost) (hu : InTriple a b c u) :
    interp a b c f u = f u := by
  have hz : (area a b c : ℝ) ≠ 0 := by exact_mod_cast ht
  have rb : area b c a = area a b c := (area_rotate _ _ _).symm
  have rc : area c a b = area a b c := by rw [area_rotate]
  rw [interp,div_eq_iff hz]
  rcases hu with e | e | e <;> rw [e]
  · rw [(area_duplicate a c).2.1,(area_duplicate a b).1]
    simp [mul_comm]
  · rw [(area_duplicate b c).1,(area_duplicate b a).2.1,rb]
    simp [mul_comm]
  · rw [(area_duplicate c b).2.1,(area_duplicate c a).1,rc]
    simp [mul_comm]

theorem area_term (hq : 1 ≤ q) (hv : Counts q v) (hb : Counts q b) (hc : Counts q c)
    {e : ℝ} (he : |e| ≤ 2) :
    |(area v b c : ℝ) * e| ≤ (q : ℝ)^2 * 2 := by
  rw [abs_mul]
  have hl : |(area v b c : ℝ)| ≤ (q : ℝ)^2 := by
    exact_mod_cast abs_le.mpr (area_bound hv hb hc hq)
  exact mul_le_mul hl he (abs_nonneg _) (sq_nonneg _)

theorem integer_area (ht : area a b c ≠ 0) : 1 ≤ |(area a b c : ℝ)| := by
  have h : 1 ≤ |area a b c| := by
    have := abs_pos.mpr ht
    omega
  exact_mod_cast h

/-- The extrapolated correction is bounded on the entire count
simplex. It is safe even when the target row is far outside the
triangle of contacts. -/
theorem interp_bound (hq : 1 ≤ q) (ha : Counts q a) (hb : Counts q b) (hc : Counts q c)
    (ht : area a b c ≠ 0) (hf : ∀ x, |f x| ≤ 2) (hv : Counts q v) :
    |interp a b c f v| ≤ 6*(q : ℝ)^2 := by
  have big := integer_area ht
  have h1 := area_term hq hv hb hc (hf a)
  have h2 := area_term hq hv hc ha (hf b)
  have h3 := area_term hq hv ha hb (hf c)
  rw [interp,abs_div,div_le_iff₀ (by linarith only [big] : 0 < |(area a b c : ℝ)|)]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left big (sq_nonneg (q : ℝ))]

/-- A certificate may supply a point, a nontrivial segment or an
affinely independent triple. -/
inductive Marks (q : ℤ) (M : Domain) : Prop
  | one (a : Point) (ha : Counts q a) (listed : ∀ u, M u → u = a)
  | pair (a b : Point) (ha : Counts q a) (hb : Counts q b) (ne : a ≠ b)
      (listed : ∀ u, M u → u = a ∨ u = b)
  | three (a b c : Point) (ha : Counts q a) (hb : Counts q b) (hc : Counts q c)
      (indep : area a b c ≠ 0) (listed : ∀ u, M u → InTriple a b c u)

/-- A segment can be extended to a triangle using one of the
three vertices of the unit simplex. -/
theorem third_anchor (hq : 1 ≤ q) (hne : a ≠ b) :
    ∃ c : Point, Counts q c ∧ area a b c ≠ 0 := by
  have triangle : ∀ c ∈ ({(0,0),(1,0),(0,1)} : Finset Point), Counts q c := by
    intro c hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp only [Counts,third] <;> omega
  by_contra! fail
  have h0 := fail (0,0) (triangle _ (by simp))
  have h1 := fail (1,0) (triangle _ (by simp))
  have h2 := fail (0,1) (triangle _ (by simp))
  simp only [area,det,Prod.fst_sub,Prod.snd_sub] at h0 h1 h2
  apply hne
  apply Prod.ext <;> linarith only [h0,h1,h2]

theorem correction (hq : 1 ≤ q) (hm : Marks q M) (hf : ∀ v, |f v| ≤ 2) :
    ∃ g : Cost, Aff g ∧ (∀ v, M v → g v = f v) ∧
      ∀ v, Counts q v → |g v| ≤ 6*(q : ℝ)^2 := by
  cases hm with
  | one a _ listed =>
    refine ⟨fun _ => f a,const_aff _,fun v hv => by rw [listed v hv],?_⟩
    intro v _
    have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have h2 := pow_le_pow_left₀ (zero_le_one : (0:ℝ) ≤ 1) h1 2
    linarith only [hf a,h2]
  | pair a b ha hb ne listed =>
    obtain ⟨c,hc,ht⟩ := third_anchor hq ne
    refine ⟨_,interp_aff a b c f,fun v hv => interp_touch ht _ ?_,
      fun _ hv => interp_bound hq ha hb hc ht hf hv⟩
    exact (listed v hv).imp_right Or.inl
  | three a b c ha hb hc ht listed =>
    exact ⟨_,interp_aff a b c f,fun v hv => interp_touch ht _ (listed v hv),
      fun _ hv => interp_bound hq ha hb hc ht hf hv⟩

/-! ## The outer polygon and its integer levels -/

def cut (o : Oracle) (w : Point) (p : Price) (delta : ℤ) : Row :=
  let l := support o w
  ⟨scale p.den l.slope - p.plane.slope, p.plane.base + delta - l.base * p.den⟩

def Remains (D : Domain) (o : Oracle) (p : Price) (delta : ℤ) (tests : Finset Point) : Domain :=
  fun v => D v ∧ ∀ w ∈ tests, Holds (cut o w p delta) v

def Covered (D : Domain) (o : Oracle) (p : Price) (delta : ℤ)
    (tests : Finset Point) (M : Domain) : Prop :=
  (∀ w ∈ tests, D w) ∧ ∀ v, Remains D o p delta tests v → M v

section CutProofs

variable {delta : ℤ} {tests : Finset Point}

theorem cut_equiv (o : Oracle) (p : Price) (delta : ℤ) (w v : Point) :
    Holds (cut o w p delta) v ↔
      p.den * eval (support o w) v ≤ eval p.plane v + delta := by
  simp only [Holds,cut,eval,dot,scale,Prod.fst_sub,Prod.snd_sub]
  constructor <;> intro h <;> linarith only [h]

theorem violator_remains (h : Reliable D q f o) (p : Price) (delta : ℤ)
    (inside : ∀ w ∈ tests, D w) (hv : D v)
    (bad : p.den * height o v ≤ eval p.plane v + delta) :
    Remains D o p delta tests v := by
  refine ⟨hv,?_⟩
  intro w hw
  rw [cut_equiv]
  exact (mul_le_mul_of_nonneg_left (support_valid h (inside w hw) hv) p.positive.le).trans bad

theorem separates (h : Reliable D q f o) (screen : Covered D o p delta tests M)
    (hv : D v) (unmarked : ¬ M v) :
    eval p.plane v + delta < p.den * height o v := by
  exact lt_of_not_ge fun bad => unmarked
    (screen.2 _ (violator_remains h p delta screen.1 hv bad))

/-- All evaluation numerators are integers. Subtracting a single
unit is sufficient regardless of the denominator. -/
theorem weak_price (h : Reliable D q f o) (screen : Covered D o p (-1) tests M)
    (tight : ∀ v, M v → eval p.plane v = p.den * height o v)
    (hv : D v) : quote p v ≤ height o v := by
  by_cases hm : M v
  · exact (quote_touch (tight v hm)).le
  have s := separates h screen hv hm
  have hz : eval p.plane v ≤ height o v * p.den := by rw [mul_comm]; omega
  rw [quote,div_le_iff₀ (quote_den p)]
  exact_mod_cast hz

theorem strong_off (h : Reliable D q f o) (screen : Covered D o p (p.den * margin q) tests M)
    (hv : D v) (unmarked : ¬ M v) : quote p v + 6*(q : ℝ)^2 < f v := by
  have hz := separates h screen hv unmarked
  have h1 : quote p v + margin q < height o v := by
    rw [← lt_sub_iff_add_lt,quote,div_lt_iff₀ (quote_den p)]
    have z : eval p.plane v < (height o v - margin q) * p.den := by
      linarith only [hz]
    exact_mod_cast z
  have h2 := (cost_height h hv).2.1
  rw [margin,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h1
  linarith only [h1,h2]

end CutProofs

/-- A Bézout vector e supplies an integer point level times e on
each integer slice. Its perpendicular step reaches every point. -/
theorem level_coordinates {axis e : Point} (he : dot axis e = 1) (v : Point) :
    v = move (scale (dot axis v) e) (turn axis) (det v e) := by
  have left := congrArg (fun t => t * v.1) he
  have right := congrArg (fun t => t * v.2) he
  simp only [dot] at left right
  apply Prod.ext <;> simp only [move,scale,turn,dot,det,Prod.fst_add,Prod.snd_add] <;>
    linarith only [left,right]

theorem row_on_level (r : Row) (base step : Point) (t : ℤ) :
    Holds r (move base step t) ↔ t * dot r.normal step ≤ r.limit - dot r.normal base := by
  rw [Holds,dot_move]
  omega

/-- A positive slope supplies an upper bound by integer division.
A negative slope supplies a lower bound by reversed division. -/
theorem level_hi {d b t : ℤ} (hd : 0 < d) : t*d ≤ b ↔ t ≤ b/d :=
  (Int.le_ediv_iff_mul_le hd).symm

theorem level_lo {d b t : ℤ} (hd : d < 0) : t*d ≤ b ↔ -(b/(-d)) ≤ t := by
  have hp : 0 < -d := by omega
  have h : -(b/(-d)) ≤ t ↔ -t ≤ b/(-d) := by omega
  rw [h,Int.le_ediv_iff_mul_le hp,neg_mul_neg]

/-- A finite list of level intervals suffices. The inequalities on
the level and on the step parameter need only be outer bounds. -/
theorem level_coverage {axis e : Point} {lo hi : ℤ} {left right : ℤ → ℤ}
    (he : dot axis e = 1)
    (projection : ∀ v, D v → lo ≤ dot axis v ∧ dot axis v ≤ hi)
    (slice : ∀ t j, D (move (scale t e) (turn axis) j) → left t ≤ j ∧ j ≤ right t)
    (tested : ∀ t ∈ Icc lo hi, ∀ j ∈ Icc (left t) (right t),
      M (move (scale t e) (turn axis) j)) :
    ∀ v, D v → M v := by
  intro v hv
  have eq := level_coordinates he v
  have hj := slice _ _ (show D (move (scale (dot axis v) e) (turn axis) (det v e)) by
    rw [← eq]
    exact hv)
  rw [eq]
  exact tested (dot axis v) (mem_Icc.mpr (projection _ hv))
    (det v e) (mem_Icc.mpr hj)

/-! ## Contact rows and lattice midpoints -/

def MidClosed (D : Domain) : Prop :=
  ∀ u v w : Point, D u → D v → u + v = scale 2 w → D w

def parity (u : Point) : Fin 2 × Fin 2 :=
  (⟨(u.1 % 2).toNat,by omega⟩,⟨(u.2 % 2).toNat,by omega⟩)

theorem midpoint_row (R : Row) (m : u+v = scale 2 w)
    (hu : Holds R u) (hv : Holds R v) : Holds R w := by
  have sum := congrArg (dot R.normal) m
  rw [dot_add,dot_scale] at sum
  unfold Holds at *
  omega

theorem polygon_closed (rows : Finset Row) : MidClosed (Inside rows) :=
  fun _ _ _ hu hv mid r hr => midpoint_row r mid (hu _ hr) (hv _ hr)

theorem same_parity (h : parity u = parity v) : ∃ w, u+v = scale 2 w := by
  have hx := congrArg (fun t => t.1.val) h
  have hy := congrArg (fun t => t.2.val) h
  simp only [parity] at hx hy
  refine ⟨((u.1+v.1)/2,(u.2+v.2)/2),?_⟩
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,scale] <;> omega

theorem midpoint_eval (m : u+v = scale 2 w) (p : Plane) :
    eval p u + eval p v = 2 * eval p w := by
  have sum := congrArg (dot p.slope) m
  rw [dot_add,dot_scale] at sum
  unfold eval
  omega

theorem gap_midpoint (h : Reliable D q f o) (closed : MidClosed D)
    (hu : D u) (hv : D v) (m : u+v = scale 2 w) (ne : u ≠ v) :
    2 * height o w + 8 ≤ height o u + height o v := by
  have hw := closed _ _ _ hu hv m
  have n1 : u ≠ w := by
    intro e
    apply ne
    rw [e] at m
    rw [e]
    have same : scale 2 w = w+w := by
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,scale] <;> omega
    exact (add_left_cancel (m.trans same)).symm
  have n2 : v ≠ w := by
    intro e
    apply ne
    rw [e] at m
    rw [e]
    have same : scale 2 w = w+w := by
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,scale] <;> omega
    exact add_right_cancel (m.trans same)
  have h1 := support_strict h hw hu n1
  have h2 := support_strict h hw hv n2
  have h3 := midpoint_eval m (support o w)
  rw [support_touch] at h3
  omega

def Contact (o : Oracle) (p : Price) (v : Point) :=
  eval p.plane v = p.den * height o v

def LowerPrice (D : Domain) (o : Oracle) (p : Price) :=
  ∀ v, D v → eval p.plane v ≤ p.den * height o v

theorem contact_injective (h : Reliable D q f o) (closed : MidClosed D)
    (price : LowerPrice D o p) (hu : D u) (hv : D v)
    (tu : Contact o p u) (tv : Contact o p v) (eq : parity u = parity v) : u = v := by
  by_contra bad
  obtain ⟨w,mid⟩ := same_parity eq
  have gap := gap_midpoint h closed hu hv mid bad
  have low := price w (closed _ _ _ hu hv mid)
  have both := midpoint_eval mid p.plane
  unfold Contact at tu tv
  rw [tu,tv] at both
  linarith only [both,low,p.positive,mul_le_mul_of_nonneg_left gap p.positive.le]

theorem contact_bound (h : Reliable D q f o) (closed : MidClosed D)
    (price : LowerPrice D o p) (S : Finset Point) (hs : ∀ v ∈ S, D v ∧ Contact o p v) :
    S.card ≤ 4 := by
  have inj : Set.InjOn parity S := by
    intro u hu v hv eq
    exact contact_injective h closed price (hs u hu).1 (hs v hv).1 (hs u hu).2 (hs v hv).2 eq
  rw [← card_image_of_injOn inj]
  have h1 := card_le_univ (S.image parity)
  simpa using h1

/-! ## Soundness of the interval and exact checks -/

section Certificates

variable {tests : Finset Point} {m : Point} {S : Plan n} {T : Plan h}

/-- The weak certificate is an exact optimizer for the integer
height function. The original log objective has a bounded gap. -/
theorem interval_certificate (h : Reliable D q f o) (hs : Feasible D k m S)
    (used : Used S M) (screen : Covered D o p (-1) tests M)
    (tight : ∀ v, M v → eval p.plane v = p.den * height o v) :
    Optimal D k m (fun u => height o u) S := by
  exact optimal_price hs used (quote_aff p) (fun _ hv => weak_price h screen tight hv)
    (fun _ hm => quote_touch (tight _ hm))

theorem interpolation_valid (hq : 1 ≤ q) (h : Reliable D q f o)
    (hm : Marks q M) (inD : ∀ v, M v → D v)
    (screen : Covered D o p (p.den * margin q) tests M)
    (tight : ∀ v, M v → eval p.plane v = p.den * o.hi v) :
    ∃ g : Cost, Aff g ∧ (∀ v, M v → g v = f v) ∧
      (∀ v, D v → ¬ M v → g v < f v) := by
  classical
  let residual : Cost := fun v => if M v then f v - o.hi v else 0
  have bound (v) : |residual v| ≤ 2 := by
    by_cases hv : M v
    · rw [show residual v = f v - o.hi v from if_pos hv]
      have h1 := (reliable_bounds h (inD v hv)).2
      rw [abs_le]
      constructor <;> linarith only [h1.1,h1.2]
    · simp [residual,hv]
  obtain ⟨r,aff,exactOn,limit⟩ := correction hq hm bound
  refine ⟨_,add_aff (quote_aff p) aff,?_,?_⟩
  · intro v hv
    rw [quote_touch (tight v hv),exactOn v hv]
    simp [residual,hv]
  · intro v hv off
    have hr := (le_abs_self _).trans (limit v (h.counts v hv))
    exact (add_le_add (le_refl _) hr).trans_lt (strong_off h screen hv off)

/-- The strong plane is tight at the unregularized upper bounds.
Correcting its values at the selected anchors gives a genuine
support for the exact log norms. -/
theorem exact_certificate (hq : 1 ≤ q) (h : Reliable D q f o) (hs : Feasible D k m S)
    (used : Used S M) (hm : Marks q M) (inD : ∀ v, M v → D v)
    (screen : Covered D o p (p.den * margin q) tests M)
    (tight : ∀ v, M v → eval p.plane v = p.den * o.hi v) :
    Optimal D k m f S := by
  obtain ⟨g,aff,touch,off⟩ := interpolation_valid hq h hm inD screen tight
  apply optimal_price hs used aff _ touch
  intro v hv
  by_cases marked : M v
  · exact (touch _ marked).le
  · exact (off _ hv marked).le

theorem low_total (h : Reliable D q f o) (hs : Feasible D k m S) :
    (sumInt S o.lo : ℝ) ≤ total S f := by
  rw [cast_total]
  exact total_mono hs fun i => (reliable_bounds h (hs.1 i).1).1

theorem high_total (h : Reliable D q f o) (hs : Feasible D k m S) :
    total S f ≤ (sumInt S o.hi : ℝ) := by
  rw [cast_total]
  exact total_mono hs fun i => h.high _ (hs.1 i).1

theorem height_low (h : Reliable D q f o) (hs : Feasible D k m S) :
    sumInt S (height o) - k * err q ≤ sumInt S o.lo := by
  have one (i) :
      S.times i * (height o (S.row i) - err q) ≤ S.times i * o.lo (S.row i) :=
    mul_le_mul_of_nonneg_left (cost_height h (hs.1 i).1).2.2 (hs.1 i).2.le
  have r := sum_le_sum (s := univ) fun i _ => one i
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hs.2.1] at r
  exact r

theorem height_high (h : Reliable D q f o) (hs : Feasible D k m S) :
    sumInt S o.hi ≤ sumInt S (height o) := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hs.1 i).2.le
  have h0 := (sq_range (h.counts _ (hs.1 i).1)).1
  unfold height
  omega

/-- The reported lower endpoints apply to every feasible table. -/
theorem every_competitor (h : Reliable D q f o)
    (opt : Optimal D k m (fun u => height o u) S) (ht : Feasible D k m T) :
    ((sumInt S (height o) - k * err q : ℤ) : ℝ) ≤ total T f := by
  have h1 : sumInt S (height o) ≤ sumInt T (height o) := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [cast_total,cast_total]
    exact opt.2 _ T ht
  have h2 : sumInt S (height o) - k * err q ≤ sumInt T o.lo :=
    (sub_le_sub h1 le_rfl).trans (height_low h ht)
  exact (Int.cast_le.mpr h2).trans (low_total h ht)

theorem interval_gap (h : Reliable D q f o)
    (opt : Optimal D k m (fun u => height o u) S) (ht : Feasible D k m T) :
    total S f - total T f ≤ ((k * err q : ℤ) : ℝ) := by
  have lower := every_competitor h opt ht
  have upper := (high_total h opt.1).trans (Int.cast_le.mpr (height_high h opt.1))
  rw [Int.cast_sub] at lower
  linarith only [lower,upper]

/-- For any base interval of width at most two, clipping the log
ratio at zero cannot make its interval longer. -/
theorem report_width (h : Reliable D q f o) (hs : Feasible D k m S)
    (l b : ℤ) (hb : b-l ≤ 2) :
    sumInt S o.hi - l - max 0 (sumInt S (height o) - k*err q - b) ≤ k*err q + 2 := by
  have hr := height_high h hs
  omega

theorem bits_suffice {K Q β γ : ℕ} (hk : K < 2^β) (hq : Q < 2^γ) :
    (K : ℤ)*err (Q : ℤ) + 2 ≤ 2^(β+4*γ+5) := by
  let x : ℤ := 2^β
  let y : ℤ := 2^γ
  have k0 : 0 ≤ (K:ℤ) := by positivity
  have h1 : (K:ℤ) < x := by unfold x; exact_mod_cast hk
  have h2 : (Q:ℤ) < y := by unfold y; exact_mod_cast hq
  have pos : 1 ≤ y := by omega
  have h3 := pow_le_pow_left₀ (Int.natCast_nonneg Q) h2.le 2
  have h4 : 1 ≤ y^2 := one_le_pow₀ pos
  have h5 : y^2 ≤ y^4 := pow_le_pow_right₀ pos (by decide)
  have h6 : (K : ℤ)*err Q ≤ x*(10*y^4) := by
    have h7 : err (Q : ℤ) ≤ 10*y^4 := by unfold err; linarith only [h3,h4,h5]
    exact mul_le_mul h1.le h7 (by unfold err; positivity) (by omega)
  have h8 : 1 ≤ x*y^4 := one_le_mul_of_one_le_of_one_le (by omega) (one_le_pow₀ pos)
  rw [pow_add, pow_add, Nat.mul_comm 4 γ, pow_mul]
  change (K : ℤ)*err Q + 2 ≤ x*y^4*2^5
  linarith only [h6,h8]

end Certificates

/-! ## Signed barycentric weights

For three independent anchors, the denominator is the absolute
doubled area. Negative weights are permitted outside the triangle.
The identities below use only multiplication and addition.
-/

def orient (a b c : Point) : ℤ := if 0 < area a b c then 1 else -1

def weights (a b c v : Point) : Fin 3 → ℤ := fun i =>
  orient a b c * (if i = 0 then area v b c else if i = 1 then area v c a else area v a b)

def anchors (a b c : Point) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

def Span (n : ℕ) (A : Fin n → Point) (w : Fin n → ℤ) (d : ℤ) (v : Point) : Prop :=
  (∑ i, w i) = d ∧ (∑ i, w i * (A i).1) = d * v.1 ∧ (∑ i, w i * (A i).2) = d * v.2

theorem orient_area (a b c : Point) : orient a b c * area a b c = |area a b c| := by
  rw [orient]
  split_ifs with hp
  · rw [abs_of_pos hp,one_mul]
  · rw [abs_of_nonpos (le_of_not_gt hp),neg_one_mul]

theorem weighted_three (a b c v : Point) (f : Point → ℤ) :
    (∑ i, weights a b c v i * f (anchors a b c i)) =
      orient a b c * (area v b c * f a + area v c a * f b + area v a b * f c) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [Fin.sum_univ_three,weights,anchors,h20,h21,mul_add,mul_assoc]

theorem span_anchors (a b c v : Point) :
    Span 3 (anchors a b c) (weights a b c v) |area a b c| v := by
  have h1 := weighted_three a b c v (fun _ => 1)
  simp only [mul_one,area_sum,orient_area] at h1
  have hx := weighted_three a b c v Prod.fst
  have hy := weighted_three a b c v Prod.snd
  rw [area_x,← mul_assoc,orient_area] at hx
  rw [area_y,← mul_assoc,orient_area] at hy
  exact ⟨h1,hx,hy⟩

theorem span_affine {A : Fin n → Point} {r : Fin n → ℤ} {d : ℤ}
    (hr : Span n A r d v) (hf : Aff f) :
    (∑ i, (r i : ℝ) * f (A i)) = (d : ℝ) * f v := by
  obtain ⟨c,x,y,eq⟩ := hf
  have one (i) : (r i : ℝ)*f (A i) =
      (r i : ℝ)*c + ((r i * (A i).1 : ℤ) : ℝ)*x + ((r i * (A i).2 : ℤ) : ℝ)*y := by
    rw [eq,Int.cast_mul,Int.cast_mul]
    ring
  simp only [one,sum_add_distrib,← sum_mul,← Int.cast_sum,hr.1,hr.2.1,hr.2.2]
  rw [eq,Int.cast_mul,Int.cast_mul]
  ring


section Signals

/-! ## True continuous norms of rows

There are three sites, with zero total allowed at a dummy site.
The empty factor is one even at a zero of the underlying linear
polynomial. All logarithms of maxima are of positive numbers.
-/

abbrev Sites := Fin 3 → ℂ

def interval : Set ℝ := Set.Icc (-1) 1

def copies (q : ℤ) (u : Point) (j : Fin 3) : ℤ :=
  if j = 0 then u.1 else if j = 1 then u.2 else third q u

def distance (Z : Sites) (t : ℝ) (j : Fin 3) := ‖(t : ℂ) - Z j‖

def amplitude (Z : Sites) (q : ℤ) (u : Point) (t : ℝ) : ℂ :=
  ∏ j, ((t : ℂ) - Z j) ^ (copies q u j).toNat

def mass (Z : Sites) (q : ℤ) (u : Point) (t : ℝ) : ℝ :=
  ∏ j, distance Z t j ^ (copies q u j).toNat

def peak (Z : Sites) (q : ℤ) (u : Point) : ℝ := sSup (mass Z q u '' interval)

def logCost (Z : Sites) (L : ℝ) (q : ℤ) (u : Point) : ℝ := L * Real.log (peak Z q u)

def Maximizes (Z : Sites) (q : ℤ) (u : Point) (t : ℝ) : Prop :=
  peak Z q u = mass Z q u t

def Safe (Z : Sites) (q : ℤ) (u : Point) (t : ℝ) : Prop :=
  ∀ j, (t : ℂ) = Z j → copies q u j = 0

def atPoint (Z : Sites) (L : ℝ) (t : ℝ) (q : ℤ) (u : Point) : ℝ :=
  ∑ j, (copies q u j : ℝ) * (L * Real.log (distance Z t j))

variable {Z : Sites} {L t : ℝ}

theorem copies_nonneg (hu : Counts q u) (j : Fin 3) : 0 ≤ copies q u j := by
  unfold copies
  split_ifs
  · exact hu.1
  · exact hu.2.1
  · exact hu.2.2

theorem count_aff (q : ℤ) (j : Fin 3) : Aff (fun v => (copies q v j : ℝ)) := by
  unfold copies
  by_cases h0 : j = 0
  · exact ⟨0,1,0,by simp [h0]⟩
  by_cases h1 : j = 1
  · exact ⟨0,0,1,by simp [h0,h1]⟩
  refine ⟨(q:ℝ),-1,-1,?_⟩
  intro v
  simp only [if_neg h0,if_neg h1,third,Int.cast_sub]
  ring

theorem atPoint_score (Z : Sites) (L t : ℝ) (q : ℤ) (u : Point) :
    atPoint Z L t q u = score q u (L*Real.log (distance Z t 0))
      (L*Real.log (distance Z t 1)) (L*Real.log (distance Z t 2)) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [atPoint,Fin.sum_univ_three,copies,score,h20,h21]

theorem score_aff (q : ℤ) (A B C : ℝ) : Aff (fun v => score q v A B C) := by
  refine ⟨(q:ℝ)*C,A-C,B-C,?_⟩
  intro v
  simp only [score,third,Int.cast_sub]
  ring

theorem atPoint_aff (Z : Sites) (L t : ℝ) (q : ℤ) : Aff (atPoint Z L t q) := by
  have ref := score_aff q (L*Real.log (distance Z t 0)) (L*Real.log (distance Z t 1))
    (L*Real.log (distance Z t 2))
  obtain ⟨C,X,Y,hf⟩ := ref
  refine ⟨C,X,Y,?_⟩
  intro v
  exact (atPoint_score _ _ _ _ _).trans (hf v)

theorem amplitude_norm (Z : Sites) (q : ℤ) (u : Point) (t : ℝ) :
    ‖amplitude Z q u t‖ = mass Z q u t := by
  simp only [amplitude,mass,distance,norm_prod,norm_pow]

theorem mass_nonneg (Z : Sites) (q : ℤ) (u : Point) (t : ℝ) : 0 ≤ mass Z q u t :=
  prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

theorem attained (Z : Sites) (q : ℤ) (u : Point) :
    ∃ t ∈ interval, Maximizes Z q u t ∧ ∀ y ∈ interval, mass Z q u y ≤ peak Z q u := by
  have h0 : interval.Nonempty := ⟨0, by constructor <;> norm_num⟩
  have hc : Continuous (mass Z q u) := by
    unfold mass distance
    exact continuous_finset_prod univ fun j _ =>
      (Complex.continuous_ofReal.sub (continuous_const (y := Z j))).norm.pow _
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn h0 hc.continuousOn
  have hg : IsGreatest (mass Z q u '' interval) (mass Z q u t) := by
    refine ⟨⟨t,ht,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmax hy
  have he : peak Z q u = mass Z q u t := hg.csSup_eq
  exact ⟨t,ht,he,fun _ hy => (hmax hy).trans_eq he.symm⟩

theorem below_peak (ht : t ∈ interval) (Z : Sites) (q : ℤ) (u : Point) :
    mass Z q u t ≤ peak Z q u := by
  obtain ⟨_,_,_,h⟩ := attained Z q u
  exact h t ht

theorem safe_power (h : Safe Z q u t) (j : Fin 3) :
    0 < distance Z t j ^ (copies q u j).toNat := by
  by_cases eq : (t : ℂ) = Z j
  · rw [h j eq,Int.toNat_zero,pow_zero]
    exact zero_lt_one
  · exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr eq)) _

theorem safe_mass (h : Safe Z q u t) : 0 < mass Z q u t :=
  prod_pos fun j _ => safe_power h j

theorem peak_pos (Z : Sites) (q : ℤ) (u : Point) : 0 < peak Z q u := by
  have inf : interval.Infinite := Set.Icc_infinite (by norm_num : (-1:ℝ) < 1)
  obtain ⟨t,ht,avoid⟩ := inf.exists_not_mem_finset (univ.image (fun i => (Z i).re))
  have hs : Safe Z q u t := by
    intro j eq
    exact (avoid (mem_image.mpr ⟨j,mem_univ _,by simp [← eq]⟩)).elim
  exact (safe_mass hs).trans_le (below_peak ht _ _ _)

theorem safe_at_maximum (hu : Counts q u) (he : Maximizes Z q u t) : Safe Z q u t := by
  intro j eq
  by_contra ne
  have hx := copies_nonneg hu j
  have nonzero : (copies q u j).toNat ≠ 0 := by omega
  have hz : mass Z q u t = 0 := by
    apply prod_eq_zero (mem_univ j)
    rw [distance,eq,sub_self,norm_zero,zero_pow nonzero]
  exact (peak_pos Z q u).ne' ((show peak Z q u = mass Z q u t from he).trans hz)

theorem safe_identity (hu : Counts q u) (hs : Safe Z q u t) (L : ℝ) :
    atPoint Z L t q u = L * Real.log (mass Z q u t) := by
  rw [mass,Real.log_prod,atPoint,mul_sum]
  · apply sum_congr rfl
    intro j _
    have hc : ((copies q u j).toNat : ℝ) = (copies q u j : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (copies_nonneg hu j)
    rw [Real.log_pow,hc]
    ring
  · intro j _
    exact (safe_power hs j).ne'

theorem point_bound (hu : Counts q u) (hs : Safe Z q u t) (ht : t ∈ interval)
    (hL : 0 ≤ L) : atPoint Z L t q u ≤ logCost Z L q u := by
  rw [safe_identity hu hs,logCost]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (safe_mass hs) (below_peak ht _ _ _)) hL

theorem point_equal (hu : Counts q u) (he : Maximizes Z q u t) (L : ℝ) :
    atPoint Z L t q u = logCost Z L q u := by
  rw [safe_identity hu (safe_at_maximum hu he),logCost]
  rw [show peak Z q u = mass Z q u t from he]

/-- A safe oracle probe and the three coordinate enclosures imply
the abstract support hypotheses for every legal count row. -/
theorem real_witness (hD : ∀ u, D u → Counts q u) (ht : t ∈ interval)
    (hL : 0 ≤ L) (all : ∀ j, (t : ℂ) ≠ Z j)
    (low : (o.lo w : ℝ) ≤ L * Real.log (mass Z q w t)) (hw : D w)
    (h1 : (o.test w).x ≤ L*Real.log (distance Z t 0) ∧
      L*Real.log (distance Z t 0) ≤ (o.test w).x + 2)
    (h2 : (o.test w).y ≤ L*Real.log (distance Z t 1) ∧
      L*Real.log (distance Z t 1) ≤ (o.test w).y + 2)
    (h3 : (o.test w).z ≤ L*Real.log (distance Z t 2) ∧
      L*Real.log (distance Z t 2) ≤ (o.test w).z + 2) :
    Witness D q (logCost Z L q) o w (L*Real.log (distance Z t 0))
      (L*Real.log (distance Z t 1)) (L*Real.log (distance Z t 2)) := by
  have safe (u) : Safe Z q u t := fun i h => (all i h).elim
  refine ⟨?_,?_,h1,h2,h3⟩
  · intro v hv
    rw [← atPoint_score]
    exact point_bound (hD v hv) (safe _) ht hL
  · rw [← atPoint_score,safe_identity (hD _ hw) (safe _)]
    exact low

theorem span_copies {A : Fin n → Point} {r : Fin n → ℤ} {d : ℤ}
    (hr : Span n A r d v) (q : ℤ) (j : Fin 3) :
    (∑ i, r i * copies q (A i) j) = d * copies q v j := by
  have h := span_affine hr (count_aff q j)
  exact_mod_cast h

theorem anchor_mem (a b c : Point) (i : Fin 3) : InTriple a b c (anchors a b c i) := by
  unfold anchors InTriple
  split_ifs <;> simp

theorem anchor_all {R : Point → Prop} (ha : R a) (hb : R b) (hc : R c) (i : Fin 3) :
    R (anchors a b c i) := by
  unfold anchors
  split_ifs <;> assumption

/-! ## Exact witnesses from the anchors with positive weights

If the anchors with positive weights all attain their peak at one
point, their affine combination yields a lower bound for the exact
log norm of the target. An inactive site may coincide with that
point. The signed count identity prevents this site from becoming
active in the target or in a negatively weighted anchor.
-/

section Signed

variable {A : Fin n → Point} {r : Fin n → ℤ} {d : ℤ}

theorem zero_forces_zero (h : Span n A r d v) (hd : 0 < d) (hv : Counts q v)
    (rows : ∀ i, Counts q (A i)) (j : Fin 3)
    (zero : ∀ i, 0 < r i → copies q (A i) j = 0) :
    copies q v j = 0 ∧ ∀ i, r i < 0 → copies q (A i) j = 0 := by
  have term (i) : r i * copies q (A i) j ≤ 0 := by
    rcases le_or_gt (r i) 0 with le | gt
    · exact mul_nonpos_of_nonpos_of_nonneg le (copies_nonneg (rows _) j)
    · rw [zero i gt,mul_zero]
  have target : copies q v j = 0 := by
    have low := copies_nonneg hv j
    have upper : d * copies q v j ≤ 0 := by
      rw [← span_copies h q j]
      exact sum_nonpos fun i _ => term i
    exact le_antisymm ((mul_le_mul_left hd).mp (by simpa only [mul_zero] using upper)) low
  refine ⟨target,?_⟩
  intro i hi
  have lower : (∑ t, r t * copies q (A t) j) ≤ r i * copies q (A i) j :=
    by
      rw [← add_sum_erase _ _ (mem_univ i)]
      exact add_le_of_nonpos_right (sum_nonpos fun t _ => term t)
  rw [span_copies h q j,target,mul_zero] at lower
  exact (mul_eq_zero.mp (le_antisymm (term i) lower)).resolve_left hi.ne

theorem signed_safe (h : Span n A r d v) (hd : 0 < d) (hv : Counts q v)
    (rows : ∀ i, Counts q (A i))
    (active : ∀ i, 0 < r i → Maximizes Z q (A i) t) :
    Safe Z q v t ∧ ∀ i, r i < 0 → Safe Z q (A i) t := by
  have zero (j) (e : (t : ℂ) = Z j) (i) (hi : 0 < r i) :
      copies q (A i) j = 0 := safe_at_maximum (rows i) (active i hi) j e
  exact ⟨fun j e => (zero_forces_zero h hd hv rows j (zero _ e)).1,
    fun i hi j e => (zero_forces_zero h hd hv rows j (zero _ e)).2 i hi⟩

/-- Weighted exact lower bound, with no approximation margin. -/
theorem signed_lower (h : Span n A r d v) (hd : 0 < d) (hv : Counts q v)
    (rows : ∀ i, Counts q (A i)) (hL : 0 ≤ L) (ht : t ∈ interval)
    (active : ∀ i, 0 < r i → Maximizes Z q (A i) t) :
    (∑ i, (r i : ℝ) * logCost Z L q (A i)) ≤ (d : ℝ)*logCost Z L q v := by
  obtain ⟨safeV,safeRows⟩ := signed_safe h hd hv rows active
  have bound := mul_le_mul_of_nonneg_left (point_bound hv safeV ht hL)
    (Int.cast_nonneg.mpr hd.le)
  rw [← span_affine h (atPoint_aff Z L t q)] at bound
  refine le_trans (sum_le_sum ?_) bound
  intro i _
  rcases lt_trichotomy (r i) 0 with neg | zero | pos
  · exact mul_le_mul_of_nonpos_left (point_bound (rows i) (safeRows i neg) ht hL)
      (Int.cast_nonpos.mpr neg.le)
  · simp [zero]
  · rw [point_equal (rows i) (active i pos)]

/-- One positive anchor always has a maximizing point. -/
theorem single_active {i : Fin n} (Z : Sites) (q : ℤ) (A : Fin n → Point)
    (h : ∀ j, 0 < r j → j = i) :
    ∃ t ∈ interval, ∀ j, 0 < r j → Maximizes Z q (A j) t := by
  obtain ⟨t,ht,he,_⟩ := attained Z q (A i)
  exact ⟨t,ht,fun j hj => by rw [h j hj]; exact he⟩

end Signed

def SharedPositive (Z : Sites) (q : ℤ) (a b c v : Point) : Prop :=
  ∃ t ∈ interval, ∀ i, 0 < weights a b c v i → Maximizes Z q (anchors a b c i) t

theorem anchor_lower (indep : area a b c ≠ 0) (hv : Counts q v)
    (rows : ∀ i, Counts q (anchors a b c i)) (hL : 0 ≤ L)
    (shared : SharedPositive Z q a b c v) :
    interp a b c (logCost Z L q) v ≤ logCost Z L q v := by
  obtain ⟨t,ht,common⟩ := shared
  have h := span_anchors a b c v
  have hp := abs_pos.mpr indep
  have low := signed_lower h hp hv rows hL ht common
  apply (mul_le_mul_left (show (0:ℝ) < (|area a b c| : ℤ) by exact_mod_cast hp)).mp
  rw [← span_affine h (interp_aff _ _ _ _)]
  have e (i) := interp_touch indep (logCost Z L q) (anchor_mem a b c i)
  simp only [e]
  exact low

theorem exact_from_anchors {S : Plan n} {m : Point} (hs : Feasible D k m S)
    (ha : Counts q a) (hb : Counts q b) (hc : Counts q c) (indep : area a b c ≠ 0)
    (used : Used S (InTriple a b c)) (rows : ∀ v, D v → Counts q v)
    (hL : 0 ≤ L) (shared : ∀ v, D v → SharedPositive Z q a b c v) :
    Optimal D k m (logCost Z L q) S :=
  optimal_price hs used (interp_aff a b c _)
    (fun v hv => anchor_lower indep (rows _ hv) (anchor_all ha hb hc) hL (shared v hv))
    (fun _ hv => interp_touch indep _ hv)

/-! ## Products and the exact unit certificate -/

section Products

variable {m : Point} {S : Plan n}

theorem inventory (hs : Feasible D k m S) (q : ℤ) (j : Fin 3) :
    (∑ i, S.times i * copies q (S.row i) j) = copies (k*q) m j := by
  unfold copies
  by_cases h0 : j = 0
  · simpa only [h0,if_true] using hs.2.2.1
  by_cases h1 : j = 1
  · simpa only [if_neg h0,if_pos h1] using hs.2.2.2
  simpa only [if_neg h0,if_neg h1] using third_sum q hs

theorem inventory_nonneg (hs : Feasible D k m S) (hD : ∀ v, D v → Counts q v)
    (j : Fin 3) : 0 ≤ copies (k*q) m j := by
  rw [← inventory hs]
  exact sum_nonneg fun i _ => mul_nonneg (hs.1 i).2.le (copies_nonneg (hD _ (hs.1 i).1) j)

theorem inventory_cast (hs : Feasible D k m S) (hD : ∀ v, D v → Counts q v)
    (j : Fin 3) :
    (∑ i, (copies q (S.row i) j).toNat * (S.times i).toNat) =
    (copies (k*q) m j).toNat := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum,Int.toNat_of_nonneg (inventory_nonneg hs hD j),← inventory hs]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul,Int.toNat_of_nonneg (hs.1 i).2.le,
    Int.toNat_of_nonneg (copies_nonneg (hD _ (hs.1 i).1) j),mul_comm]

theorem product_identity (hs : Feasible D k m S) (hD : ∀ v, D v → Counts q v)
    (Z : Sites) (t : ℝ) :
    (∏ i, amplitude Z q (S.row i) t ^ (S.times i).toNat) = amplitude Z (k*q) m t := by
  simp only [amplitude,← prod_pow,← pow_mul]
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  rw [prod_pow_eq_pow_sum,inventory_cast hs hD]

theorem mass_identity (hs : Feasible D k m S) (hD : ∀ v, D v → Counts q v)
    (Z : Sites) (t : ℝ) :
    (∏ i, mass Z q (S.row i) t ^ (S.times i).toNat) = mass Z (k*q) m t := by
  simpa only [norm_prod,norm_pow,amplitude_norm] using
    congrArg (fun x : ℂ => ‖x‖) (product_identity hs hD Z t)

def normProduct (Z : Sites) (q : ℤ) (S : Plan n) :=
  ∏ i, peak Z q (S.row i) ^ (S.times i).toNat

def ratio (Z : Sites) (q k : ℤ) (m : Point) (S : Plan n) : ℝ :=
  normProduct Z q S / peak Z (k*q) m

theorem product_positive (Z : Sites) (q : ℤ) (S : Plan n) : 0 < normProduct Z q S :=
  prod_pos fun _ _ => pow_pos (peak_pos _ _ _) _

theorem one_le (hs : Feasible D k m S) (hD : ∀ v, D v → Counts q v) (Z : Sites) :
    1 ≤ ratio Z q k m S := by
  obtain ⟨t,ht,he,_⟩ := attained Z (k*q) m
  unfold Maximizes at he
  rw [ratio,le_div_iff₀ (peak_pos _ _ _),one_mul,he,← mass_identity hs hD]
  exact prod_le_prod (fun _ _ => pow_nonneg (mass_nonneg _ _ _ _) _)
    (fun _ _ => pow_le_pow_left₀ (mass_nonneg _ _ _ _) (below_peak ht _ _ _) _)

theorem full_log (hs : Feasible D k m S) (Z : Sites) (q : ℤ) (L : ℝ) :
    total S (logCost Z L q) - logCost Z L (k*q) m = L * Real.log (ratio Z q k m S) := by
  rw [ratio,Real.log_div (product_positive _ _ _).ne' (peak_pos _ _ _).ne',
    normProduct,Real.log_prod]
  · simp only [logCost,total,mul_sub,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    have cast : ((S.times i).toNat : ℝ) = (S.times i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hs.1 i).2.le
    rw [Real.log_pow,cast]
    ring
  · exact fun _ _ => (pow_pos (peak_pos _ _ _) _).ne'

/-- Any common maximizing point makes the plan globally optimal. -/
theorem unit (hs : Feasible D k m S) (hD : ∀ v, D v → Counts q v) (ht : t ∈ interval)
    (all : ∀ i, Maximizes Z q (S.row i) t) : ratio Z q k m S = 1 := by
  apply le_antisymm _ (one_le hs hD Z)
  rw [ratio,div_le_iff₀ (peak_pos _ _ _),one_mul,normProduct]
  unfold Maximizes at all
  simp only [all,mass_identity hs hD]
  exact below_peak ht _ _ _

theorem identical_row (hs : Feasible D k m S) (hD : ∀ v, D v → Counts q v)
    (Z : Sites) (same : ∀ i, S.row i = u) : ratio Z q k m S = 1 := by
  obtain ⟨t,ht,e,_⟩ := attained Z q u
  exact unit hs hD ht (fun i => by rw [same]; exact e)

theorem distance_sq (Z : Sites) (j : Fin 3) (t : ℝ) :
    distance Z t j ^ 2 = (t - (Z j).re)^2 + (Z j).im^2 := by
  simp only [distance,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem endpoint_max {e : ℝ} (he : e = -1 ∨ e = 1)
    (prefer : ∀ j, copies q u j ≠ 0 → e * (Z j).re ≤ 0) : Maximizes Z q u e := by
  have inside : e ∈ interval := by rcases he with rfl | rfl <;> constructor <;> norm_num
  obtain ⟨t,ht,mx,_⟩ := attained Z q u
  have h2 : t^2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)]
  unfold Maximizes at *
  apply le_antisymm _ (below_peak inside _ _ _)
  rw [mx]
  apply prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _)
  intro j _
  by_cases empty : copies q u j = 0
  · simp [empty]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  change distance Z t j ^ 2 ≤ distance Z e j ^ 2
  rw [distance_sq,distance_sq]
  have h := prefer j empty
  rcases he with rfl | rfl
  · have hn : 0 ≤ (Z j).re := by linarith only [h]
    linarith only [h2,mul_nonneg (sub_nonneg.mpr ht.1) hn]
  · have hn : (Z j).re ≤ 0 := by linarith only [h]
    linarith only [h2,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hn]

end Products

end Signals

/-! ## Why at most three tight rows suffice

On a face of the lower hull an integer average of tight rows is
impossible unless all positive weights concentrate at one point.
Subtract integer parts from the proposed repetitions. With at most
three rows, nonzero remainders give either one integer average or
its complement. This proves integrality directly.
-/

section Geometry

variable {A : Fin n → Point} {r W : Fin n → ℤ} {d : ℤ} {m : Point}

/-- The integer hull condition needed here is that taking a weighted
average of admissible rows stays admissible whenever that average is
integral. Every domain given by linear inequalities has this property. -/
def Closed (D : Domain) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Point) (r : Fin n → ℤ) (d : ℤ) (v : Point),
    0 < d → (∀ i, D (A i)) → (∀ i, 0 ≤ r i) → Span n A r d v → D v

theorem span_eval (hr : Span n A r d v) (p : Plane) :
    (∑ i, r i * eval p (A i)) = d * eval p v := by
  have h := span_affine hr (eval_aff p)
  exact_mod_cast h

theorem closed_polygon (rows : Finset Row) : Closed (Inside rows) := by
  intro n A r d v hd hA pos span R hR
  have eq := span_eval span (Plane.mk 0 R.normal)
  simp only [eval,zero_add] at eq
  have hs := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (show dot R.normal (A i) ≤ R.limit from hA i R hR) (pos i)
  rw [eq,← sum_mul,span.1] at hs
  exact (mul_le_mul_left hd).mp hs

/-- Tightness means equality with a global lower price. -/
def TightRows (D : Domain) (o : Oracle) (p : Price) (A : Fin n → Point) : Prop :=
  LowerPrice D o p ∧ (∀ i, D (A i) ∧ Contact o p (A i)) ∧ Function.Injective A

theorem no_average (h : Reliable D q f o) (closed : Closed D) (ha : TightRows D o p A)
    (hd : 0 < d) (hr : ∀ i, 0 ≤ r i ∧ r i < d) (span : Span n A r d v) : False := by
  have hv := closed _ A r d v hd (fun i => (ha.2.1 i).1) (fun i => (hr i).1) span
  have off : ∃ i, 0 < r i ∧ A i ≠ v := by
    by_contra! he
    have anypos : ∃ i, 0 < r i := by
      by_contra! neg
      have no := sum_nonpos (s := univ) fun i _ => neg i
      rw [span.1] at no
      omega
    obtain ⟨i,hi⟩ := anypos
    have singleton : (∑ j, r j) = r i := by
      rw [sum_eq_single i]
      · intro j _ hne
        exact le_antisymm (le_of_not_gt fun hj =>
          hne (ha.2.2 ((he j hj).trans (he i hi).symm))) (hr j).1
      · exact fun h => (h (mem_univ i)).elim
    exact (hr i).2.ne (singleton.symm.trans span.1)
  obtain ⟨i,pos,ne⟩ := off
  have lt : (∑ j, r j * eval (support o v) (A j)) < ∑ j, r j * height o (A j) := by
    apply sum_lt_sum
    · exact fun j _ => mul_le_mul_of_nonneg_left
        (support_valid h hv (ha.2.1 j).1) (hr j).1
    · refine ⟨i,mem_univ _,mul_lt_mul_of_pos_left ?_ pos⟩
      have := support_strict h hv (ha.2.1 i).1 ne
      omega
  rw [span_eval span,support_touch] at lt
  have eq : (∑ j, r j * eval p.plane (A j)) =
      p.den * ∑ j, r j * height o (A j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show eval p.plane (A j) = p.den * height o (A j) from (ha.2.1 j).2]
    ring
  rw [span_eval span] at eq
  linarith only [eq,mul_le_mul_of_nonneg_left (ha.1 v hv) hd.le,
    mul_lt_mul_of_pos_left lt p.positive]

/-- Clearing the denominator in a representation of the inventory
by contact rows. The weights may be signed for the divisibility step. -/
structure Cleared (A : Fin n → Point) (W : Fin n → ℤ) (d k : ℤ) (m : Point) : Prop where
  count : (∑ i, W i) = d*k
  first : (∑ i, W i * (A i).1) = d*m.1
  second : (∑ i, W i * (A i).2) = d*m.2

def weightedPoint (A : Fin n → Point) (W : Fin n → ℤ) : Point :=
  (∑ i, W i * (A i).1, ∑ i, W i * (A i).2)

theorem minus_integer_parts {W B : Fin n → ℤ} {m : Point}
    (h : Cleared A W d k m) :
    Cleared A (fun i => W i - d*B i) d (k-∑ i, B i) (m-weightedPoint A B) := by
  constructor
  · rw [sum_sub_distrib,h.count,← mul_sum,mul_sub]
  · simp only [weightedPoint,Prod.fst_sub,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,
      h.first,mul_sub]
  · simp only [weightedPoint,Prod.snd_sub,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,
      h.second,mul_sub]

theorem complement_parts {m : Point} (h : Cleared A r d 2 m) (hn : n = 3) :
    Span n A (fun i => d - r i) d (weightedPoint A (fun _ => 1) - m) := by
  refine ⟨?_,?_,?_⟩
  · rw [sum_sub_distrib,h.count,sum_const,card_univ,Fintype.card_fin,hn,nsmul_eq_mul]
    norm_num
    ring
  · simp only [weightedPoint,Prod.fst_sub,sub_mul,one_mul,sum_sub_distrib,
      ← mul_sum,h.first,mul_sub]
  · simp only [weightedPoint,Prod.snd_sub,sub_mul,one_mul,sum_sub_distrib,
      ← mul_sum,h.second,mul_sub]

def Residues (A : Fin n → Point) (W : Fin n → ℤ) (d : ℤ) : Prop :=
  ∃ (r : Fin n → ℤ) (v : Point), Span n A r d v ∧
    (∀ i, 0 ≤ r i ∧ r i < d) ∧
    (∀ i j, d ∣ r i * W j - W i * r j)

theorem complementary (hd : 0 < d) (hn : n ≤ 3) (hc : Cleared A r d k m)
    (hr : ∀ i, 0 ≤ r i ∧ r i < d) (pos : ∃ i, 0 < r i)
    (same : ∀ i j, d ∣ r i * W j - W i * r j) : Residues A W d := by
  obtain ⟨i,pi⟩ := pos
  have posK : 0 < k := by
    have hx : r i ≤ ∑ j, r j := single_le_sum (fun j _ => (hr j).1) (mem_univ i)
    rw [hc.count] at hx
    exact pos_of_mul_pos_right (pi.trans_le hx) hd.le
  have less : k < (n : ℤ) := by
    have ht : (∑ j, r j) < ∑ _ : Fin n, d :=
      sum_lt_sum (fun j _ => (hr j).2.le) ⟨i,mem_univ _,(hr i).2⟩
    rw [hc.count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℤ)] at ht
    exact (mul_lt_mul_left hd).mp ht
  rcases show k = 1 ∨ (k = 2 ∧ n = 3) by omega with one | ⟨two,three⟩
  · subst k
    exact ⟨r,m,⟨by simpa using hc.count,hc.first,hc.second⟩,hr,same⟩
  · subst k
    have positive (j) : 0 < r j := by
      by_contra! bad
      have hn : (univ.erase j).card = 2 := by
        rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,three]
      have lt : (∑ i ∈ univ.erase j, r i) < ∑ _ ∈ univ.erase j, d := by
        obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (univ.erase j).card)
        exact sum_lt_sum (fun i _ => (hr i).2.le) ⟨b,hb,(hr b).2⟩
      rw [sum_const,hn,nsmul_eq_mul] at lt
      have total := hc.count
      rw [← add_sum_erase _ _ (mem_univ j)] at total
      have le : r j = 0 := le_antisymm bad (hr j).1
      rw [le,zero_add] at total
      rw [total] at lt
      norm_num at lt
      linarith only [lt]
    refine ⟨_,_,complement_parts hc three,
      fun j => ⟨sub_nonneg.mpr (hr j).2.le,sub_lt_self d (positive j)⟩,?_⟩
    intro j l
    obtain ⟨z,hz⟩ := same j l
    refine ⟨W l - W j - z,?_⟩
    linarith only [hz]

theorem find_residues (hd : 0 < d) (hn : n ≤ 3) (hc : Cleared A W d k m)
    (fractional : ¬ ∀ i, W i = d * (W i / d)) : Residues A W d := by
  let B := fun i => W i / d
  have rem (i) : 0 ≤ W i - d * B i ∧ W i - d*B i < d := by
    rw [show W i - d * B i = W i % d from (Int.emod_def _ _).symm]
    exact ⟨Int.emod_nonneg _ hd.ne',Int.emod_lt_of_pos _ hd⟩
  apply complementary hd hn (minus_integer_parts (B := B) hc) rem
  · push_neg at fractional
    obtain ⟨i,hi⟩ := fractional
    exact ⟨i,lt_of_le_of_ne (rem i).1 (Ne.symm (sub_ne_zero.mpr hi))⟩
  · intro i j
    exact ⟨W i * B j - B i * W j, by ring⟩

/-- If at most three distinct contact rows represent an integral
inventory with rational repetitions, the repetitions are integral. -/
theorem integral_repetitions
    (h : Reliable D q f o) (closed : Closed D) (ha : TightRows D o p A)
    (hd : 0 < d) (hn : n ≤ 3) (hc : Cleared A W d k m) :
    ∀ i, W i = d * (W i / d) := by
  by_contra fractional
  obtain ⟨r,v,span,bounds,_⟩ := find_residues hd hn hc fractional
  exact no_average h closed ha hd bounds span

/-- Direct reconstruction of a plan from a small rational
decomposition with zero weights removed. -/
theorem rational_to_plan
    (h : Reliable D q f o) (closed : Closed D) (ha : TightRows D o p A)
    (hd : 0 < d) (hn : n ≤ 3) (hc : Cleared A W d k m) (pos : ∀ i, 0 < W i) :
    Feasible D k m (Plan.mk A (fun i => W i / d)) := by
  have eq := integral_repetitions h closed ha hd hn hc
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact ⟨(ha.2.1 i).1,pos_of_mul_pos_right ((pos i).trans_eq (eq i)) hd.le⟩
  · apply mul_left_cancel₀ hd.ne'
    rw [mul_sum,← hc.count]
    exact sum_congr rfl fun i _ => (eq i).symm
  · apply mul_left_cancel₀ hd.ne'
    rw [mul_sum,← hc.first]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc]
    exact congrArg (fun t => t * (A i).1) (eq i).symm
  · apply mul_left_cancel₀ hd.ne'
    rw [mul_sum,← hc.second]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc]
    exact congrArg (fun t => t * (A i).2) (eq i).symm

end Geometry

/-! ## Reducing a rational contact representation

Any four distinct rows in the plane have a nonzero integer
dependence after adjoining a constant coordinate. We include
the collinear case. The reduction needs no general position
assumption on the polygon.
-/

section Dependence

variable {A : Fin n → Point}

def Homogeneous (A : Fin n → Point) (R : Fin n → ℤ) : Prop :=
  (∑ i, R i) = 0 ∧ (∑ i, R i * (A i).1) = 0 ∧ (∑ i, R i * (A i).2) = 0

theorem four_relation (a b c d : Point) (ne : a ≠ b) :
    ∃ x y z t : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) ∧ x+y+z+t = 0 ∧
      x*a.1 + y*b.1 + z*c.1 + t*d.1 = 0 ∧ x*a.2 + y*b.2 + z*c.2 + t*d.2 = 0 := by
  by_cases h : area a b c = 0
  · simp only [area,det,Prod.fst_sub,Prod.snd_sub] at h
    by_cases h1 : a.1 = b.1
    · have h2 : a.2 - b.2 ≠ 0 := sub_ne_zero.mpr fun e => ne (Prod.ext h1 e)
      refine ⟨b.2-c.2,c.2-a.2,a.2-b.2,0,Or.inr (Or.inr (Or.inl h2)),?_,?_,?_⟩
      · ring
      · linarith only [h]
      · ring
    · refine ⟨b.1-c.1,c.1-a.1,a.1-b.1,0,
        Or.inr (Or.inr (Or.inl (sub_ne_zero.mpr h1))),?_,?_,?_⟩
      · ring
      · ring
      · linarith only [h]
  · refine ⟨area d b c,area d c a,area d a b,-area a b c,
      Or.inr (Or.inr (Or.inr (neg_ne_zero.mpr h))),?_,?_,?_⟩
    · rw [area_sum,add_neg_cancel]
    · rw [area_x,neg_mul,add_neg_cancel]
    · rw [area_y,neg_mul,add_neg_cancel]

def fourVector (i j l s : Fin n) (x y z t : ℤ) (m : Fin n) : ℤ :=
  (if m = i then x else 0) + (if m = j then y else 0) +
    (if m = l then z else 0) + (if m = s then t else 0)

theorem four_sum (i j l s : Fin n) (x y z t : ℤ) (f : Fin n → ℤ) :
    (∑ m, fourVector i j l s x y z t m * f m) =
      x*f i + y*f j + z*f l + t*f s := by
  simp [fourVector,add_mul,ite_mul,sum_add_distrib]

theorem dependence (A : Fin n → Point) (hn : 4 ≤ n) :
    ∃ R : Fin n → ℤ, Homogeneous A R ∧ ∃ i, R i ≠ 0 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let l : Fin n := ⟨2,by omega⟩
  let s : Fin n := ⟨3,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have il : i ≠ l := by simp [i,l]
  have iq : i ≠ s := by simp [i,s]
  have jl : j ≠ l := by simp [j,l]
  have jq : j ≠ s := by simp [j,s]
  have lq : l ≠ s := by simp [l,s]
  by_cases eq : A i = A j
  · let R := fourVector i j l s 1 (-1) 0 0
    refine ⟨R,⟨?_,?_,?_⟩,i,by simp [R,fourVector,ij]⟩
    · simp [R,fourVector,sum_add_distrib]
    · simpa only [eq,one_mul,neg_one_mul,zero_mul,add_neg_cancel,zero_add] using
        four_sum i j l s 1 (-1) 0 0 (fun k => (A k).1)
    · simpa only [eq,one_mul,neg_one_mul,zero_mul,add_neg_cancel,zero_add] using
        four_sum i j l s 1 (-1) 0 0 (fun k => (A k).2)
  obtain ⟨x,y,z,t,nonzero,ct,first,last⟩ :=
    four_relation (A i) (A j) (A l) (A s) eq
  let R := fourVector i j l s x y z t
  refine ⟨R,⟨?_,?_,?_⟩,?_⟩
  · have eq := four_sum i j l s x y z t (fun _ => 1)
    simpa only [mul_one,ct] using eq
  · exact (four_sum i j l s x y z t fun k => (A k).1).trans first
  · exact (four_sum i j l s x y z t fun k => (A k).2).trans last
  · rcases nonzero with h | h | h | h
    · exact ⟨i,by simpa [R,fourVector,ij,il,iq] using h⟩
    · exact ⟨j,by simpa [R,fourVector,ij.symm,jl,jq] using h⟩
    · exact ⟨l,by simpa [R,fourVector,il.symm,jl.symm,lq] using h⟩
    · exact ⟨s,by simpa [R,fourVector,iq.symm,jq.symm,lq.symm] using h⟩

theorem positive_term {R : Fin n → ℤ} (hR : Homogeneous A R) (ne : ∃ i, R i ≠ 0) :
    ∃ i, 0 < R i := by
  obtain ⟨i,hi⟩ := ne
  by_contra! all
  have neg := sum_lt_sum (s := univ) (f := R) (g := fun _ => 0)
    (fun j _ => all j) ⟨i,mem_univ _,lt_of_le_of_ne (all i) hi⟩
  rw [sum_const_zero,hR.1] at neg
  exact lt_irrefl _ neg

theorem choose_pivot {R W : Fin n → ℤ} (hW : ∀ i, 0 ≤ W i) (some : ∃ i, 0 < R i) :
    ∃ i, 0 < R i ∧ ∀ j, 0 ≤ R i * W j - W i * R j := by
  let S := univ.filter fun j => 0 < R j
  have any : S.Nonempty := by
    obtain ⟨i,hi⟩ := some
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  obtain ⟨i,hi,minimal⟩ := exists_min_image S (fun j => (W j : ℝ) / (R j : ℝ)) any
  have pos := (mem_filter.mp hi).2
  refine ⟨i,pos,?_⟩
  intro j
  by_cases h : 0 < R j
  · have lt : (W i : ℝ) / R i ≤ (W j : ℝ) / R j :=
      minimal j (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [div_le_div_iff₀ (by exact_mod_cast pos) (by exact_mod_cast h)] at lt
    rw [sub_nonneg,mul_comm (R i)]
    exact_mod_cast lt
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (hW i) (le_of_not_gt h)).trans
      (mul_nonneg pos.le (hW j)))

end Dependence

section Compression

variable {m : Point} {d : ℤ} {A : Fin n → Point} {W R : Fin n → ℤ}

theorem pivot_weights (hc : Cleared A W d k m) (hr : Homogeneous A R) (i : Fin n) :
    Cleared A (fun j => R i * W j - W i * R j) (R i*d) k m := by
  constructor
  · rw [sum_sub_distrib,← mul_sum,← mul_sum,hc.count,hr.1]
    ring
  · simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hc.first,hr.2.1,mul_zero,sub_zero]
  · simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hc.second,hr.2.2,mul_zero,sub_zero]

theorem erase_zero {A : Fin (n+1) → Point} {W : Fin (n+1) → ℤ} (i : Fin (n+1))
    (hc : Cleared A W d k m) (zero : W i = 0) :
    Cleared (A ∘ i.succAbove) (W ∘ i.succAbove) d k m := by
  obtain ⟨ht,hx,hy⟩ := hc
  rw [Fin.sum_univ_succAbove _ i,zero,zero_add] at ht
  rw [Fin.sum_univ_succAbove _ i,zero,zero_mul,zero_add] at hx hy
  exact ⟨ht,hx,hy⟩

theorem restrict_contacts {A : Fin (n+1) → Point} (ha : TightRows D o p A) (i : Fin (n+1)) :
    TightRows D o p (A ∘ i.succAbove) :=
  ⟨ha.1,fun _ => ha.2.1 _,ha.2.2.comp Fin.succAbove_right_injective⟩

/-- Remove a zero repetition, or produce one by an affine pivot.
The operation preserves the signed total and both site totals. -/
theorem reduce_contacts (hd : 0 < d)
    (hc : Cleared A W d k m) (hw : ∀ i, 0 ≤ W i)
    (need : ¬ (n ≤ 3 ∧ ∀ i, 0 < W i)) :
    ∃ W' : Fin n → ℤ, ∃ d' : ℤ, 0 < d' ∧ Cleared A W' d' k m ∧
      (∀ i, 0 ≤ W' i) ∧ ∃ i, W' i = 0 := by
  by_cases pos : ∀ i, 0 < W i
  · have large : 4 ≤ n := by
      have bad : ¬ n ≤ 3 := fun hn => need ⟨hn,pos⟩
      omega
    obtain ⟨R,hr,nonzero⟩ := dependence A large
    obtain ⟨i,hi,ok⟩ := choose_pivot hw (positive_term hr nonzero)
    exact ⟨_,_,mul_pos hi hd,pivot_weights hc hr i,ok,i,sub_eq_zero.mpr (mul_comm _ _)⟩
  · push_neg at pos
    obtain ⟨i,hi⟩ := pos
    exact ⟨W,d,hd,hc,hw,i,le_antisymm hi (hw i)⟩

/-- Rational membership in the convex hull of the contact set
suffices for an integral optimal allocation with at most three
distinct row types. There is no dependence on the number of slots. -/
theorem compact_plan (h : Reliable D q f o) (closed : Closed D) (ha : TightRows D o p A)
    (hd : 0 < d) (hc : Cleared A W d k m) (hw : ∀ i, 0 ≤ W i) :
    ∃ t ≤ 3, ∃ S : Plan t, Feasible D k m S ∧ TightRows D o p S.row := by
  induction n generalizing d with
  | zero =>
    have ok := rational_to_plan h closed ha hd (by decide) hc (fun i => Fin.elim0 i)
    exact ⟨0,by decide,_,ok,ha⟩
  | succ n ih =>
    by_cases ready : n+1 ≤ 3 ∧ ∀ i, 0 < W i
    · exact ⟨_,ready.1,_,rational_to_plan h closed ha hd ready.1 hc ready.2,ha⟩
    obtain ⟨W',d',hd',same,nonneg,i,zero⟩ := reduce_contacts hd hc hw ready
    exact ih (restrict_contacts ha i) hd' (erase_zero i same zero) (fun j => nonneg _)

/-- This is the lower hull theorem for the regularized integer
height, conditional only on the supporting price and rational
contact representation, the row domain and the norm enclosures. -/
theorem hull_optimum (h : Reliable D q f o) (closed : Closed D) (ha : TightRows D o p A)
    (hd : 0 < d) (hc : Cleared A W d k m) (hw : ∀ i, 0 ≤ W i) :
    ∃ t ≤ 3, ∃ S : Plan t, Optimal D k m (fun u => height o u) S ∧
      TightRows D o p S.row := by
  obtain ⟨t,ht,S,ok,tight⟩ := compact_plan h closed ha hd hc hw
  refine ⟨t,ht,S,?_,tight⟩
  have lower (v) (hv : D v) : quote p v ≤ (height o v : ℝ) := by
    rw [quote,div_le_iff₀ (quote_den p),mul_comm]
    exact_mod_cast tight.1 v hv
  exact optimal_price ok (M := Contact o p) (fun i => (tight.2.1 i).2)
    (quote_aff p) lower (fun _ hv => quote_touch hv)

end Compression

/-! ## A direct lower hull theorem for any convex row cost

The following proof does not require a supporting price. Starting
from any rational mixture, eliminate one row at a time without
raising the cost. At three or fewer rows, a lattice average gives
a replacement that strictly decreases the common denominator.
This also handles lower-dimensional faces.
-/

section Fractional

variable {A : Fin n → Point} {W R : Fin n → ℤ} {d : ℤ} {m : Point} {B : ℝ}

def bill (A : Fin n → Point) (W : Fin n → ℤ) (f : Cost) : ℝ :=
  ∑ i, (W i : ℝ)*f (A i)

structure Mix (D : Domain) (f : Cost) (k : ℤ) (m : Point) (B : ℝ)
    (A : Fin n → Point) (W : Fin n → ℤ) (d : ℤ) : Prop where
  domain : ∀ i, D (A i)
  den : 0 < d
  counts : Cleared A W d k m
  nonneg : ∀ i, 0 ≤ W i
  bound : bill A W f ≤ (d : ℝ)*B

def Achieved (D : Domain) (f : Cost) (k : ℤ) (m : Point) (B : ℝ) : Prop :=
  ∃ t ≤ 3, ∃ S : Plan t, Feasible D k m S ∧ total S f ≤ B

theorem plan_mix {S : Plan n} (hs : Feasible D k m S) (f : Cost) :
    Mix D f k m (total S f) S.row S.times 1 := by
  refine ⟨fun i => (hs.1 i).1,by decide,?_,fun i => (hs.1 i).2.le,?_⟩
  · exact ⟨by rw [one_mul,hs.2.1],by rw [one_mul,hs.2.2.1],by rw [one_mul,hs.2.2.2]⟩
  · simp only [Int.cast_one,one_mul,bill,total,le_refl]

theorem integral_mix (mix : Mix D f k m B A W d)
    (eq : ∀ i, W i = d * (W i / d)) (pos : ∀ i, 0 < W i) (hn : n ≤ 3) :
    Achieved D f k m B := by
  have hd := mix.den
  let V := fun i => W i / d
  refine ⟨n,hn,⟨A,V⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i
    exact ⟨mix.domain i,pos_of_mul_pos_right ((pos i).trans_eq (eq i)) hd.le⟩
  · apply mul_left_cancel₀ hd.ne'
    rw [mul_sum,← mix.counts.count]
    exact sum_congr rfl fun i _ => (eq i).symm
  · apply mul_left_cancel₀ hd.ne'
    rw [mul_sum,← mix.counts.first]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc]
    exact congrArg (fun t => t * (A i).1) (eq i).symm
  · apply mul_left_cancel₀ hd.ne'
    rw [mul_sum,← mix.counts.second]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc]
    exact congrArg (fun t => t * (A i).2) (eq i).symm
  · apply (mul_le_mul_left (show (0:ℝ) < d by exact_mod_cast hd)).mp
    refine le_trans (le_of_eq ?_) mix.bound
    rw [total,mul_sum,bill]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc,← Int.cast_mul]
    change ((d * (W i / d) : ℤ) : ℝ)*f (A i) = (W i : ℝ)*f (A i)
    rw [← eq i]

theorem orient_relation (hn : 4 ≤ n) (A : Fin n → Point) (f : Cost) :
    ∃ R : Fin n → ℤ, Homogeneous A R ∧ (∃ i, R i ≠ 0) ∧ 0 ≤ bill A R f := by
  obtain ⟨R,hR,ne⟩ := dependence A hn
  rcases le_total 0 (bill A R f) with pos | neg
  · exact ⟨R,hR,ne,pos⟩
  · obtain ⟨j,hj⟩ := ne
    refine ⟨fun i => -R i,⟨?_,?_,?_⟩,⟨j,neg_ne_zero.mpr hj⟩,?_⟩
    · rw [sum_neg_distrib,hR.1,neg_zero]
    · simp only [neg_mul,sum_neg_distrib,hR.2.1,neg_zero]
    · simp only [neg_mul,sum_neg_distrib,hR.2.2,neg_zero]
    · simpa only [bill,Int.cast_neg,neg_mul,sum_neg_distrib,neg_nonneg] using neg

theorem pivot_mix (mix : Mix D f k m B A W d)
    (hom : Homogeneous A R) (nonneg : 0 ≤ bill A R f) (i : Fin n)
    (pos : 0 < R i) (chosen : ∀ j, 0 ≤ R i * W j - W i * R j) :
    Mix D f k m B A (fun j => R i * W j - W i * R j) (R i * d) := by
  refine ⟨mix.domain,mul_pos pos mix.den,pivot_weights mix.counts hom i,chosen,?_⟩
  have hx : (0:ℝ) ≤ R i := Int.cast_nonneg.mpr pos.le
  have hy : (0:ℝ) ≤ W i := Int.cast_nonneg.mpr (mix.nonneg i)
  have le := sub_le_self ((R i : ℝ) * bill A W f) (mul_nonneg hy nonneg)
  have bound := le.trans (mul_le_mul_of_nonneg_left mix.bound hx)
  simp only [bill,Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,
    sum_sub_distrib,← mul_sum] at bound ⊢
  exact bound

theorem drop_zero {A : Fin (n+1) → Point} {W : Fin (n+1) → ℤ}
    (mix : Mix D f k m B A W d) (i : Fin (n+1)) (zero : W i = 0) :
    Mix D f k m B (A ∘ i.succAbove) (W ∘ i.succAbove) d := by
  refine ⟨fun j => mix.domain _,mix.den,erase_zero i mix.counts zero,fun j => mix.nonneg _,?_⟩
  have h := mix.bound
  rw [bill,Fin.sum_univ_succAbove _ i,zero,Int.cast_zero,zero_mul,zero_add] at h
  exact h

theorem compress_mix {A : Fin (n+1) → Point} {W : Fin (n+1) → ℤ}
    (mix : Mix D f k m B A W d) (hn : 4 ≤ n+1) :
    ∃ (A' : Fin n → Point) (W' : Fin n → ℤ) (d' : ℤ), Mix D f k m B A' W' d' := by
  obtain ⟨R,hom,ne,nonneg⟩ := orient_relation hn A f
  obtain ⟨i,hi,ok⟩ := choose_pivot mix.nonneg (positive_term hom ne)
  have moved := pivot_mix mix hom nonneg i hi ok
  exact ⟨_,_,_,drop_zero moved i (sub_eq_zero.mpr (mul_comm _ _))⟩

end Fractional

/-! ## Convexity of the true log norms

The inequality only asks about combinations whose average is
integral. It follows by using a maximizing point of that average.
Every row with positive weight is safe there.
-/

def Jensen (D : Domain) (f : Cost) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Point) (r : Fin n → ℤ) (d : ℤ) (v : Point),
    0 < d → (∀ i, D (A i)) → (∀ i, 0 ≤ r i) → Span n A r d v → D v →
    (d : ℝ) * f v ≤ ∑ i, (r i : ℝ) * f (A i)


section Carry

variable {A : Fin n → Point} {W r : Fin n → ℤ} {d : ℤ} {m : Point} {B : ℝ}

/-- The row with smallest repetition ratio is replaced by the
integral average. The effective denominator decreases from d
to the selected remainder. -/
def insertAverage (A : Fin n → Point) (v : Point) (i j : Fin n) : Point :=
  if j = i then v else A j

def update (W r : Fin n → ℤ) (d : ℤ) (i j : Fin n) : ℤ :=
  if j = i then W i else (r i * W j - W i * r j) / d

theorem update_sum (z : Point → ℤ) (v : Point) (i : Fin n)
    (same : ∀ i j, d ∣ r i * W j - W i * r j) :
    d * (∑ j, update W r d i j * z (insertAverage A v i j)) =
    r i * (∑ j, W j * z (A j)) - W i * (∑ j, r j * z (A j)) + W i*d*z v := by
  have first (j) : d * (update W r d i j * z (insertAverage A v i j)) =
      r i * (W j * z (A j)) - W i * (r j * z (A j)) +
        (if j = i then W i*d*z v else 0) := by
    by_cases h : j = i
    · subst j
      simp only [update,insertAverage,if_true]
      ring
    · simp only [update,insertAverage,if_neg h]
      rw [← mul_assoc,Int.mul_ediv_cancel' (same i j)]
      ring
  rw [mul_sum]
  simp only [first,sum_add_distrib,sum_sub_distrib,← mul_sum]
  simp

theorem update_bill (A : Fin n → Point) (f : Cost) (v : Point) (i : Fin n)
    (same : ∀ i j, d ∣ r i * W j - W i * r j) :
    (d:ℝ) * bill (insertAverage A v i) (update W r d i) f =
    r i * bill A W f - W i * bill A r f + W i*(d:ℝ)*f v := by
  have one (j) :
      (d:ℝ) * ((update W r d i j : ℝ) * f (insertAverage A v i j)) =
      (r i:ℝ) * ((W j:ℝ) * f (A j)) - W i * ((r j:ℝ) * f (A j)) +
        (if j = i then (W i:ℝ)*d*f v else 0) := by
    by_cases h : j = i
    · subst j
      simp only [update,insertAverage,if_true]
      ring
    · simp only [update,insertAverage,if_neg h]
      rw [← mul_assoc,← Int.cast_mul,Int.mul_ediv_cancel' (same i j)]
      push_cast
      ring
  unfold bill
  rw [mul_sum]
  simp only [one,sum_add_distrib,sum_sub_distrib,← mul_sum]
  simp

end Carry

section Descent

variable {A : Fin n → Point} {W r : Fin n → ℤ} {d : ℤ} {m : Point} {B : ℝ}

theorem update_counts (hd : 0 < d) (hc : Cleared A W d k m) (hv : Span n A r d v)
    (i : Fin n) (same : ∀ i j, d ∣ r i * W j - W i * r j) :
    Cleared (insertAverage A v i) (update W r d i) (r i) k m := by
  constructor
  · have eq := update_sum (A := A) (fun _ => 1) v i same
    simp only [mul_one,hc.count,hv.1] at eq
    apply mul_left_cancel₀ hd.ne'
    linarith only [eq]
  · apply mul_left_cancel₀ hd.ne'
    have eq := update_sum (A := A) Prod.fst v i same
    rw [hc.first,hv.2.1] at eq
    linarith only [eq]
  · apply mul_left_cancel₀ hd.ne'
    have eq := update_sum (A := A) Prod.snd v i same
    rw [hc.second,hv.2.2] at eq
    linarith only [eq]

theorem denominator_step (closed : Closed D) (conv : Jensen D f) (hn : n ≤ 3)
    (mix : Mix D f k m B A W d) (frac : ¬ ∀ i, W i = d * (W i / d)) :
    ∃ (A' : Fin n → Point) (W' : Fin n → ℤ) (e : ℤ), e < d ∧ Mix D f k m B A' W' e := by
  obtain ⟨r,v,span,bounds,same⟩ := find_residues mix.den hn mix.counts frac
  have some : ∃ i, 0 < r i := by
    by_contra! neg
    have h0 := sum_nonpos (s := univ) fun i _ => neg i
    rw [span.1] at h0
    exact (not_le_of_gt mix.den) h0
  obtain ⟨i,pos,pivot⟩ := choose_pivot mix.nonneg some
  have nn (j) := (bounds j).1
  have inside := closed n A r d v mix.den mix.domain nn span
  have low : (d:ℝ) * f v ≤ bill A r f :=
    conv n A r d v mix.den mix.domain nn span inside
  refine ⟨insertAverage A v i,update W r d i,r i,(bounds i).2,
    ⟨?_,pos,update_counts mix.den mix.counts span i same,?_,?_⟩⟩
  · intro j
    unfold insertAverage
    split_ifs
    · exact inside
    · exact mix.domain j
  · intro j
    unfold update
    split_ifs
    · exact mix.nonneg i
    · exact Int.ediv_nonneg (pivot j) mix.den.le
  · apply (mul_le_mul_left (show (0:ℝ) < d by exact_mod_cast mix.den)).mp
    rw [update_bill A f v i same]
    have h1 := mul_le_mul_of_nonneg_left mix.bound (Int.cast_nonneg.mpr pos.le)
    have h2 := mul_le_mul_of_nonneg_left low (Int.cast_nonneg.mpr (mix.nonneg i))
    linarith only [h1,h2]

/-- All rational mixtures of at most three rows can be rounded
without any loss in a convex objective. Induction on a positive
denominator handles a pivot. The number of rows decreases when a
zero repetition is discarded. -/
theorem round_three (closed : Closed D) (conv : Jensen D f)
    (hn : n ≤ 3) (mix : Mix D f k m B A W d) : Achieved D f k m B := by
  suffices step : ∀ N : ℕ, ∀ t ≤ 3, ∀ (P : Fin t → Point) (V : Fin t → ℤ) (e : ℤ),
      e.toNat + t ≤ N → Mix D f k m B P V e → Achieved D f k m B from
    step _ n hn A W d le_rfl mix
  intro N
  induction N with
  | zero =>
    intro t _ P V e size h
    have := h.den
    omega
  | succ N ih =>
    intro t ht P V e size h
    by_cases integral : ∀ i, V i = e * (V i / e)
    · by_cases positive : ∀ i, 0 < V i
      · exact integral_mix h integral positive ht
      push_neg at positive
      obtain ⟨i,hi⟩ := positive
      have zero := le_antisymm hi (h.nonneg i)
      cases t with
      | zero => exact Fin.elim0 i
      | succ t =>
        exact ih t (by omega) _ _ e (by omega) (drop_zero h i zero)
    · obtain ⟨P',V',e',lt,h'⟩ := denominator_step closed conv ht h integral
      have := h'.den
      exact ih t ht P' V' e' (by omega) h'

/-- The integer optimum equals the lower convex envelope over
rational decompositions. For every rational mixture an integral
plan using at most three row types costs no more. -/
theorem integer_hull (closed : Closed D) (conv : Jensen D f)
    (mix : Mix D f k m B A W d) : Achieved D f k m B := by
  induction n generalizing d with
  | zero => exact round_three closed conv (by decide) mix
  | succ n ih =>
    by_cases small : n+1 ≤ 3
    · exact round_three closed conv small mix
    · obtain ⟨P,V,e,red⟩ := compress_mix mix (by omega)
      exact ih red

theorem three_rows {S : Plan n} (closed : Closed D) (conv : Jensen D f)
    (hs : Feasible D k m S) :
    ∃ t ≤ 3, ∃ T : Plan t, Feasible D k m T ∧ total T f ≤ total S f :=
  integer_hull closed conv (plan_mix hs f)

end Descent

/-! ## Six rows suffice

For a triangle of doubled area one, integer barycentric coordinates
sum to one. At an exterior lattice point either one coordinate is
positive or two are positive. In the second case a single local
comparison controls that whole sector of the polygon.
-/

def flip (a b c : Point) := a + b - c

def Edge (D : Domain) (f : Cost) (a b c : Point) (E : ℝ) : Prop :=
  D (flip a b c) → f a + f b ≤ f c + f (flip a b c) + E

def Checks (D : Domain) (f : Cost) (a b c : Point) (E : ℝ) : Prop :=
  Edge D f a b c E ∧ Edge D f b c a E ∧ Edge D f c a b E

structure Coordinates (a b c v : Point) (x y z : ℤ) : Prop where
  sum : x+y+z = 1
  first : x*a.1 + y*b.1 + z*c.1 = v.1
  second : x*a.2 + y*b.2 + z*c.2 = v.2

def triple (x y z : ℤ) (i : Fin 3) : ℤ :=
  if i = 0 then x else if i = 1 then y else z

section Sector

variable {x y t d : ℤ} {E R : ℝ}

theorem flip_aff (hf : Aff f) (a b c : Point) :
    f (flip a b c) = f a + f b - f c := by
  obtain ⟨C,X,Y,h⟩ := hf
  simp only [h,flip,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Int.cast_sub,Int.cast_add]
  ring

theorem edge_rotate (checks : Checks D f a b c E) : Checks D f b c a E :=
  ⟨checks.2.1,checks.2.2,checks.1⟩

theorem coord_rotate (h : Coordinates a b c v x y t) : Coordinates b c a v y t x := by
  constructor <;> linarith only [h.sum,h.first,h.second]

theorem triple_span (count : x+y+t = d)
    (hx : x*a.1 + y*b.1 + t*c.1 = d*v.1)
    (hy : x*a.2 + y*b.2 + t*c.2 = d*v.2) :
    Span 3 (anchors a b c) (triple x y t) d v := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [Span,Fin.sum_univ_three,triple,anchors,h20,h21,count,hx,hy]

/-- A weighted Jensen inequality on the integer domain. Both the
cost and the supporting plane are evaluated with the same weights. -/
theorem tri_jensen (closed : Closed D) (conv : Jensen D f) (aff : Aff g)
    (ha : D a) (hb : D b) (hc : D c) (hd : 0 < d) (px : 0 ≤ x) (py : 0 ≤ y)
    (pt : 0 ≤ t) (count : x+y+t = d)
    (hx : x*a.1 + y*b.1 + t*c.1 = d*v.1)
    (hy : x*a.2 + y*b.2 + t*c.2 = d*v.2) :
    D v ∧ (d:ℝ) * (f v - g v) ≤
      x * (f a - g a) + y * (f b - g b) + t * (f c - g c) := by
  have span := triple_span count hx hy
  have rows (i) : D (anchors a b c i) := by
    unfold anchors
    split_ifs <;> assumption
  have pos (i) : 0 ≤ triple x y t i := by
    unfold triple
    split_ifs <;> assumption
  have hv := closed _ _ _ _ _ hd rows pos span
  have upper := conv _ _ _ _ _ hd rows pos span hv
  have eq := span_affine span aff
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [Fin.sum_univ_three,triple,anchors,h20,h21] at upper eq
  exact ⟨hv,by linarith only [upper,eq]⟩

theorem one_positive (closed : Closed D) (conv : Jensen D f) (aff : Aff g)
    (hb : D b) (hc : D c) (hv : D v)
    (ea : g a = f a) (eb : g b = f b) (ec : g c = f c)
    (coords : Coordinates a b c v x y t) (ny : y ≤ 0) (nt : t ≤ 0) : g v ≤ f v := by
  have sum := coords.sum
  have pos : 0 < x := by omega
  have hx : 1*v.1 + -y*b.1 + -t*c.1 = x*a.1 := by linarith only [coords.first]
  have hy : 1*v.2 + -y*b.2 + -t*c.2 = x*a.2 := by linarith only [coords.second]
  have h := (tri_jensen closed conv aff hv hb hc pos (by decide : (0:ℤ) ≤ 1)
    (neg_nonneg.mpr ny) (neg_nonneg.mpr nt) (by omega) hx hy).2
  simp only [ea,eb,ec,sub_self,mul_zero,Int.cast_one,one_mul,add_zero] at h
  exact sub_nonneg.mp h

/-- The reflected row lies in the original domain whenever the
two-positive sector contains an integer point. -/
theorem two_positive (closed : Closed D) (conv : Jensen D f) (aff : Aff g)
    (ha : D a) (hb : D b) (hv : D v)
    (ea : g a = f a) (eb : g b = f b) (ec : g c = f c)
    (coords : Coordinates a b c v x y t) (px : 0 < x) (py : 0 < y)
    (edge : Edge D f a b c E) : g v ≤ f v + (-t : ℤ)*E := by
  have sum := coords.sum
  have pos : 0 < -t := by omega
  have hx : 1*v.1 + (y-1)*a.1 + (x-1)*b.1 = -t*(flip a b c).1 := by
    simp only [flip,Prod.fst_sub,Prod.fst_add]
    rw [← coords.first,show t = 1-x-y by omega]
    ring
  have hy : 1*v.2 + (y-1)*a.2 + (x-1)*b.2 = -t*(flip a b c).2 := by
    simp only [flip,Prod.snd_sub,Prod.snd_add]
    rw [← coords.second,show t = 1-x-y by omega]
    ring
  obtain ⟨inside,h⟩ := tri_jensen closed conv aff hv ha hb pos (by decide : (0:ℤ) ≤ 1)
    (by omega : 0 ≤ y-1) (by omega : 0 ≤ x-1) (by omega) hx hy
  have low : -E ≤ f (flip a b c) - g (flip a b c) := by
    rw [flip_aff aff,ea,eb,ec]
    linarith only [edge inside]
  simp only [ea,eb,sub_self,mul_zero,Int.cast_one,one_mul,add_zero] at h
  linarith only [h,mul_le_mul_of_nonneg_left low (Int.cast_nonneg.mpr pos.le)]

theorem six_bound (closed : Closed D) (conv : Jensen D f) (aff : Aff g)
    (ha : D a) (hb : D b) (hc : D c) (hv : D v)
    (ea : g a = f a) (eb : g b = f b) (ec : g c = f c)
    (coords : Coordinates a b c v x y t)
    (lx : R ≥ (-x : ℤ)) (ly : R ≥ (-y : ℤ)) (lt : R ≥ (-t : ℤ))
    (pr : 0 ≤ R) (pe : 0 ≤ E) (checks : Checks D f a b c E) : g v ≤ f v + R*E := by
  have sum := coords.sum
  have r := coord_rotate coords
  have s := coord_rotate r
  have zero : f v ≤ f v + R*E := le_add_of_nonneg_right (mul_nonneg pr pe)
  rcases show (y ≤ 0 ∧ t ≤ 0) ∨ (t ≤ 0 ∧ x ≤ 0) ∨ (x ≤ 0 ∧ y ≤ 0) ∨
      (0 < x ∧ 0 < y) ∨ (0 < y ∧ 0 < t) ∨ (0 < t ∧ 0 < x) by omega with
    h | h | h | h | h | h
  · exact (one_positive closed conv aff hb hc hv ea eb ec coords h.1 h.2).trans zero
  · exact (one_positive closed conv aff hc ha hv eb ec ea r h.1 h.2).trans zero
  · exact (one_positive closed conv aff ha hb hv ec ea eb s h.1 h.2).trans zero
  · exact (two_positive closed conv aff ha hb hv ea eb ec coords h.1 h.2 checks.1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right lt pe))
  · exact (two_positive closed conv aff hb hc hv eb ec ea r h.1 h.2 checks.2.1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right lx pe))
  · exact (two_positive closed conv aff hc ha hv ec ea eb s h.1 h.2 checks.2.2).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ly pe))

end Sector

/-! ## Bounding the loss by the square of the degree -/

def Box (q : ℤ) (v : Point) : Prop := 0 ≤ v.1 ∧ v.1 ≤ q ∧ 0 ≤ v.2 ∧ v.2 ≤ q

theorem counts_box (h : Counts q u) : Box q u :=
  ⟨h.1,(counts_range h).1,h.2.1,(counts_range h).2.1⟩

theorem area_swap (a b c : Point) : area c b a = -area a b c := by
  simp only [area,det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem ordered_area (ha : Box q a) (hb : Box q b) (hc : Box q c)
    (ab : a.1 ≤ b.1) (bc : b.1 ≤ c.1) : |area a b c| ≤ q^2 := by
  have eq : area a b c =
      (b.1-a.1)*(c.2-b.2) + (c.1-b.1)*(a.2-b.2) := by
    simp only [area,det,Prod.fst_sub,Prod.snd_sub]
    ring
  unfold Box at ha hb hc
  have t := mul_le_mul_of_nonneg_right
    (show b.1-a.1+(c.1-b.1) ≤ q by omega) (show 0 ≤ q by omega)
  rw [eq,abs_le]
  constructor
  · linarith only [t,mul_le_mul_of_nonneg_left (show -q ≤ c.2-b.2 by omega)
      (sub_nonneg.mpr ab),mul_le_mul_of_nonneg_left (show -q ≤ a.2-b.2 by omega)
      (sub_nonneg.mpr bc)]
  · linarith only [t,mul_le_mul_of_nonneg_left (show c.2-b.2 ≤ q by omega)
      (sub_nonneg.mpr ab),mul_le_mul_of_nonneg_left (show a.2-b.2 ≤ q by omega)
      (sub_nonneg.mpr bc)]

/-- This bound also covers general lattice polygons in the square,
including those that are not count simplices. -/
theorem area_box (ha : Box q a) (hb : Box q b) (hc : Box q c) : |area a b c| ≤ q^2 := by
  have rev : |area a b c| = |area c b a| := by rw [area_swap,abs_neg]
  rcases le_total a.1 b.1 with ab | ba
  · rcases le_total b.1 c.1 with bc | cb
    · exact ordered_area ha hb hc ab bc
    rcases le_total a.1 c.1 with ac | ca
    · rw [rev,area_rotate,area_rotate b a c]
      exact ordered_area ha hc hb ac cb
    · rw [area_rotate,area_rotate b c a]
      exact ordered_area hc ha hb ca ab
  · rcases le_total a.1 c.1 with ac | ca
    · rw [rev,area_rotate]
      exact ordered_area hb ha hc ba ac
    rcases le_total b.1 c.1 with bc | cb
    · rw [area_rotate]
      exact ordered_area hb hc ha bc ca
    · rw [rev]
      exact ordered_area hc hb ha cb ba

theorem unimodular_coords (v : Point) (unimod : |area a b c| = 1) :
    Coordinates a b c v (orient a b c * area v b c) (orient a b c * area v c a)
      (orient a b c * area v a b) := by
  constructor
  · rw [← mul_add,← mul_add,area_sum,orient_area,unimod]
  · rw [mul_assoc,mul_assoc,mul_assoc,← mul_add,← mul_add,area_x,← mul_assoc,
      orient_area,unimod,one_mul]
  · rw [mul_assoc,mul_assoc,mul_assoc,← mul_add,← mul_add,area_y,← mul_assoc,
      orient_area,unimod,one_mul]

theorem oriented_bound (a b c u v w : Point) (hu : Box q u) (hv : Box q v) (hw : Box q w) :
    (-(orient a b c * area u v w) : ℤ) ≤ (q:ℝ)^2 := by
  have h : -(orient a b c * area u v w) ≤ q^2 := by
    have z := abs_le.mp (area_box hu hv hw)
    unfold orient
    split_ifs <;> simp only [one_mul,neg_one_mul,neg_neg] <;> omega
  exact_mod_cast h

theorem unimodular_nonzero (h : |area a b c| = 1) : area a b c ≠ 0 := by
  intro z
  rw [z,abs_zero] at h
  omega

/-- The global pointwise guarantee. Only the three anchor prices
and at most three reflected-row prices enter the local test. -/
theorem six_row_bound {E : ℝ} (closed : Closed D) (conv : Jensen D f)
    (box : ∀ u, D u → Box q u) (ha : D a) (hb : D b) (hc : D c)
    (unimod : |area a b c| = 1) (pe : 0 ≤ E) (checks : Checks D f a b c E) (hv : D v) :
    interp a b c f v ≤ f v + (q:ℝ)^2 * E := by
  have eq {v} (hv : InTriple a b c v) := interp_touch (unimodular_nonzero unimod) f hv
  exact six_bound closed conv (interp_aff a b c f) ha hb hc hv
    (eq (Or.inl rfl)) (eq (Or.inr (Or.inl rfl))) (eq (Or.inr (Or.inr rfl)))
    (unimodular_coords v unimod)
    (oriented_bound a b c v b c (box _ hv) (box _ hb) (box _ hc))
    (oriented_bound a b c v c a (box _ hv) (box _ hc) (box _ ha))
    (oriented_bound a b c v a b (box _ hv) (box _ ha) (box _ hb))
    (sq_nonneg _) pe checks

theorem six_rows_iff (closed : Closed D) (conv : Jensen D f)
    (box : ∀ u, D u → Box q u) (ha : D a) (hb : D b) (hc : D c)
    (unimod : |area a b c| = 1) :
    Checks D f a b c 0 ↔ ∀ v, D v → interp a b c f v ≤ f v := by
  constructor
  · intro checks v hv
    simpa only [mul_zero,add_zero] using
      six_row_bound closed conv box ha hb hc unimod le_rfl checks hv
  · intro support
    have eq {v} (hv : InTriple a b c v) := interp_touch (unimodular_nonzero unimod) f hv
    have a0 := eq (show InTriple a b c a from Or.inl rfl)
    have b0 := eq (show InTriple a b c b from Or.inr (Or.inl rfl))
    have c0 := eq (show InTriple a b c c from Or.inr (Or.inr rfl))
    refine ⟨?_,?_,?_⟩
    · intro hv
      have h := support _ hv
      rw [flip_aff (interp_aff _ _ _ _),a0,b0,c0] at h
      linarith only [h]
    · intro hv
      have h := support _ hv
      rw [flip_aff (interp_aff _ _ _ _),a0,b0,c0] at h
      linarith only [h]
    · intro hv
      have h := support _ hv
      rw [flip_aff (interp_aff _ _ _ _),a0,b0,c0] at h
      linarith only [h]

/-! ## Testing edges with interval enclosures -/

def EdgeError (o : Oracle) (u v w : Point) : ℤ :=
  o.hi u + o.hi v - o.lo w - o.lo (flip u v w)

def Tests (D : Domain) (o : Oracle) (a b c : Point) (E : ℤ) : Prop :=
  0 ≤ E ∧ (D (flip a b c) → EdgeError o a b c ≤ E) ∧
    (D (flip b c a) → EdgeError o b c a ≤ E) ∧ (D (flip c a b) → EdgeError o c a b ≤ E)

theorem measured_edge {E : ℤ} (h : Reliable D q f o) (ha : D a) (hb : D b) (hc : D c)
    (test : D (flip a b c) → EdgeError o a b c ≤ E) : Edge D f a b c E := by
  intro hd
  have low : (o.hi a : ℝ) + o.hi b - o.lo c - o.lo (flip a b c) ≤ E := by
    exact_mod_cast (show o.hi a + o.hi b - o.lo c - o.lo (flip a b c) ≤ E from test hd)
  linarith only [h.high a ha,h.high b hb,(reliable_bounds h hc).1,
    (reliable_bounds h hd).1,low]

theorem measured_checks {E : ℤ} (h : Reliable D q f o) (ha : D a) (hb : D b) (hc : D c)
    (test : Tests D o a b c E) : Checks D f a b c E :=
  ⟨measured_edge h ha hb hc test.2.1,measured_edge h hb hc ha test.2.2.1,
    measured_edge h hc ha hb test.2.2.2⟩

/-- If the three anchors are tight for the lifted objective, every
local test has a uniform bound in checker units. -/
theorem lifted_edge (h : Reliable D q f o) (price : LowerPrice D o p)
    (ha : D a) (hb : D b) (hc : D c) (hd : D (flip a b c))
    (ta : Contact o p a) (tb : Contact o p b) (tc : Contact o p c) :
    EdgeError o a b c ≤ 2 * err q := by
  have he : eval p.plane (flip a b c) = eval p.plane a + eval p.plane b - eval p.plane c := by
    simp only [eval,flip,dot_sub,dot_add]
    ring
  have h1 := price _ hd
  unfold Contact at ta tb tc
  rw [he,ta,tb,tc,← mul_add,← mul_sub] at h1
  have h2 := (mul_le_mul_left p.positive).mp h1
  have ha' : o.hi a ≤ height o a := by
    have := (sq_range (h.counts _ ha)).1
    unfold height
    omega
  have hb' : o.hi b ≤ height o b := by
    have := (sq_range (h.counts _ hb)).1
    unfold height
    omega
  have hc' := (cost_height h hc).2.2
  have hd' := (cost_height h hd).2.2
  unfold EdgeError
  omega

theorem lifted_tests (h : Reliable D q f o) (price : LowerPrice D o p)
    (ha : D a) (hb : D b) (hc : D c)
    (ta : Contact o p a) (tb : Contact o p b) (tc : Contact o p c) :
    Tests D o a b c (2 * err q) := by
  refine ⟨by unfold err; positivity,?_,?_,?_⟩
  · exact fun hd => lifted_edge h price ha hb hc hd ta tb tc
  · exact fun hd => lifted_edge h price hb hc ha hd tb tc ta
  · exact fun hd => lifted_edge h price hc ha hb hd tc ta tb

theorem six_width {K Q β γ : ℕ} (hk : K < 2^β) (hq : Q < 2^γ) :
    (K:ℤ)*Q^2*(2*err Q) + K*2 + 2 ≤ 2^(β+4*γ+5) := by
  let x : ℤ := 2^β
  let y : ℤ := 2^γ
  have k0 : 0 ≤ (K:ℤ) := by positivity
  have h1 : (K:ℤ) < x := by unfold x; exact_mod_cast hk
  have h2 : (Q:ℤ) < y := by unfold y; exact_mod_cast hq
  have pos : 1 ≤ y := by omega
  have h3 := pow_le_pow_left₀ (Int.natCast_nonneg Q) h2.le 2
  have h4 : 1 ≤ y^2 := one_le_pow₀ pos
  have h5 : y^2 ≤ y^4 := pow_le_pow_right₀ pos (by decide)
  have h6 : (K : ℤ)*Q^2*(2*err Q) ≤ (x*y^2)*(20*y^2) := by
    have h7 : 2*err (Q : ℤ) ≤ 20*y^2 := by unfold err; linarith only [h3,h4]
    exact mul_le_mul (mul_le_mul h1.le h3 (sq_nonneg _) (by omega)) h7
      (by unfold err; positivity) (mul_nonneg (by omega) (sq_nonneg _))
  have h8 : 1 ≤ x*y^4 := one_le_mul_of_one_le_of_one_le (by omega) (one_le_pow₀ pos)
  have h9 : x ≤ x*y^4 := le_mul_of_one_le_right (by omega) (one_le_pow₀ pos)
  rw [pow_add, pow_add, Nat.mul_comm 4 γ, pow_mul]
  change (K:ℤ)*Q^2*(2*err Q) + K*2 + 2 ≤ x*y^4*2^5
  linarith only [h1,h6,h8,h9]

/-! ## Certified optimality and a numerical log gap -/

section Outcome

variable {S : Plan n} {T : Plan h} {m : Point} {E : ℝ}

theorem six_rows_optimal (closed : Closed D) (conv : Jensen D f)
    (box : ∀ u, D u → Box q u) (ha : D a) (hb : D b) (hc : D c)
    (unimod : |area a b c| = 1) (hs : Feasible D k m S)
    (used : Used S (InTriple a b c)) (checks : Checks D f a b c 0) :
    Optimal D k m f S :=
  optimal_price hs used (interp_aff _ _ _ _)
    ((six_rows_iff closed conv box ha hb hc unimod).mp checks)
    (fun _ hu => interp_touch (unimodular_nonzero unimod) f hu)

/-- The tilted price need only be approximately valid, with
pointwise error q squared times the worst edge error. -/
theorem six_rows_gap (closed : Closed D) (conv : Jensen D f)
    (box : ∀ u, D u → Box q u) (ha : D a) (hb : D b) (hc : D c)
    (unimod : |area a b c| = 1) (hs : Feasible D k m S)
    (used : Used S (InTriple a b c)) (pe : 0 ≤ E) (checks : Checks D f a b c E)
    (ht : Feasible D k m T) :
    total S f - total T f ≤ (k:ℝ) * ((q:ℝ)^2 * E) := by
  have touches : total S (interp a b c f) = total S f :=
    total_eq S (fun i => interp_touch (unimodular_nonzero unimod) f (used i))
  have eq := affine_invariant (interp_aff a b c f) hs ht
  have le : total T (interp a b c f) ≤ total T (fun v => f v + (q:ℝ)^2 * E) :=
    total_mono ht (fun i => six_row_bound closed conv box ha hb hc unimod pe checks (ht.1 i).1)
  rw [total_shift ht] at le
  linarith only [touches,eq,le]

/-- When the actual closed numerical comparisons are all that is
available, subtract the row cost error from the chosen lower bound. -/
theorem six_row_floor {E : ℤ} (h : Reliable D q f o) (closed : Closed D)
    (conv : Jensen D f) (ha : D a) (hb : D b) (hc : D c) (unimod : |area a b c| = 1)
    (hs : Feasible D k m S) (used : Used S (InTriple a b c))
    (tests : Tests D o a b c E) (ht : Feasible D k m T) :
    ((sumInt S o.lo - k*q^2*E : ℤ) : ℝ) ≤ total T f := by
  have gap := six_rows_gap closed conv (fun _ hv => counts_box (h.counts _ hv))
    ha hb hc unimod hs used (Int.cast_nonneg.mpr tests.1) (measured_checks h ha hb hc tests) ht
  push_cast
  linarith only [gap,low_total h hs]

theorem six_report_width {E b l : ℤ} (h : Reliable D q f o)
    (hs : Feasible D k m S) (width : b-l ≤ 2) :
    sumInt S o.hi - l - max 0 (sumInt S o.lo - k*q^2*E - b) ≤ k*q^2*E + k*2 + 2 := by
  have hs1 : sumInt S o.hi - sumInt S o.lo ≤ k * 2 := by
    have h1 := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (h.width _ (hs.1 i).1) (hs.1 i).2.le
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs.2.1] at h1
    exact h1
  omega

end Outcome

/-! ## Why the three tests are necessary when all anchors are used

Two used rows may be exchanged for two other admissible rows
with the same vector sum. This includes the opposite corners of
a lattice parallelogram. Zero repetitions after the exchange can
be discarded.
-/

section Exchange

variable {m : Point} {S : Plan n}

def Present (S : Plan n) (a : Point) : Prop := ∃ i, S.row i = a

theorem lower_mix (closed : Closed D) (conv : Jensen D f) (opt : Optimal D k m f S)
    {A : Fin h → Point} {W : Fin h → ℤ} {d : ℤ} {B : ℝ}
    (mix : Mix D f k m B A W d) : total S f ≤ B := by
  obtain ⟨_,_,V,hv,le⟩ := integer_hull closed conv mix
  exact (opt.2 _ V hv).trans le

def reduced (S : Plan n) (i j r : Fin n) : ℤ :=
  S.times r - (if r = i then 1 else 0) - (if r = j then 1 else 0)

def swapped (S : Plan n) (i j : Fin n) (c d : Point) : Plan (n+1+1) :=
  ⟨Fin.snoc (Fin.snoc S.row c) d,Fin.snoc (Fin.snoc (reduced S i j) (1:ℤ)) (1:ℤ)⟩

theorem swapped_count (S : Plan n) (i j : Fin n) (c d : Point) (f : Point → ℤ) :
    let V := swapped S i j c d
    ∑ r, V.times r * f (V.row r) =
    (∑ r, S.times r * f (S.row r)) - f (S.row i) - f (S.row j) + f c + f d := by
  dsimp only [swapped]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp [reduced,Fin.snoc_castSucc,Fin.snoc_last,sub_mul,sum_sub_distrib,ite_mul]

theorem swapped_cost (S : Plan n) (i j : Fin n) (c d : Point) (f : Cost) :
    total (swapped S i j c d) f = total S f - f (S.row i) - f (S.row j) + f c + f d := by
  unfold total
  dsimp only [swapped]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp [reduced,Fin.snoc_castSucc,Fin.snoc_last,sub_mul,sum_sub_distrib,ite_mul]

theorem exchange_mix (hs : Feasible D k m S) {i j : Fin n} (ne : i ≠ j)
    {d : Point} (hc : D c) (hd : D d) (same : S.row i + S.row j = c+d) (f : Cost) :
    let T := swapped S i j c d
    Mix D f k m (total T f) T.row T.times 1 := by
  let T := swapped S i j c d
  have valid (r) : D (T.row r) ∧ 0 ≤ T.times r := by
    induction r using Fin.lastCases with
    | last =>
      simp only [T,swapped,Fin.snoc_last]
      exact ⟨hd,by decide⟩
    | cast t =>
      simp only [T,swapped,Fin.snoc_castSucc]
      induction t using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact ⟨hc,by decide⟩
      | cast t =>
        simp only [Fin.snoc_castSucc]
        refine ⟨(hs.1 t).1,?_⟩
        have pos := (hs.1 t).2
        unfold reduced
        split_ifs <;> omega
  refine ⟨fun r => (valid r).1,by decide,⟨?_,?_,?_⟩,fun r => (valid r).2,?_⟩
  · have eq := swapped_count S i j c d (fun _ => 1)
    simp only [mul_one,hs.2.1] at eq
    rw [eq,one_mul]
    ring
  · have eq := swapped_count S i j c d Prod.fst
    simp only [hs.2.2.1] at eq
    have comp : (S.row i).1 + (S.row j).1 = c.1 + d.1 := congrArg Prod.fst same
    rw [eq]
    omega
  · have eq := swapped_count S i j c d Prod.snd
    simp only [hs.2.2.2] at eq
    have comp : (S.row i).2 + (S.row j).2 = c.2 + d.2 := congrArg Prod.snd same
    rw [eq]
    omega
  · simp only [Int.cast_one,one_mul,bill,total,le_refl]

theorem necessary_edge (closed : Closed D) (conv : Jensen D f)
    (opt : Optimal D k m f S) (ne : a ≠ b) (ha : Present S a) (hb : Present S b) (hc : D c) :
    Edge D f a b c 0 := by
  obtain ⟨i,ea⟩ := ha
  obtain ⟨j,eb⟩ := hb
  have ij : i ≠ j := fun eq => ne (ea.symm.trans ((congrArg S.row eq).trans eb))
  intro hd
  have same : S.row i + S.row j = c + flip a b c := by rw [ea,eb,flip,add_comm c,sub_add_cancel]
  have low := lower_mix closed conv opt (exchange_mix opt.1 ij hc hd same f)
  rw [swapped_cost,ea,eb] at low
  linarith only [low]

theorem necessary_checks (closed : Closed D) (conv : Jensen D f)
    (opt : Optimal D k m f S) (ha : Present S a) (hb : Present S b) (hc : Present S c)
    (independent : area a b c ≠ 0) : Checks D f a b c 0 := by
  have valid {a} (h : Present S a) : D a := by
    obtain ⟨i,e⟩ := h
    rw [← e]
    exact (opt.1.1 i).1
  have ab : a ≠ b := by rintro rfl; exact independent (area_duplicate _ _).1
  have bc : b ≠ c := by rintro rfl; exact independent (area_duplicate _ _).2.2
  have ca : c ≠ a := by rintro rfl; exact independent (area_duplicate _ _).2.1
  exact ⟨necessary_edge closed conv opt ab ha hb (valid hc),
    necessary_edge closed conv opt bc hb hc (valid ha),
    necessary_edge closed conv opt ca hc ha (valid hb)⟩

end Exchange

/-! ## Attainment of the integer optimum -/

section Minimum

variable {S : Plan n} {m : Point}

abbrev Code (k q : ℤ) :=
  Σ j : Fin 4, Fin j.val → Fin (q.toNat+1) × Fin (q.toNat+1) × Fin (k.toNat+1)

def decode (c : Code k q) : Plan c.1.val :=
  ⟨fun i => (((c.2 i).1.val : ℤ),((c.2 i).2.1.val : ℤ)),
    fun i => ((c.2 i).2.2.val : ℤ)⟩

theorem encodable (hs : Feasible D k m S) (box : ∀ v, D v → Box q v) (hn : n ≤ 3) (f : Cost) :
    ∃ c : Code k q, Feasible D k m (decode c) ∧ total (decode c) f = total S f := by
  have valid (i) := box _ (hs.1 i).1
  have count (i) : 0 ≤ S.times i ∧ S.times i ≤ k := by
    have le : S.times i ≤ ∑ j, S.times j :=
      single_le_sum (fun j _ => (hs.1 j).2.le) (mem_univ i)
    exact ⟨(hs.1 i).2.le,le.trans_eq hs.2.1⟩
  let c : Code k q := ⟨⟨n,by omega⟩,fun i =>
    (⟨(S.row i).1.toNat,by have := (valid i).2.1; omega⟩,
     ⟨(S.row i).2.toNat,by have := (valid i).2.2.2; omega⟩,
     ⟨(S.times i).toNat,by have := count i; omega⟩)⟩
  have h1 : (decode c).row = S.row := by
    funext i
    apply Prod.ext
    · exact Int.toNat_of_nonneg (valid i).1
    · exact Int.toNat_of_nonneg (valid i).2.2.1
  have h2 : (decode c).times = S.times :=
    funext fun i => Int.toNat_of_nonneg (count i).1
  have h3 : decode c = S := by
    change (Plan.mk (decode c).row (decode c).times : Plan n) = S
    rw [h1,h2]
  exact ⟨c,by rw [h3]; exact hs,by rw [h3]⟩

/-- Every convex integer-row objective on a finite count polygon
has a minimizing plan represented by at most three records. The
same plan minimizes among rational mixtures of arbitrary size. -/
theorem exists_optimal (closed : Closed D) (conv : Jensen D f) (box : ∀ v, D v → Box q v)
    (hs : Feasible D k m S) :
    ∃ t ≤ 3, ∃ T : Plan t, Optimal D k m f T ∧
      ∀ (r : ℕ) (A : Fin r → Point) (W : Fin r → ℤ) (d : ℤ) (B : ℝ),
        Mix D f k m B A W d → total T f ≤ B := by
  classical
  let options := univ.filter (fun c : Code k q => Feasible D k m (decode c))
  obtain ⟨j,hj,V,hv,_⟩ := three_rows closed conv hs
  obtain ⟨c,feas,_⟩ := encodable hv box hj f
  have member : options.Nonempty := ⟨c,mem_filter.mpr ⟨mem_univ _,feas⟩⟩
  obtain ⟨z,hz,best⟩ := exists_min_image options (fun w => total (decode w) f) member
  have low (r : ℕ) (A : Fin r → Point) (W : Fin r → ℤ) (d : ℤ) (B : ℝ)
      (mix : Mix D f k m B A W d) : total (decode z) f ≤ B := by
    obtain ⟨i,hi,T,ht,le⟩ := integer_hull closed conv mix
    obtain ⟨c,ok,eq⟩ := encodable ht box hi f
    exact (best c (mem_filter.mpr ⟨mem_univ _,ok⟩)).trans (eq.trans_le le)
  refine ⟨_,Nat.le_of_lt_succ z.1.isLt,decode z,⟨(mem_filter.mp hz).2,?_⟩,low⟩
  exact fun _ _ ht => low _ _ _ _ _ (plan_mix ht f)

end Minimum

/-! ## Any independent triple of contacts has area one

The divisibility argument used for rational repetitions applies
even to signed linear coordinates and test inventories outside the
polygon. Apply it to three neighboring inventories. The doubled
area divides the coordinates of both edge vectors and hence is a
unit. This proof avoids invoking a triangulation theorem.
-/

section Primitive

theorem divides_coordinates (h : Reliable D q f o) (closed : Closed D)
    (ha : TightRows D o p (anchors a b c)) (indep : area a b c ≠ 0) (v : Point) (i : Fin 3) :
    |area a b c| ∣ weights a b c v i := by
  have span := span_anchors a b c v
  have clear : Cleared (anchors a b c) (weights a b c v) |area a b c| 1 v :=
    ⟨by simpa using span.1,span.2.1,span.2.2⟩
  have eq := integral_repetitions h closed ha (abs_pos.mpr indep) (by decide) clear
  exact ⟨_,eq i⟩

theorem orientation_unit (a b c : Point) : orient a b c * orient a b c = 1 := by
  unfold orient
  split_ifs <;> norm_num

theorem unoriented {t : ℤ} (h : |area a b c| ∣ orient a b c * t) : |area a b c| ∣ t := by
  have h1 := dvd_mul_of_dvd_right h (orient a b c)
  rwa [← mul_assoc,orientation_unit,one_mul] at h1

theorem area_unit {d x y u v : ℤ} (hd : d = |x*v - y*u|) (pos : 0 < d)
    (hx : d ∣ x) (hy : d ∣ y) (hu : d ∣ u) (hv : d ∣ v) : d = 1 := by
  have div : d*d ∣ x*v - y*u := dvd_sub (mul_dvd_mul hx hv) (mul_dvd_mul hy hu)
  have div' : d*d ∣ d := ((dvd_abs _ _).mpr div).trans (dvd_of_eq hd.symm)
  have bound := Int.le_of_dvd pos div'
  have lim : d ≤ 1 := (mul_le_mul_left pos).mp (by rw [mul_one]; exact bound)
  omega

theorem contacts_unimodular (h : Reliable D q f o) (closed : Closed D)
    (ha : TightRows D o p (anchors a b c)) (indep : area a b c ≠ 0) : |area a b c| = 1 := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have c1 (v : Point) : |area a b c| ∣ area v c a := by
    apply unoriented
    simpa [weights] using divides_coordinates h closed ha indep v 1
  have c2 (v : Point) : |area a b c| ∣ area v a b := by
    apply unoriented
    simpa [weights,h20,h21] using divides_coordinates h closed ha indep v 2
  let p1 := (a.1+1,a.2)
  let p2 := (a.1,a.2+1)
  have bx : area p2 a b = (b-a).1 := by
    simp only [p2,area,det,Prod.fst_sub,Prod.snd_sub]
    ring
  have by' : area p1 a b = -(b-a).2 := by
    simp only [p1,area,det,Prod.fst_sub,Prod.snd_sub]
    ring
  have cx : area p2 c a = -(c-a).1 := by
    simp only [p2,area,det,Prod.fst_sub,Prod.snd_sub]
    ring
  have cy : area p1 c a = (c-a).2 := by
    simp only [p1,area,det,Prod.fst_sub,Prod.snd_sub]
    ring
  apply area_unit (d := |area a b c|) (x := (b-a).1) (y := (b-a).2)
    (u := (c-a).1) (v := (c-a).2) rfl
    (abs_pos.mpr indep)
  · exact bx ▸ c2 p2
  · rw [← dvd_neg,← by']; exact c2 _
  · rw [← dvd_neg,← cx]; exact c1 _
  · exact cy ▸ c1 p1

end Primitive

/-! ## Six-row verification with the four-unit quadratic term

No pointwise slope information is needed in this version.
A row other than the center is at squared distance at least one.
This absorbs the entire two-unit rounding error.
-/

structure Enclosed (D : Domain) (q : ℤ) (f : Cost) (o : Oracle) : Prop where
  counts : ∀ v, D v → Counts q v
  low : ∀ v, D v → (o.lo v : ℝ) ≤ f v
  high : ∀ v, D v → f v ≤ o.hi v
  width : ∀ v, D v → o.hi v - o.lo v ≤ 2

def raised (o : Oracle) (v : Point) := o.hi v + 4 * sq v

def allowance (q : ℤ) : ℤ := 4*q^2 + 2

theorem tangent_identity (v w : Point) :
    sq w - sq v = 2 * dot v (w-v) + sq (w-v) := by
  simp only [sq,dot,Prod.fst_sub,Prod.snd_sub]
  ring

/-- Comparing errors relative to the center avoids any difficulty
with repetitions of the center among the input rows. -/
theorem tangent_lower (h : Enclosed D q f o) (hv : D v) (hw : D w) :
    f w - f v + 8 * ((dot v w - dot v v : ℤ) : ℝ) ≤ (raised o w : ℝ) - raised o v := by
  by_cases eq : w = v
  · simp [eq]
  have close : (o.hi v : ℝ) - o.lo v ≤ 2 := by exact_mod_cast h.width v hv
  have step := tangent_identity v w
  rw [dot_sub] at step
  have key : 8 * (dot v w - dot v v) + 4 ≤ 4 * sq w - 4 * sq v := by
    linarith only [step,sq_positive eq]
  have cast : 8 * ((dot v w - dot v v : ℤ) : ℝ) + 4 ≤
      4 * (sq w : ℝ) - 4 * (sq v : ℝ) := by exact_mod_cast key
  unfold raised
  push_cast at cast ⊢
  linarith only [cast,close,h.low v hv,h.high w hw]

/-- The lifted integer cost obeys Jensen's inequality at every
integral barycenter, even if rounded upper bounds alone do not. -/
theorem raised_convex (h : Enclosed D q f o) (conv : Jensen D f) :
    Jensen D (fun v => raised o v) := by
  intro n A r d v hd ha pos span hv
  have one (i) : (r i:ℝ) * (f (A i) - f v +
      8 * ((dot v (A i) - dot v v : ℤ) : ℝ)) ≤
      (r i:ℝ) * ((raised o (A i):ℝ) - raised o v) :=
    mul_le_mul_of_nonneg_left (tangent_lower h hv (ha i)) (Int.cast_nonneg.mpr (pos i))
  have left := conv _ _ _ _ _ hd ha pos span hv
  have plane : Aff (fun w => ((dot v w - dot v v : ℤ) : ℝ)) := by
    refine ⟨-(dot v v : ℝ),v.1,v.2,?_⟩
    intro w
    simp only [Int.cast_sub,dot,Int.cast_add,Int.cast_mul]
    ring
  have zero := span_affine span plane
  simp only [sub_self,Int.cast_zero,mul_zero] at zero
  have right := sum_le_sum (s := univ) fun i _ => one i
  have moveEight (i) :
      (r i:ℝ) * (8 * ((dot v (A i) - dot v v : ℤ) : ℝ)) =
      8 * ((r i:ℝ) * ((dot v (A i) - dot v v : ℤ) : ℝ)) := by ring
  simp only [mul_add,mul_sub,moveEight,sum_add_distrib,sum_sub_distrib,← sum_mul,
    ← mul_sum,← Int.cast_sum,span.1,zero] at right
  linarith only [left,right]

theorem raised_bounds (h : Enclosed D q f o) (hv : D v) :
    o.hi v ≤ raised o v ∧ raised o v - allowance q ≤ o.lo v := by
  have range := sq_range (h.counts _ hv)
  have width := h.width _ hv
  unfold raised allowance
  omega

section RaisedTotals

variable {S : Plan n} {T : Plan h} {m : Point}

theorem raised_optimal (h : Enclosed D q f o) (conv : Jensen D f) (closed : Closed D)
    (ha : D a) (hb : D b) (hc : D c) (unimod : |area a b c| = 1)
    (hs : Feasible D k m S) (used : Used S (InTriple a b c))
    (checks : Checks D (fun v => raised o v) a b c 0) :
    Optimal D k m (fun v => raised o v) S :=
  six_rows_optimal closed (raised_convex h conv) (fun _ hv => counts_box (h.counts _ hv))
    ha hb hc unimod hs used checks

theorem raised_totals (h : Enclosed D q f o) (hs : Feasible D k m S) :
    sumInt S o.hi ≤ sumInt S (raised o) ∧
      sumInt S (raised o) - k*allowance q ≤ sumInt S o.lo := by
  constructor
  · exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (raised_bounds h (hs.1 i).1).1 (hs.1 i).2.le
  · have le := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (raised_bounds h (hs.1 i).1).2 (hs.1 i).2.le
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs.2.1] at le
    exact le

theorem raised_floor (h : Enclosed D q f o)
    (opt : Optimal D k m (fun v => raised o v) S) (ht : Feasible D k m T) :
    ((sumInt S (raised o) - k*allowance q : ℤ):ℝ) ≤ total T f := by
  have first : sumInt S (raised o) ≤ sumInt T (raised o) := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [cast_total,cast_total]
    exact opt.2 _ T ht
  have second := (sub_le_sub first le_rfl).trans (raised_totals h ht).2
  refine (Int.cast_le.mpr second).trans ?_
  rw [cast_total]
  exact total_mono ht (fun i => h.low _ (ht.1 i).1)

theorem raised_width (h : Enclosed D q f o) (hs : Feasible D k m S)
    {l u : ℤ} (width : u-l ≤ 2) :
    sumInt S o.hi - l - max 0 (sumInt S (raised o) - k*allowance q - u) ≤
      k*allowance q + 2 := by
  have := (raised_totals h hs).1
  omega

theorem raised_bits {K Q β γ : ℕ} (hk : K < 2^β) (hq : Q < 2^γ) :
    (K : ℤ)*allowance Q + 2 ≤ 2^(β + 2*γ + 4) := by
  let x : ℤ := 2^β
  let y : ℤ := 2^γ
  have h1 : (K:ℤ) < x := by unfold x; exact_mod_cast hk
  have h2 : (Q:ℤ) < y := by unfold y; exact_mod_cast hq
  have pos : 1 ≤ y := by omega
  have h3 := pow_le_pow_left₀ (Int.natCast_nonneg Q) h2.le 2
  have h4 : 1 ≤ y^2 := one_le_pow₀ pos
  have h5 : allowance Q ≤ 6*y^2 := by unfold allowance; linarith only [h3,h4]
  have h6 := mul_le_mul h1.le h5 (by unfold allowance; positivity) (by omega)
  have h7 : 1 ≤ x*y^2 := one_le_mul_of_one_le_of_one_le (by omega) h4
  rw [pow_add,pow_add,Nat.mul_comm 2 γ,pow_mul]
  change (K:ℤ)*allowance Q + 2 ≤ x*y^2*2^4
  linarith only [h6,h7]

end RaisedTotals

/-! ## Recovering the repetitions by two integer determinants -/

def secondWeight (a b c m : Point) (k : ℤ) :=
  det (m - scale k a) (c-a) * area a b c

def thirdWeight (a b c m : Point) (k : ℤ) :=
  det (b-a) (m - scale k a) * area a b c

def repetitions (a b c m : Point) (k : ℤ) :=
  let i := secondWeight a b c m k
  let j := thirdWeight a b c m k
  triple (k-i-j) i j

theorem cramer (m : Point) (k : ℤ) (unimod : |area a b c| = 1) :
    Cleared (anchors a b c) (repetitions a b c m k) 1 k m := by
  have sqarea : area a b c ^ 2 = 1 := by
    rw [← sq_abs,unimod,one_pow]
  have first : secondWeight a b c m k * (b.1-a.1) +
      thirdWeight a b c m k * (c.1-a.1) = m.1-k*a.1 := by
    calc
      _ = area a b c ^ 2 * (m.1-k*a.1) := by
        simp only [secondWeight,thirdWeight,det,area,scale,Prod.fst_sub,Prod.snd_sub]
        ring
      _ = _ := by rw [sqarea,one_mul]
  have second : secondWeight a b c m k * (b.2-a.2) +
      thirdWeight a b c m k * (c.2-a.2) = m.2-k*a.2 := by
    calc
      _ = area a b c ^ 2 * (m.2-k*a.2) := by
        simp only [secondWeight,thirdWeight,det,area,scale,Prod.fst_sub,Prod.snd_sub]
        ring
      _ = _ := by rw [sqarea,one_mul]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  constructor <;> simp [Fin.sum_univ_three,anchors,triple,repetitions,h20,h21] <;>
    linarith only [first,second]

/-- When the three repetitions are positive the plan is ready
without dropping any vertices. -/
theorem triangle_plan {m : Point} (k : ℤ) (unimod : |area a b c| = 1)
    (ha : D a) (hb : D b) (hc : D c)
    (pos : ∀ i, 0 < repetitions a b c m k i) :
    Feasible D k m (Plan.mk (anchors a b c) (repetitions a b c m k)) := by
  obtain ⟨ht,hx,hy⟩ := cramer m k unimod
  rw [one_mul] at ht hx hy
  exact ⟨fun i => ⟨anchor_all ha hb hc i,pos i⟩,ht,hx,hy⟩

section Ratios

variable {Z : Sites} {L : ℝ}

theorem true_convex (Z : Sites) (hL : 0 ≤ L) (hD : ∀ v, D v → Counts q v) :
    Jensen D (logCost Z L q) := by
  intro n A r d v hd ha hr span hv
  obtain ⟨t,ht,atMax,_⟩ := attained Z q v
  have safe := safe_at_maximum (hD v hv) atMax
  have good (i) (pos : 0 < r i) : Safe Z q (A i) t := by
    intro j eq
    have sum := span_copies span q j
    rw [safe j eq,mul_zero] at sum
    have one : r i * copies q (A i) j ≤ ∑ b, r b * copies q (A b) j :=
      single_le_sum (f := fun b => r b * copies q (A b) j)
        (fun b _ => mul_nonneg (hr b) (copies_nonneg (hD _ (ha b)) _)) (mem_univ i)
    rw [sum] at one
    apply le_antisymm _ (copies_nonneg (hD _ (ha i)) _)
    exact (mul_le_mul_left pos).mp (by simpa only [mul_zero] using one)
  rw [← point_equal (hD _ hv) atMax,← span_affine span (atPoint_aff _ _ _ _)]
  apply sum_le_sum
  intro i _
  rcases (hr i).eq_or_lt with zero | pos
  · simp [← zero]
  · exact mul_le_mul_of_nonneg_left (point_bound (hD _ (ha i)) (good i pos) ht hL)
      (Int.cast_nonneg.mpr pos.le)

theorem regularized_convex (h : Reliable D q f o) : Jensen D (fun v => height o v) := by
  intro n A r d v _ ha hr span hv
  have eq := span_affine span (eval_aff (support o v))
  rw [support_touch] at eq
  rw [← eq]
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (support_valid h hv (ha i)))
    (Int.cast_nonneg.mpr (hr i))

/-! ## Numerical report and exact multiplicative optimality -/

section Reporting

variable {m : Point} {S : Plan n} {T : Plan h}

theorem exact_ratio (hL : 0 < L) (hD : ∀ v, D v → Counts q v)
    (opt : Optimal D k m (logCost Z L q) S) (ht : Feasible D k m T) :
    ratio Z q k m S ≤ ratio Z q k m T := by
  have hp := zero_lt_one.trans_le (one_le opt.1 hD Z)
  have hp' := zero_lt_one.trans_le (one_le ht hD Z)
  apply (Real.log_le_log_iff hp hp').mp
  apply (mul_le_mul_left hL).mp
  rw [← full_log opt.1,← full_log ht]
  exact sub_le_sub (opt.2 _ T ht) le_rfl

def lower (S : Plan n) (o : Oracle) (k q baseHigh : ℤ) : ℤ :=
  max 0 (sumInt S (height o) - k*err q - baseHigh)

def chosenLow (S : Plan n) (o : Oracle) (baseHigh : ℤ) : ℤ :=
  max 0 (sumInt S o.lo - baseHigh)

def upper (S : Plan n) (o : Oracle) (baseLow : ℤ) := sumInt S o.hi - baseLow

theorem chosen_report {b l : ℤ} (hL : 0 ≤ L) (h : Reliable D q (logCost Z L q) o)
    (hs : Feasible D k m S) (base : (l : ℝ) ≤ logCost Z L (k*q) m ∧ logCost Z L (k*q) m ≤ b) :
    (chosenLow S o b : ℝ) ≤ L*Real.log (ratio Z q k m S) ∧
      L*Real.log (ratio Z q k m S) ≤ upper S o l := by
  have nonneg := mul_nonneg hL (Real.log_nonneg (one_le hs h.counts Z))
  rw [chosenLow,Int.cast_max,Int.cast_zero,Int.cast_sub,upper,Int.cast_sub,← full_log hs]
  rw [← full_log hs] at nonneg
  exact ⟨max_le nonneg (sub_le_sub (low_total h hs) base.2),
    sub_le_sub (high_total h hs) base.1⟩

theorem lower_report {b : ℤ} (hL : 0 ≤ L) (h : Reliable D q (logCost Z L q) o)
    (opt : Optimal D k m (fun v => height o v) S) (ht : Feasible D k m T)
    (base : logCost Z L (k*q) m ≤ b) :
    (lower S o k q b : ℝ) ≤ L*Real.log (ratio Z q k m T) := by
  have nonneg := mul_nonneg hL (Real.log_nonneg (one_le ht h.counts Z))
  rw [lower,Int.cast_max,Int.cast_zero,Int.cast_sub]
  refine max_le nonneg ?_
  rw [← full_log ht]
  exact sub_le_sub (every_competitor h opt ht) base

theorem ordered_report {b l : ℤ} (hL : 0 ≤ L) (h : Reliable D q (logCost Z L q) o)
    (hs : Feasible D k m S) (base : (l : ℝ) ≤ logCost Z L (k*q) m ∧ logCost Z L (k*q) m ≤ b)
    (width : b-l ≤ 2) :
    0 ≤ lower S o k q b ∧ lower S o k q b ≤ chosenLow S o b ∧
      chosenLow S o b ≤ upper S o l ∧ upper S o l - lower S o k q b ≤ k * err q + 2 := by
  obtain ⟨lo,hi⟩ := chosen_report hL h hs base
  have le : chosenLow S o b ≤ upper S o l := Int.cast_le.mp (lo.trans hi)
  refine ⟨le_max_left _ _,?_,le,report_width h hs l b width⟩
  exact max_le_max le_rfl (sub_le_sub (height_low h hs) le_rfl)

theorem dyadic_gap {b r : ℕ} (hr : r ≤ b)
    (h : Reliable D q (logCost Z (2^b) q) o)
    (opt : Optimal D k m (fun v => height o v) S) (ht : Feasible D k m T)
    (enough : k*err q + 2 ≤ 2^(b-r)) :
    Real.log (ratio Z q k m S) - Real.log (ratio Z q k m T) ≤ ((2:ℝ)^r)⁻¹ := by
  have gap := interval_gap h opt ht
  have den : (2:ℝ)^b * ((2:ℝ)^r)⁻¹ = 2^(b-r) := by
    calc
      _ = (2^(b-r)*2^r) * ((2:ℝ)^r)⁻¹ := by rw [← pow_add,Nat.sub_add_cancel hr]
      _ = _ := by rw [mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  apply (mul_le_mul_left (show 0 < (2:ℝ)^b by positivity)).mp
  rw [mul_sub,← full_log opt.1,← full_log ht,den]
  have bound : ((k*err q : ℤ) : ℝ) ≤ 2^(b-r) := by
    exact_mod_cast (show k*err q ≤ 2^(b-r) by omega)
  linarith only [gap,bound]

end Reporting

/-! ## Application of the six-row test to the true norm -/

section Application

variable {m : Point} {S : Plan n} {T : Plan h}

/-- If the two outgoing rows admit a common maximizer, their edge
needs no numerical test. This includes ties at endpoints. -/
theorem shared_edge (ha : Counts q a) (hb : Counts q b) (hc : Counts q c)
    (hD : ∀ u, D u → Counts q u) (hL : 0 ≤ L) (ht : t ∈ interval)
    (e1 : Maximizes Z q a t) (e2 : Maximizes Z q b t) :
    Edge D (logCost Z L q) a b c 0 := by
  intro hd
  have span : Span 3 (anchors a b c) (triple 1 1 (-1)) 1 (flip a b c) := by
    apply triple_span (by decide)
    · simp only [flip,Prod.fst_add,Prod.fst_sub]
      ring
    · simp only [flip,Prod.snd_add,Prod.snd_sub]
      ring
  have pos (i) (hi : 0 < triple 1 1 (-1) i) : Maximizes Z q (anchors a b c i) t := by
    unfold triple at hi
    unfold anchors
    split_ifs at * <;> first | exact e1 | exact e2 | omega
  have bnd := signed_lower span (by decide) (hD _ hd) (anchor_all ha hb hc) hL ht pos
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [Fin.sum_univ_three,triple,anchors,h20,h21] at bnd
  linarith only [bnd]

/-- A complete proof may mix interval separation, the common-point
test and any other rigorous edge comparison. -/
theorem six_exact_ratio (hD : ∀ u, D u → Counts q u) (hL : 0 < L)
    (closed : Closed D) (ha : D a) (hb : D b) (hc : D c) (unimod : |area a b c| = 1)
    (hs : Feasible D k m S) (used : Used S (InTriple a b c))
    (checks : Checks D (logCost Z L q) a b c 0)
    (ht : Feasible D k m T) :
    ratio Z q k m S ≤ ratio Z q k m T :=
  exact_ratio hL hD
    (six_rows_optimal closed (true_convex Z hL.le hD)
      (fun _ hv => counts_box (hD _ hv)) ha hb hc unimod hs used checks) ht

/-- The numerical check controls the actual scaled log ratio, with
the full norm subtracted once. -/
theorem six_log_gap {E : ℤ} (h : Reliable D q (logCost Z L q) o) (hL : 0 ≤ L)
    (closed : Closed D) (ha : D a) (hb : D b) (hc : D c) (unimod : |area a b c| = 1)
    (hs : Feasible D k m S) (used : Used S (InTriple a b c))
    (tests : Tests D o a b c E) (ht : Feasible D k m T) :
    L * (Real.log (ratio Z q k m S) - Real.log (ratio Z q k m T)) ≤
      ((k*q^2*E : ℤ) : ℝ) := by
  have le := six_rows_gap closed (true_convex Z hL h.counts)
    (fun _ hv => counts_box (h.counts _ hv)) ha hb hc unimod hs used
    (Int.cast_nonneg.mpr tests.1) (measured_checks h ha hb hc tests) ht
  rw [mul_sub,← full_log hs,← full_log ht]
  push_cast
  linarith only [le]

theorem six_log_floor {E b : ℤ} (h : Reliable D q (logCost Z L q) o) (hL : 0 ≤ L)
    (closed : Closed D) (ha : D a) (hb : D b) (hc : D c) (unimod : |area a b c| = 1)
    (hs : Feasible D k m S) (used : Used S (InTriple a b c))
    (tests : Tests D o a b c E) (ht : Feasible D k m T)
    (base : logCost Z L (k*q) m ≤ b) :
    ((max 0 (sumInt S o.lo - k*q^2*E - b) : ℤ) : ℝ) ≤ L * Real.log (ratio Z q k m T) := by
  rw [Int.cast_max,Int.cast_zero,Int.cast_sub]
  refine max_le (mul_nonneg hL (Real.log_nonneg (one_le ht h.counts Z))) ?_
  rw [← full_log ht]
  exact sub_le_sub (six_row_floor h closed (true_convex Z hL h.counts)
    ha hb hc unimod hs used tests ht) base

theorem six_log_bits {E : ℤ} {b r : ℕ} (hr : r ≤ b)
    (h : Reliable D q (logCost Z (2^b) q) o)
    (closed : Closed D) (ha : D a) (hb : D b) (hc : D c) (unimod : |area a b c| = 1)
    (hs : Feasible D k m S) (used : Used S (InTriple a b c))
    (tests : Tests D o a b c E) (ht : Feasible D k m T)
    (enough : k*q^2*E ≤ 2^(b-r)) :
    Real.log (ratio Z q k m S) - Real.log (ratio Z q k m T) ≤ ((2:ℝ)^r)⁻¹ := by
  have gap := six_log_gap h (by positivity) closed ha hb hc unimod hs used tests ht
  apply (mul_le_mul_left (show 0 < (2:ℝ)^b by positivity)).mp
  refine gap.trans ?_
  have upper : ((k*q^2*E : ℤ) : ℝ) ≤ 2^(b-r) := by exact_mod_cast enough
  refine upper.trans_eq ?_
  rw [show (2:ℝ)^b = 2^(b-r)*2^r by rw [← pow_add,Nat.sub_add_cancel hr],
    mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

end Application

theorem raised_log_floor {S : Plan n} {T : Plan h} {m : Point} {b : ℤ}
    (h : Enclosed D q (logCost Z L q) o) (hL : 0 ≤ L)
    (closed : Closed D) (ha : D a) (hb : D b) (hc : D c) (unimod : |area a b c| = 1)
    (hs : Feasible D k m S) (used : Used S (InTriple a b c))
    (checks : Checks D (fun v => raised o v) a b c 0) (ht : Feasible D k m T)
    (base : logCost Z L (k*q) m ≤ b) :
    ((max 0 (sumInt S (raised o) - k*allowance q - b) : ℤ) : ℝ) ≤
      L * Real.log (ratio Z q k m T) := by
  have opt := raised_optimal h (true_convex Z hL h.counts) closed ha hb hc unimod hs used checks
  rw [Int.cast_max,Int.cast_zero,Int.cast_sub]
  refine max_le (mul_nonneg hL (Real.log_nonneg (one_le ht h.counts Z))) ?_
  rw [← full_log ht]
  exact sub_le_sub (raised_floor h opt ht) base

end Ratios

/-- The exact logarithm of the continuous norm has the same
three-row property. Every competing plan has the original inventory. -/
theorem three_site_optimum {S : Plan n} {m : Point}
    (closed : Closed D) (counts : ∀ v, D v → Counts q v)
    (hs : Feasible D k m S) (Z : Sites) :
    ∃ j ≤ 3, ∃ T : Plan j, Feasible D k m T ∧
      (∀ (r : ℕ) (V : Plan r), Feasible D k m V → ratio Z q k m T ≤ ratio Z q k m V) ∧
      ∀ t : ℝ, (∏ i, amplitude Z q (T.row i) t ^ (T.times i).toNat) =
        amplitude Z (k*q) m t := by
  obtain ⟨j,hj,T,opt,_⟩ := exists_optimal closed (true_convex Z zero_le_one counts)
    (fun _ hv => counts_box (counts _ hv)) hs
  exact ⟨j,hj,T,opt.1,fun r V hv => exact_ratio zero_lt_one counts opt hv,
    product_identity opt.1 counts Z⟩

/-! ## The three-count domain and a feasible starting point

Rows are restricted by integer bounds on both stored sites and
the complement. This includes rounded symmetric radius bounds.
-/

def Window (q : ℤ) (lower upper : Fin 3 → ℤ) : Domain :=
  fun u => ∀ j, lower j ≤ copies q u j ∧ copies q u j ≤ upper j

structure WindowData (k q : ℤ) (m : Point) (lower upper : Fin 3 → ℤ) : Prop where
  pos : 0 < k
  low : ∀ j, 0 ≤ lower j
  meanLow : ∀ j, k * lower j ≤ copies (k*q) m j
  meanHigh : ∀ j, copies (k*q) m j ≤ k * upper j

section Windows

variable {m : Point} {L U : Fin 3 → ℤ}

theorem window_counts (hm : WindowData k q m L U) (hu : Window q L U u) : Counts q u := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have low (j) := (hm.low j).trans (hu j).1
  exact ⟨by simpa [copies] using low 0,by simpa [copies] using low 1,
    by simpa [copies,h20,h21] using low 2⟩

theorem window_closed (q : ℤ) (L U : Fin 3 → ℤ) : Closed (Window q L U) := by
  intro n A r d v hd rows positive span j
  have h := span_copies span q j
  have low := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (rows i j).1 (positive i)
  have high := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (rows i j).2 (positive i)
  rw [← sum_mul,span.1,h] at low
  rw [h,← sum_mul,span.1] at high
  exact ⟨(mul_le_mul_left hd).mp low,(mul_le_mul_left hd).mp high⟩

theorem window_necessary {S : Plan n} (hs : Feasible (Window q L U) k m S)
    (j : Fin 3) : k * L j ≤ copies (k*q) m j ∧ copies (k*q) m j ≤ k * U j := by
  have low := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left ((hs.1 i).1 j).1 (hs.1 i).2.le
  have high := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left ((hs.1 i).1 j).2 (hs.1 i).2.le
  rw [← sum_mul,hs.2.1,inventory hs] at low
  rw [inventory hs,← sum_mul,hs.2.1] at high
  exact ⟨low,high⟩

/-- A difference of two rounded prefixes gives a valid single
count. A multiple of the denominator contributes an exact integer. -/
theorem prefix_difference {m l u a : ℤ} (hk : 0 < k)
    (lo : k*l ≤ m) (hi : m ≤ k*u) :
    l ≤ (a+m)/k - a/k ∧ (a+m)/k - a/k ≤ u := by
  have h1 : (a+k*l)/k = a/k + l := by rw [mul_comm k,Int.add_mul_ediv_right _ _ hk.ne']
  have h2 : (a+k*u)/k = a/k + u := by rw [mul_comm k,Int.add_mul_ediv_right _ _ hk.ne']
  have left := Int.ediv_le_ediv hk (add_le_add (le_refl a) lo)
  have right := Int.ediv_le_ediv hk (add_le_add (le_refl a) hi)
  omega

/-- Summing successive shifted floors amounts to translating the
summation window by one. Only one endpoint term changes. -/
theorem floor_sum (N : ℕ) (hn : 0 < N) (a : ℤ) (ha : 0 ≤ a) :
    (∑ i : Fin N, (a+i.val)/N) = a := by
  have hk : (0:ℤ) < N := by exact_mod_cast hn
  have facts (n : ℕ) : (∑ i ∈ range N, ((n:ℤ)+i)/N) = (n:ℤ) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_add]
      apply sum_eq_zero
      intro i hi
      exact Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast mem_range.mp hi)
    | succ n ih =>
      let F := fun i : ℕ => ((n:ℤ)+i)/N
      have h := sum_range_succ F N
      rw [sum_range_succ' F N] at h
      have h1 : F N = F 0 + 1 := by
        have h2 := Int.add_mul_ediv_right (n:ℤ) 1 hk.ne'
        simpa [F] using h2
      have h2 : ∑ i ∈ range N, F i = (n : ℤ) := ih
      rw [h1,h2] at h
      have eq (i : ℕ) : (((n+1:ℕ):ℤ)+i)/N = F (i+1) := by
        unfold F
        rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
        congr 1
        ring
      rw [sum_congr rfl (fun i _ => eq i)]
      omega
  rw [Fin.sum_univ_eq_sum_range (fun i => (a + (i:ℤ)) / N)]
  simpa only [Int.toNat_of_nonneg ha] using facts a.toNat

def cyclic (N : ℕ) (m : Point) (i : Fin N) : Point :=
  ((m.1+i.val)/N, (m.1+m.2+i.val)/N - (m.1+i.val)/N)

theorem cyclic_row {N : ℕ} (hm : WindowData N q m L U) (i : Fin N) :
    Window q L U (cyclic N m i) := by
  have iz : (i.val : ℤ) / N = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.isLt)
  have right : ((m.1+m.2+i.val) + third ((N:ℤ)*q) m)/N = q := by
    rw [show (m.1+m.2+i.val) + third ((N:ℤ)*q) m = i.val + q*N by unfold third; ring]
    rw [Int.add_mul_ediv_right _ _ hm.pos.ne',iz,zero_add]
  intro j
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
  · have h := prefix_difference (a := (i.val:ℤ)) hm.pos (hm.meanLow 0) (hm.meanHigh 0)
    simpa [copies,cyclic,iz,add_comm m.1] using h
  · have h := prefix_difference (a := m.1+i.val) hm.pos (hm.meanLow 1) (hm.meanHigh 1)
    simpa [copies,cyclic,show m.1+i.val+m.2 = m.1+m.2+i.val by ring] using h
  · have h := prefix_difference (a := m.1+m.2+i.val) hm.pos (hm.meanLow 2) (hm.meanHigh 2)
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [copies,if_neg h20,if_neg h21,right] at h ⊢
    unfold third cyclic
    simp only
    omega

theorem cyclic_plan {N : ℕ} (hm : WindowData N q m L U) :
    Feasible (Window q L U) N m (Plan.mk (cyclic N m) (fun _ => 1)) := by
  have hN := hm.pos
  have hn : 0 < N := by exact_mod_cast hN
  have pos (j) : 0 ≤ copies ((N:ℤ)*q) m j :=
    (mul_nonneg hN.le (hm.low j)).trans (hm.meanLow j)
  have h1 : 0 ≤ m.1 := by simpa [copies] using pos 0
  have h2 : 0 ≤ m.2 := by simpa [copies] using pos 1
  refine ⟨fun i => ⟨cyclic_row hm i,show (0:ℤ) < 1 by decide⟩,?_,?_,?_⟩
  · simp
  · simpa only [cyclic,one_mul] using floor_sum N hn m.1 h1
  · simp only [cyclic,one_mul,sum_sub_distrib,floor_sum N hn m.1 h1,
      floor_sum N hn (m.1+m.2) (add_nonneg h1 h2)]
    ring

end Windows

/-- Arbitrarily large k and q are allowed. The window data are
integer lower and upper bounds after applying any radius. -/
theorem window_optimum {N : ℕ} {m : Point} {L U : Fin 3 → ℤ} (Z : Sites)
    (hm : WindowData N q m L U) :
    ∃ j ≤ 3, ∃ T : Plan j, Feasible (Window q L U) N m T ∧
      (∀ (r : ℕ) (V : Plan r), Feasible (Window q L U) N m V →
        ratio Z q N m T ≤ ratio Z q N m V) ∧
      ∀ t : ℝ, (∏ i, amplitude Z q (T.row i) t ^ (T.times i).toNat) =
        amplitude Z (N*q) m t :=
  three_site_optimum (window_closed _ _ _) (fun _ hv => window_counts hm hv)
    (cyclic_plan hm) Z

#print axioms counts_range
#print axioms sq_range
#print axioms dot_add
#print axioms dot_sub
#print axioms dot_scale
#print axioms dot_move
#print axioms dot_turn
#print axioms eval_aff
#print axioms const_aff
#print axioms add_aff
#print axioms times_aff
#print axioms quote_aff
#print axioms quote_den
#print axioms quote_touch
#print axioms third_sum
#print axioms cast_total
#print axioms total_mono
#print axioms total_eq
#print axioms total_plus
#print axioms total_shift
#print axioms total_affine
#print axioms affine_invariant
#print axioms optimal_price
#print axioms reliable_bounds
#print axioms cost_height
#print axioms support_touch
#print axioms rounded_step
#print axioms support_diff
#print axioms support_gap
#print axioms sq_positive
#print axioms support_strict
#print axioms support_valid
#print axioms simplex_det
#print axioms area_rotate
#print axioms area_zero
#print axioms area_bound
#print axioms area_aff
#print axioms area_sum
#print axioms area_x
#print axioms area_y
#print axioms area_duplicate
#print axioms interp_aff
#print axioms interp_touch
#print axioms area_term
#print axioms integer_area
#print axioms interp_bound
#print axioms third_anchor
#print axioms correction
#print axioms cut_equiv
#print axioms violator_remains
#print axioms separates
#print axioms weak_price
#print axioms strong_off
#print axioms level_coordinates
#print axioms row_on_level
#print axioms level_hi
#print axioms level_lo
#print axioms level_coverage
#print axioms midpoint_row
#print axioms polygon_closed
#print axioms same_parity
#print axioms midpoint_eval
#print axioms gap_midpoint
#print axioms contact_injective
#print axioms contact_bound
#print axioms interval_certificate
#print axioms interpolation_valid
#print axioms exact_certificate
#print axioms low_total
#print axioms high_total
#print axioms height_low
#print axioms height_high
#print axioms every_competitor
#print axioms interval_gap
#print axioms report_width
#print axioms bits_suffice
#print axioms orient_area
#print axioms weighted_three
#print axioms span_anchors
#print axioms span_affine
#print axioms copies_nonneg
#print axioms count_aff
#print axioms atPoint_score
#print axioms score_aff
#print axioms atPoint_aff
#print axioms amplitude_norm
#print axioms mass_nonneg
#print axioms attained
#print axioms below_peak
#print axioms safe_power
#print axioms safe_mass
#print axioms peak_pos
#print axioms safe_at_maximum
#print axioms safe_identity
#print axioms point_bound
#print axioms point_equal
#print axioms real_witness
#print axioms span_copies
#print axioms anchor_mem
#print axioms anchor_all
#print axioms zero_forces_zero
#print axioms signed_safe
#print axioms signed_lower
#print axioms single_active
#print axioms anchor_lower
#print axioms exact_from_anchors
#print axioms inventory
#print axioms inventory_nonneg
#print axioms inventory_cast
#print axioms product_identity
#print axioms mass_identity
#print axioms product_positive
#print axioms one_le
#print axioms full_log
#print axioms unit
#print axioms identical_row
#print axioms distance_sq
#print axioms endpoint_max
#print axioms span_eval
#print axioms closed_polygon
#print axioms no_average
#print axioms minus_integer_parts
#print axioms complement_parts
#print axioms complementary
#print axioms find_residues
#print axioms integral_repetitions
#print axioms rational_to_plan
#print axioms four_relation
#print axioms four_sum
#print axioms dependence
#print axioms positive_term
#print axioms choose_pivot
#print axioms pivot_weights
#print axioms erase_zero
#print axioms restrict_contacts
#print axioms reduce_contacts
#print axioms compact_plan
#print axioms hull_optimum
#print axioms plan_mix
#print axioms integral_mix
#print axioms orient_relation
#print axioms pivot_mix
#print axioms drop_zero
#print axioms compress_mix
#print axioms update_sum
#print axioms update_bill
#print axioms update_counts
#print axioms denominator_step
#print axioms round_three
#print axioms integer_hull
#print axioms three_rows
#print axioms flip_aff
#print axioms edge_rotate
#print axioms coord_rotate
#print axioms triple_span
#print axioms tri_jensen
#print axioms one_positive
#print axioms two_positive
#print axioms six_bound
#print axioms counts_box
#print axioms area_swap
#print axioms ordered_area
#print axioms area_box
#print axioms unimodular_coords
#print axioms oriented_bound
#print axioms unimodular_nonzero
#print axioms six_row_bound
#print axioms six_rows_iff
#print axioms measured_edge
#print axioms measured_checks
#print axioms lifted_edge
#print axioms lifted_tests
#print axioms six_width
#print axioms six_rows_optimal
#print axioms six_rows_gap
#print axioms six_row_floor
#print axioms six_report_width
#print axioms lower_mix
#print axioms swapped_count
#print axioms swapped_cost
#print axioms exchange_mix
#print axioms necessary_edge
#print axioms necessary_checks
#print axioms encodable
#print axioms exists_optimal
#print axioms divides_coordinates
#print axioms orientation_unit
#print axioms unoriented
#print axioms area_unit
#print axioms contacts_unimodular
#print axioms tangent_identity
#print axioms tangent_lower
#print axioms raised_convex
#print axioms raised_bounds
#print axioms raised_optimal
#print axioms raised_totals
#print axioms raised_floor
#print axioms raised_width
#print axioms raised_bits
#print axioms cramer
#print axioms triangle_plan
#print axioms true_convex
#print axioms regularized_convex
#print axioms exact_ratio
#print axioms chosen_report
#print axioms lower_report
#print axioms ordered_report
#print axioms dyadic_gap
#print axioms shared_edge
#print axioms six_exact_ratio
#print axioms six_log_gap
#print axioms six_log_floor
#print axioms six_log_bits
#print axioms raised_log_floor
#print axioms three_site_optimum
#print axioms window_counts
#print axioms window_closed
#print axioms window_necessary
#print axioms prefix_difference
#print axioms floor_sum
#print axioms cyclic_row
#print axioms cyclic_plan
#print axioms window_optimum

end TrianglePrice
