import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Endpoint certificates for balanced quadratic inventories. The integer
scores can be arbitrary. Positions in a list are root occurrences, with
no distinctness requirement. All comparisons use the full real interval.
-/

noncomputable section
namespace PQSP.Ratio

structure Site where
  a : ℝ
  h : ℝ
  hpos : 0 ≤ h
  guard : 4*a^2 + 2*|a| ≤ 1 + a^2 + h
  score : ℤ

def term (z : Site) (x : ℝ) := (x-z.a)^2+z.h

theorem term_nonneg (z : Site) (x : ℝ) : 0 ≤ term z x :=
  add_nonneg (sq_nonneg _) z.hpos

theorem end_pos (z : Site) : 0 < term z (-1) ∧ 0 < term z 1 := by
  have h := z.guard
  have k := z.hpos
  unfold term
  rcases eq_or_ne z.a 0 with e|e
  · rw [e]
    constructor <;> nlinarith
  have ha := sq_pos_of_ne_zero e
  constructor <;> nlinarith [le_abs_self z.a, neg_le_abs z.a]

/-- Interpolation by the weighted harmonic mean of the two endpoint values. -/
theorem harmonic_bound (z : Site) {x : ℝ} (hx : |x| ≤ 1) :
    (1-x)/2 * (term z x / term z (-1)) +
          (1+x)/2 * (term z x / term z 1) ≤ 1 := by
  have h₁ : 0 < term z (-1) := (end_pos z).1
  have h₂ : 0 < term z 1 := (end_pos z).2
  have hsq : 0 ≤ 1-x^2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    nlinarith
  have hab : |z.a*x| ≤ |z.a| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg z.a)).trans_eq (mul_one _)
  have h : 0 ≤ 1+z.a^2+z.h+2*z.a*x-4*z.a^2 := by
    linarith [z.guard, neg_le_abs (z.a*x)]
  have e : (1 - ((1-x)/2 * (term z x / term z (-1)) +
      (1+x)/2 * (term z x / term z 1))) * term z (-1) * term z 1 =
      (1-x^2)*(1+z.a^2+z.h+2*z.a*x-4*z.a^2) := by
    field_simp
    unfold term
    ring
  have hh := e.symm ▸ mul_nonneg hsq h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left hh h₂) h₁)

/-- The same inequality in logarithmic form, only where the term is positive. -/
theorem log_interpolate (z : Site) {x : ℝ} (hx : |x| ≤ 1) (hp : 0 < term z x) :
    Real.log (term z x) ≤
       (1-x)/2 * Real.log (term z (-1)) + (1+x)/2 * Real.log (term z 1) := by
  obtain ⟨h1,h2⟩ := end_pos z
  obtain ⟨l,r⟩ := abs_le.mp hx
  have p := Real.log_le_sub_one_of_pos (div_pos hp h1)
  have q := Real.log_le_sub_one_of_pos (div_pos hp h2)
  rw [Real.log_div hp.ne' h1.ne'] at p
  rw [Real.log_div hp.ne' h2.ne'] at q
  have a := mul_le_mul_of_nonneg_left p (show 0 ≤ (1-x)/2 by linarith)
  have b := mul_le_mul_of_nonneg_left q (show 0 ≤ (1+x)/2 by linarith)
  linarith [harmonic_bound z hx]

def value : List Site → ℝ → ℝ
  | [], _ => 1
  | z::zs, x => term z x * value zs x

def peak (l : List Site) := max (value l (-1)) (value l 1)

theorem value_nonneg (l : List Site) (x : ℝ) : 0 ≤ value l x := by
  induction l with
  | nil => simp [value]
  | cons z l ih => exact mul_nonneg (term_nonneg z x) ih

theorem edge_pos (l : List Site) : 0 < value l (-1) ∧ 0 < value l 1 := by
  induction l with
  | nil => simp [value]
  | cons z l ih => exact ⟨mul_pos (end_pos z).1 ih.1, mul_pos (end_pos z).2 ih.2⟩

theorem value_log (l : List Site) {x : ℝ} (hx : |x| ≤ 1) (hp : 0 < value l x) :
    Real.log (value l x) ≤
       (1-x)/2 * Real.log (value l (-1)) + (1+x)/2 * Real.log (value l 1) := by
  induction l with
  | nil => simp [value]
  | cons z l ih =>
    rw [value] at hp
    have h₁ := pos_of_mul_pos_left hp (value_nonneg l x)
    have h₂ := pos_of_mul_pos_right hp (term_nonneg z x)
    simp only [value]
    rw [Real.log_mul h₁.ne' h₂.ne',
      Real.log_mul (end_pos z).1.ne' (edge_pos l).1.ne',
      Real.log_mul (end_pos z).2.ne' (edge_pos l).2.ne']
    linarith [ih h₂, log_interpolate z hx h₁]

theorem peak_pos (l : List Site) : 0 < peak l :=
  lt_of_lt_of_le (edge_pos l).1 (le_max_left _ _)

/-- The supremum of every selected squared product is a maximum at an endpoint. -/
theorem norm_on_interval (l : List Site) :
    IsGreatest {v : ℝ | ∃ x : ℝ, |x| ≤ 1 ∧ v = value l x} (peak l) := by
  constructor
  · unfold peak
    rcases le_total (value l (-1)) (value l 1) with h|h
    · exact ⟨1,by norm_num, max_eq_right h⟩
    exact ⟨-1,by norm_num,max_eq_left h⟩
  rintro _ ⟨x,hx,rfl⟩
  rcases (value_nonneg l x).eq_or_lt with h|h
  · exact h ▸ (peak_pos l).le
  apply (Real.log_le_log_iff h (peak_pos l)).mp
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have a := mul_le_mul_of_nonneg_left
    (Real.log_le_log (edge_pos l).1 (le_max_left _ (value l 1)))
    (show 0 ≤ (1-x)/2 by linarith)
  have b := mul_le_mul_of_nonneg_left
    (Real.log_le_log (edge_pos l).2 (le_max_right (value l (-1)) _))
    (show 0 ≤ (1+x)/2 by linarith)
  unfold peak
  linarith [value_log l hx h]
/-- A partition of occurrences preserving each subsequence order. -/
inductive Deal : List Site → List Site → List Site → Prop
| empty : Deal [] [] []
| left {l a b} (z : Site) (h : Deal l a b) : Deal (z::l) (z::a) b
| right {l a b} (z : Site) (h : Deal l a b) : Deal (z::l) a (z::b)

theorem identity {l a b : List Site} (h : Deal l a b) (x : ℝ) :
    value l x = value a x * value b x := by
  induction h with
  | empty => simp [value]
  | left z _ ih => simp only [value, ih]; ring
  | right z _ ih => simp only [value, ih]; ring

theorem balance {l a b : List Site} (h : Deal l a b) :
    a.length+b.length = l.length := by
  induction h with
  | empty => rfl
  | left z _ ih => simp only [List.length_cons]; omega
  | right z _ ih => simp only [List.length_cons]; omega

def ratio (l : List Site) := value l 1 / value l (-1)
def score (l : List Site) := (l.map Site.score).sum
def price (l a b : List Site) := peak a * peak b / peak l

theorem ratio_pos (l : List Site) : 0 < ratio l :=
  div_pos (edge_pos l).2 (edge_pos l).1

theorem ratio_deal {l a b : List Site} (h : Deal l a b) :
    ratio l = ratio a * ratio b := by
  unfold ratio
  rw [identity h, identity h (-1), div_mul_div_comm]

theorem ratio_cons (z : Site) (l : List Site) :
    ratio (z::l) = ratio [z] * ratio l := by
  simp only [ratio, value, mul_one, div_mul_div_comm]

theorem peak_formula (l : List Site) :
    peak l = max 1 (ratio l) * value l (-1) := by
  rw [max_mul_of_nonneg _ _ (edge_pos l).1.le, one_mul, ratio,
      div_mul_cancel₀ _ (edge_pos l).1.ne']
  rfl

/-- Exact squared amplitude cost using only three endpoint ratios. -/
theorem price_formula {l a b : List Site} (h : Deal l a b) :
    price l a b = max 1 (ratio a) * max 1 (ratio b) / max 1 (ratio l) := by
  unfold price
  rw [peak_formula a, peak_formula b, peak_formula l, identity h (-1)]
  rw [mul_mul_mul_comm]
  exact mul_div_mul_right _ _ (mul_pos (edge_pos a).1 (edge_pos b).1).ne'

/-- Enclosures are merged with no assumption on the distances between products. -/
structure Band where
  lo : ℝ
  hi : ℝ

def covers (u : Option Band) (x : ℝ) : Prop :=
  ∃ d, u = some d ∧ d.lo ≤ x ∧ x ≤ d.hi

def merge : Option Band → Option Band → Option Band
  | none, t => t
  | some t, none => some t
  | some t, some u => some ⟨min t.lo u.lo, max t.hi u.hi⟩

def stretch (r : ℝ) (u : Option Band) : Option Band :=
  u.map fun b => ⟨r*b.lo, r*b.hi⟩

theorem keep_left {s t : Option Band} {x : ℝ} (h : covers s x) :
    covers (merge s t) x := by
  obtain ⟨a,rfl,l,r⟩ := h
  cases t with
  | none => exact ⟨a,rfl,l,r⟩
  | some b => exact ⟨⟨min a.lo b.lo, max a.hi b.hi⟩,rfl,
      (min_le_left _ _).trans l, r.trans (le_max_left _ _)⟩

theorem keep_right {s t : Option Band} {x : ℝ} (h : covers t x) :
    covers (merge s t) x := by
  obtain ⟨b,rfl,l,r⟩ := h
  cases s with
  | none => exact ⟨b,rfl,l,r⟩
  | some a => exact ⟨⟨min a.lo b.lo, max a.hi b.hi⟩,rfl,
      (min_le_right _ _).trans l, r.trans (le_max_right _ _)⟩

theorem keep_stretch {s : Option Band} {x r : ℝ} (hr : 0 < r) (h : covers s x) :
    covers (stretch r s) (r*x) := by
  obtain ⟨a,rfl,l,u⟩ := h
  exact ⟨⟨r*a.lo,r*a.hi⟩,rfl,mul_le_mul_of_nonneg_left l hr.le,
    mul_le_mul_of_nonneg_left u hr.le⟩

/-- Cardinality and score table, processed from right to left. -/
def table : List Site → ℕ → ℤ → Option Band
  | [], k, j => if k = 0 ∧ j = 0 then some ⟨1,1⟩ else none
  | _::l, 0, j => table l 0 j
  | z::l, k+1, j =>
      merge (table l (k+1) j) (stretch (ratio [z]) (table l k (j-z.score)))

/-- Every allowed split reaches a bucket containing its actual product. -/
theorem enclosure {l a b : List Site} (h : Deal l a b) :
    covers (table l a.length (score a)) (ratio a) := by
  induction h with
  | empty =>
    refine ⟨⟨1,1⟩,?_,?_,?_⟩ <;> simp [table,ratio,score,value]
  | @left l a b z _ ih =>
    rw [List.length_cons, table, ratio_cons z a]
    apply keep_right
    apply keep_stretch (ratio_pos _)
    rw [show score (z::a)-z.score = score a by simp [score]]
    exact ih
  | @right l a b z _ ih =>
    cases h : a.length with
    | zero => rw [table, ← h]; exact ih
    | succ k => rw [table]; apply keep_left; rw [← h]; exact ih

/-- The bucket lower bound for a squared cost. -/
def lower (t : ℝ) (d : Band) : ℝ :=
  max 1 (max (d.lo / max 1 t) (min 1 t / d.hi))

theorem band_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (d : Band)
    (dl : d.lo ≤ x) (du : x ≤ d.hi) :
    lower (x*y) d ≤ max 1 x * max 1 y / max 1 (x*y) := by
  have h₁ : 0 < max 1 x := zero_lt_one.trans_le (le_max_left _ _)
  have h₂ : 0 < max 1 y := zero_lt_one.trans_le (le_max_left _ _)
  have h₃ : 0 < max 1 (x*y) := zero_lt_one.trans_le (le_max_left _ _)
  have hu := hx.trans_le du
  have hxy : x*y ≤ max 1 x * max 1 y :=
    mul_le_mul (le_max_right _ _) (le_max_right _ _) hy.le h₁.le
  have hm : 1 ≤ max 1 x * max 1 y := by
    simpa only [one_mul] using
      mul_le_mul (le_max_left 1 x) (le_max_left 1 y) zero_le_one h₁.le
  apply max_le
  · exact (one_le_div h₃).mpr (max_le hm hxy)
  apply max_le
  · have l : x ≤ max 1 x * max 1 y := by
      simpa only [mul_one] using
        mul_le_mul (le_max_right 1 x) (le_max_left 1 y) zero_le_one h₁.le
    exact div_le_div_of_nonneg_right (dl.trans l) h₃.le
  · apply (div_le_div_iff₀ hu h₃).mpr
    rw [min_mul_max]
    have hy' : y ≤ max 1 x * max 1 y := by
      simpa only [one_mul] using
        mul_le_mul (le_max_left 1 x) (le_max_right 1 y) hy.le h₁.le
    rw [one_mul, mul_comm x y]
    exact mul_le_mul hy' du hx.le (mul_pos h₁ h₂).le

theorem certified_lower (l : List Site) (q : ℕ) (L : ℝ)
    (cert : ∀ j d, table l q j = some d → L ≤ lower (ratio l) d)
    (a b : List Site) (h : Deal l a b) (hq : a.length = q) : L ≤ price l a b := by
  obtain ⟨d, ht, hl, hr⟩ := enclosure h
  rw [hq] at ht
  rw [price_formula h]
  apply (cert _ _ ht).trans
  rw [ratio_deal h]
  exact band_bound (ratio_pos a) (ratio_pos b) d hl hr
/-- All admissible squared costs, evaluated at three independent true maxima. -/
def costs (l : List Site) : Set ℝ :=
  {p | ∃ a b : List Site, Deal l a b ∧ a.length = l.length/2 ∧
    ∃ X Y Z : ℝ, IsGreatest {t : ℝ | ∃ x : ℝ, |x| ≤ 1 ∧ t = value a x} X ∧
      IsGreatest {t : ℝ | ∃ x : ℝ, |x| ≤ 1 ∧ t = value b x} Y ∧
      IsGreatest {t : ℝ | ∃ x : ℝ, |x| ≤ 1 ∧ t = value l x} Z ∧ p = X*Y/Z}

/-- An exact certificate can be checked at the bucket endpoints alone.
No sampled maximum or hypothesis about how to choose the scores is used. -/
theorem continuous_optimum {l a b : List Site} (h : Deal l a b)
    (hq : a.length = l.length/2)
    (check : ∀ j d, table l (l.length/2) j = some d →
      price l a b ≤ lower (ratio l) d) :
    IsLeast (costs l) (price l a b) := by
  constructor
  · exact ⟨a,b,h,hq,peak a,peak b,peak l,norm_on_interval a,
      norm_on_interval b,norm_on_interval l,rfl⟩
  rintro p ⟨f,g,hfg,hf,X,Y,Z,hX,hY,hZ,hp⟩
  rw [hp, hX.unique (norm_on_interval f), hY.unique (norm_on_interval g),
    hZ.unique (norm_on_interval l)]
  exact certified_lower l _ _ check f g hfg hf

/-- A unit lower bound cannot be increased merely because a bucket
contains products strictly on both sides of one. -/
theorem wide_interval : lower 1 ⟨1/2,2⟩ = 1 := by norm_num [lower]

/-- For a reciprocal pair from the benchmark the normalized product in
the spectral deficit is a quadratic with nonnegative coefficients in x². -/
theorem heat_pair {a : ℝ} (ha : |a| ≤ 1/2) (x : ℝ) :
    (((x-a)^2+(1-a^2))*((x+a)^2+(1-a^2))) / (4*(1-a^2)) =
      1 - (1-x^2) + (1-x^2)^2 / (4*(1-a^2)) := by
  obtain ⟨l,h⟩ := abs_le.mp ha
  have hn : 1-a^2 ≠ 0 := by nlinarith
  field_simp
  ring

def west (w : ℤ) : Site :=
  ⟨-1/2, 3/4, by norm_num, by norm_num [abs_of_pos (show (0:ℝ)<1/2 by norm_num)], w⟩

def east (w : ℤ) : Site :=
  ⟨1/2, 3/4, by norm_num, by norm_num [abs_of_pos (show (0:ℝ)<1/2 by norm_num)], w⟩

/-- The two score cells suffice to certify squared cost three,
with two separate interval maxima over the whole interval. -/
theorem two_site_exact : IsLeast (costs [west 1, east (-1)]) 3 := by
  have h : Deal [west 1, east (-1)] [west 1] [east (-1)] :=
    Deal.left _ (Deal.right _ Deal.empty)
  have c : price [west 1, east (-1)] [west 1] [east (-1)] = 3 := by
    norm_num [price, peak, value, term, west, east]
  rw [← c]
  apply continuous_optimum h (by rfl)
  intro j d hd
  rw [c]
  by_cases e : j = 1
  · subst j
    norm_num [table, west, east, merge, stretch, ratio, value, term] at hd
    subst d
    norm_num [lower,ratio,value,term,west,east]
  by_cases f : j = -1
  · subst j
    norm_num [table, west, east, merge, stretch, ratio, value, term] at hd
    subst d
    norm_num [lower,ratio,value,term,west,east]
  have e' : j-1 ≠ 0 := by omega
  have f' : j+1 ≠ 0 := by omega
  simp [table, west, east, merge, stretch, e', f'] at hd

/-- The same sites with both integer scores zero yield only the lower
bound one. This checks that the score choice can weaken a certificate. -/
theorem coarse_table :
    ∃ d, table [west 0, east 0] 1 0 = some d ∧
         lower (ratio [west 0, east 0]) d = 1 := by
  refine ⟨⟨1/3,3⟩,?_,?_⟩ <;>
    norm_num [lower, table, west, east, merge, stretch, ratio, value, term]

end PQSP.Ratio
end
