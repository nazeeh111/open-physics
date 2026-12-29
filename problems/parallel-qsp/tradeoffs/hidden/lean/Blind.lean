import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two rounding decisions when only the inventories are known

Measure positive deviations in units of 1/k. All minimax comparisons
before the hinge estimates are exact integer inequalities.

The main unconditional results are sharp_E, sharp_Z, simultaneous,
physical_table, comparison_E and comparison_Z. They concern integer
counts and signed affine tests. The probe implications at the end
take the bounds from the continuous norm analysis as hypotheses.
-/

noncomputable section
open Finset
namespace Blind

variable {k a b e i j : ℤ}

/-! ## Sharp integer constants -/

def mid (k : ℤ) := 3*k / 2

def budget (k : ℤ) := (mid k + 1)^2 / 8

def overlap (k : ℤ) := (k/2+1)/2

def peakIndex (k : ℤ) := (mid k + 3) / 4

def witnessSize (k : ℤ) := mid k + 1 - 2*peakIndex k

def baseline (k : ℤ) := k^2 / 4

def Exceptional (k : ℤ) := k = 2 ∨ k = 3 ∨ k = 6

def Valid (k a b : ℤ) : Prop := 0 ≤ b ∧ b ≤ a ∧ a+b ≤ k

def Allowed (b e : ℤ) : Prop := 0 ≤ e ∧ e ≤ b

def plus (k a b e : ℤ) : ℤ := (a+b)*(k-a-b+e)

def minus (k a b e : ℤ) : ℤ := (k-a+b)*(a-e)

def price (k a b e : ℤ) := max (plus k a b e) (minus k a b e)

def transfers (b e : ℤ) := max e (b-e)

theorem peak_error (k : ℤ) :
    (mid k+1)^2 - 4 ≤ 8*(witnessSize k * peakIndex k) ∧
    8*(witnessSize k * peakIndex k) ≤ (mid k+1)^2 := by
  let d := mid k + 1 - 4 * peakIndex k
  have bound : -2 ≤ d ∧ d ≤ 1 := by unfold d peakIndex; omega
  have h : 0 ≤ d^2 ∧ d^2 ≤ 4 := by
    refine ⟨sq_nonneg _,?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr bound.1) (sub_nonneg.mpr bound.2),bound.1]
  unfold d at h
  unfold witnessSize
  constructor <;> linarith only [h.1,h.2]

/-- The nearest integer to (floor(3k/2)+1)/4 realizes the
quadratic maximum, including the case of equal nearest integers. -/
theorem peak_product (k : ℤ) : budget k = witnessSize k * peakIndex k := by
  have h := peak_error k
  unfold budget
  omega

theorem product_bound {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (side : x + 2*y ≤ mid k + 1) : x*y ≤ budget k := by
  have h := pow_le_pow_left₀ (show 0 ≤ x + 2*y by omega) side 2
  have h1 : 8 * (x*y) ≤ (mid k+1)^2 := by
    linarith only [h,sq_nonneg (x-2*y)]
  unfold budget
  omega

/-- These bounds imply budget k divided by k squared tends to
9/32. They also give a uniform gap over one-coordinate rounding. -/
theorem asymptotic_bounds (hk : 2 ≤ k) :
    9*k^2 ≤ 32*budget k ∧ 32*budget k ≤ 9*k^2 + 12*k + 4 := by
  have ht := peak_error k
  have low : 3*k+1 ≤ 2*(mid k+1) := by unfold mid; omega
  have high : 2*(mid k+1) ≤ 3*k+2 := by unfold mid; omega
  rw [peak_product]
  constructor
  · by_cases h : k = 2
    · subst k; norm_num [mid,witnessSize,peakIndex]
    have ge : 3 ≤ k := by omega
    have h1 := pow_le_pow_left₀ (show 0 ≤ 3*k+1 by omega) low 2
    linarith only [h1,ge,ht.1]
  · have h1 := pow_le_pow_left₀ (show 0 ≤ 2*(mid k+1) by omega) high 2
    linarith only [h1,ht.2]

theorem baseline_gap (hk : 2 ≤ k) : k^2 ≤ 32*(budget k-baseline k) := by
  have h := (asymptotic_bounds hk).1
  unfold baseline
  omega

theorem baseline_bound (hk : 2 ≤ k) (x : ℤ) : x * (k-x) ≤ budget k := by
  have h := (asymptotic_bounds hk).1
  linarith only [h,sq_nonneg (2*x-k),sq_nonneg k]

/-- Except at widths two, three and six, the two target
coefficients differ by at least k/50 after normalization. -/
theorem overlap_gap (hk : 2 ≤ k) (h : ¬ Exceptional k) :
    k^2 ≤ 50 * (budget k - k*overlap k) := by
  by_cases h7 : k = 7
  · subst k; norm_num [budget,mid,overlap]
  by_cases h10 : k = 10
  · subst k; norm_num [budget,mid,overlap]
  unfold Exceptional at h
  have ht := peak_error k
  rw [peak_product]
  rcases show 4*overlap k ≤ k ∨
      (4*overlap k = k+1 ∧ 11 ≤ k ∧ 2*(mid k+1) = 3*k+1) ∨
      (4*overlap k = k+2 ∧ 14 ≤ k ∧ 2*(mid k+1) = 3*k+2) by
      unfold overlap mid; omega with low | ⟨eq,ge,m⟩ | ⟨eq,ge,m⟩
  · have h1 := (asymptotic_bounds hk).1
    rw [peak_product] at h1
    linarith only [h1,mul_le_mul_of_nonneg_left low (show 0 ≤ k by omega),sq_nonneg k]
  · have h1 := congrArg (fun u : ℤ => u^2) m
    have h2 := congrArg (fun u : ℤ => u*k) eq
    dsimp only at h1 h2
    linarith only [h1,h2,ht.1,mul_nonneg (sub_nonneg.mpr ge) (show 0 ≤ k by omega),ge]
  · have h1 := congrArg (fun u : ℤ => u^2) m
    have h2 := congrArg (fun u : ℤ => u*k) eq
    dsimp only at h1 h2
    linarith only [h1,h2,ht.1,mul_nonneg (sub_nonneg.mpr ge) (show 0 ≤ k by omega),ge]

theorem overlap_equal (hk : 2 ≤ k) : budget k = k*overlap k ↔ Exceptional k := by
  constructor
  · intro eq
    by_contra h
    have gap := overlap_gap hk h
    rw [eq,sub_self,mul_zero] at gap
    exact (not_lt_of_ge gap) (sq_pos_of_pos (by omega))
  · rintro (rfl | rfl | rfl) <;> norm_num [budget,mid,overlap]

theorem overlap_le (hk : 2 ≤ k) : k*overlap k ≤ budget k := by
  by_cases h : Exceptional k
  · exact ((overlap_equal hk).mpr h).ge
  have gap := overlap_gap hk h
  have := sq_nonneg k
  omega

/-! ## The clipped overlap

Write A = a + b, B = k - a + b, x = k - A + e and y = a - e.
Then A + 2x and B + 2y sum to 3k. Balance these two integer
expressions before imposing the bounds on the overlap e.
-/

def center (k a b : ℤ) := (mid k+1-2*k+a+b)/2

def left (k b : ℤ) := max 0 (b-overlap k)

def right (k b : ℤ) := min b (overlap k)

def choose (k a b : ℤ) := max (left k b) (min (right k b) (center k a b))

theorem clipping_range (hv : Valid k a b) :
    Allowed b (choose k a b) ∧ transfers b (choose k a b) ≤ overlap k := by
  unfold Valid at hv
  unfold Allowed transfers choose left right overlap
  omega

theorem plus_monotone (hv : Valid k a b) (h : i ≤ j) :
    plus k a b i ≤ plus k a b j := by
  have hx : 0 ≤ a+b := by unfold Valid at hv; omega
  exact mul_le_mul_of_nonneg_left (show k-a-b+i ≤ k-a-b+j by omega) hx

theorem minus_antitone (hv : Valid k a b) (h : i ≤ j) :
    minus k a b j ≤ minus k a b i := by
  have hx : 0 ≤ k-a+b := by unfold Valid at hv; omega
  exact mul_le_mul_of_nonneg_left (show a-j ≤ a-i by omega) hx

theorem clip_plus (hk : 2 ≤ k) (hv : Valid k a b)
    (he : Allowed b e) (hc : e ≤ center k a b ∨ e = left k b) :
    plus k a b e ≤ budget k := by
  unfold Valid at hv
  unfold Allowed at he
  by_cases zero : e = 0
  · rw [zero,plus,show k-a-b+0 = k-(a+b) by ring]
    exact baseline_bound hk _
  unfold plus
  apply product_bound (by omega) (by omega)
  unfold center left overlap mid at *
  omega

theorem clip_minus (hk : 2 ≤ k) (hv : Valid k a b)
    (he : Allowed b e) (hc : center k a b ≤ e ∨ e = right k b) :
    minus k a b e ≤ budget k := by
  unfold Valid at hv
  unfold Allowed at he
  by_cases top : e = b
  · rw [top,minus,show a-b = k-(k-a+b) by ring]
    exact baseline_bound hk _
  unfold minus
  apply product_bound (by omega) (by omega)
  unfold center right overlap mid at *
  omega

/-- A single explicit coupling simultaneously meets all four
requirements. The construction involves no division by a residue. -/
theorem clipped (hk : 2 ≤ k) (hv : Valid k a b) :
    Allowed b (choose k a b) ∧ price k a b (choose k a b) ≤ budget k ∧
      transfers b (choose k a b) ≤ overlap k := by
  have bounds := clipping_range hv
  refine ⟨bounds.1,max_le ?_ ?_,bounds.2⟩
  · apply clip_plus hk hv bounds.1
    unfold choose
    omega
  · apply clip_minus hk hv bounds.1
    unfold Valid at hv
    unfold choose left right overlap
    omega

/-- When k differs from three one can take a=floor(k/2)
and b equal to the witness size minus a. -/
def first (k : ℤ) := if k = 3 then 2 else k/2

def second (k : ℤ) := witnessSize k - first k

theorem witness_valid (hk : 2 ≤ k) : Valid k (first k) (second k) := by
  unfold Valid second first witnessSize peakIndex mid
  split_ifs <;> omega

theorem witness_positive (hk : 2 ≤ k) : 0 < second k := by
  unfold second first witnessSize peakIndex mid
  split_ifs <;> omega

/-- At the witness residues the integer factors x and y
sum to 2i - 1, so at least one reaches i. Both multipliers are
at least the witness size. Width three reverses their order. -/
theorem witness_lower (hk : 2 ≤ k) (e : ℤ) :
    budget k ≤ price k (first k) (second k) e := by
  by_cases three : k = 3
  · subst k
    norm_num [budget,mid,price,plus,minus,first,second,witnessSize,peakIndex]
    omega
  have h1 : first k + second k = witnessSize k := by unfold second; ring
  have h2 : witnessSize k ≤ k-first k+second k := by
    unfold second first
    rw [if_neg three]
    omega
  have h3 : 0 ≤ witnessSize k := by
    have v := witness_valid hk
    unfold Valid at v
    omega
  have h4 : 0 ≤ peakIndex k := by unfold peakIndex mid; omega
  have sum : (k-first k-second k+e)+(first k-e) = 2*peakIndex k-1 := by
    unfold second first witnessSize
    rw [if_neg three]
    unfold mid
    omega
  rw [peak_product]
  by_cases enough : peakIndex k ≤ k-first k-second k+e
  · apply le_max_of_le_left
    rw [plus,h1]
    exact mul_le_mul_of_nonneg_left enough h3
  · apply le_max_of_le_right
    exact mul_le_mul h2 (show peakIndex k ≤ first k-e by omega) h4 (h3.trans h2)

theorem minimax_price (hk : 2 ≤ k) :
    (∀ a b, Valid k a b → ∃ e, Allowed b e ∧ price k a b e ≤ budget k ∧
      transfers b e ≤ overlap k) ∧
    (∃ a b, Valid k a b ∧ 0 < b ∧ ∀ e, Allowed b e → budget k ≤ price k a b e) := by
  exact ⟨fun _ _ hv => ⟨_,clipped hk hv⟩,
    ⟨_,_,witness_valid hk,witness_positive hk,fun e _ => witness_lower hk e⟩⟩

theorem transfer_lower (k e : ℤ) : overlap k ≤ transfers (k/2) e := by
  unfold overlap transfers
  omega

theorem minimax_transfers (hk : 2 ≤ k) :
    (∀ a b, Valid k a b → ∃ e, Allowed b e ∧ transfers b e ≤ overlap k) ∧
      (∃ a b, Valid k a b ∧ ∀ e, Allowed b e → overlap k ≤ transfers b e) := by
  refine ⟨fun _ _ hv => ⟨_,clipping_range hv⟩,k/2,k/2,?_,fun e _ => transfer_lower k e⟩
  unfold Valid
  omega

/-! ## Arbitrary integer lists and the parity comparison

The plus and minus lists have the same parity in every position.
We do not require the original lists to be binary, nonnegative,
bounded or physically realizable as count rows.
-/

abbrev ListZ (N : ℕ) := Fin N → ℤ

variable {N : ℕ} {x y z : ListZ N}

def mass (z : ListZ N) : ℤ := ∑ i, z i

def positive (c : ℤ) (z : ListZ N) : ℤ := ∑ i, max ((N:ℤ)*z i-c) 0

def oddCount (z : ListZ N) : ℤ := ∑ i, z i % 2

def plusCost (a b : ℤ) (x y : ListZ N) := positive (a+b) (x+y)

def minusCost (a b : ℤ) (x y : ListZ N) := positive (a-b) (x-y)

def score (a b : ℤ) (x y : ListZ N) := max (plusCost a b x y) (minusCost a b x y)

theorem mass_add (x y : ListZ N) : mass (x+y) = mass x + mass y := by
  simp only [mass,Pi.add_apply,sum_add_distrib]

theorem mass_sub (x y : ListZ N) : mass (x-y) = mass x - mass y := by
  simp only [mass,Pi.sub_apply,sum_sub_distrib]

theorem same_parity (x y : ListZ N) : oddCount (x+y) = oddCount (x-y) := by
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply]
  omega

theorem parity_total (z : ListZ N) : mass z - oddCount z = 2*∑ i, z i / 2 := by
  rw [mass,oddCount,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  omega

/-- Two support lines for the same hinge. Restricting to one
parity class permits a different intercept on that class. -/
theorem parity_bounds {c : ℤ} (hc : 0 ≤ c) (h : c ≤ k) (u : ℤ) :
    2*k*u - c*(u+u%2) ≤ 2*max (k*u-c) 0 ∧
    (k-c)*(u+u%2) ≤ 2*max (k*u-c) 0 := by
  rcases le_or_gt u 0 with nonpos | pos
  · have a : u + u%2 ≤ 0 := by omega
    have b : u - u%2 ≤ 0 := by omega
    have low := le_max_right (k*u-c) 0
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) a
    have h2 := mul_nonpos_of_nonneg_of_nonpos (hc.trans h) b
    constructor <;> linarith only [h1,h2,low]
  · have a : 2 ≤ u + u%2 := by omega
    have b : 0 ≤ u - u%2 := by omega
    have high := le_max_left (k*u-c) 0
    have h1 := mul_le_mul_of_nonneg_left a hc
    have h2 := mul_nonneg (hc.trans h) b
    constructor <;> linarith only [h1,h2,high]

theorem parity_price {c : ℤ} (hc : 0 ≤ c) (h : c ≤ N) (hz : mass z = c) :
    c*(2*N-c-oddCount z) ≤ 2*positive c z ∧
    (N-c)*(c+oddCount z) ≤ 2*positive c z := by
  have h1 := sum_le_sum (s := univ) fun i _ => (parity_bounds hc h (z i)).1
  have h2 := sum_le_sum (s := univ) fun i _ => (parity_bounds hc h (z i)).2
  unfold mass at hz
  unfold positive oddCount
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,hz,← mul_sum] at h1
  rw [← mul_sum,sum_add_distrib,hz,← mul_sum] at h2
  constructor <;> linarith only [h1,h2]

theorem integer_baseline {c : ℤ} (hc : 0 ≤ c) (h : c ≤ N) (hz : mass z = c) :
    c*(N-c) ≤ positive c z := by
  obtain ⟨h1,h2⟩ := parity_price hc h hz
  rcases le_total (oddCount z) c with le | ge
  · linarith only [h1,mul_le_mul_of_nonneg_left le hc]
  · linarith only [h2,mul_le_mul_of_nonneg_left ge (sub_nonneg.mpr h)]

def reducedOverlap (a b : ℤ) (x y : ListZ N) : ℤ :=
  max 0 (min b ((a+b-oddCount (x+y))/2))

/-- Clipping the common parity count gives an overlap whose two
prices are no larger than those of the arbitrary lists. -/
theorem parity_reduction (hv : Valid N a b) (hx : mass x = a) (hy : mass y = b) :
    let e := reducedOverlap a b x y
    Allowed b e ∧ plus N a b e ≤ plusCost a b x y ∧ minus N a b e ≤ minusCost a b x y := by
  let o := oddCount (x+y)
  let e := reducedOverlap a b x y
  have add : mass (x+y) = a+b := by rw [mass_add,hx,hy]
  have sub : mass (x-y) = a-b := by rw [mass_sub,hx,hy]
  have parity : a+b-o = 2*∑ i, (x+y) i / 2 := by rw [← parity_total,add]
  unfold Valid at hv
  have allowed : Allowed b e := by
    unfold Allowed e reducedOverlap
    omega
  have hp : 0 ≤ a+b := by omega
  have hm : 0 ≤ a-b := by omega
  have hl : a-b ≤ N := by omega
  refine ⟨allowed,?_,?_⟩
  · change plus N a b e ≤ plusCost a b x y
    rw [plus,plusCost]
    by_cases zero : e = 0
    · rw [zero,show (N:ℤ)-a-b+0 = N-(a+b) by ring]
      exact integer_baseline hp hv.2.2 add
    have lim : o ≤ a+b-2*e := by
      dsimp only [e,reducedOverlap] at zero ⊢
      unfold o at *
      omega
    have p : (a+b)*(2*N-(a+b)-o) ≤ 2*positive (a+b) (x+y) :=
      (parity_price hp hv.2.2 add).1
    linarith only [p,mul_le_mul_of_nonneg_left lim hp]
  · change minus N a b e ≤ minusCost a b x y
    rw [minus,minusCost]
    by_cases top : e = b
    · rw [top,show (N:ℤ)-a+b = N-(a-b) by ring,mul_comm]
      exact integer_baseline hm hl sub
    have lim : a+b-2*e ≤ o := by
      dsimp only [e,reducedOverlap] at top ⊢
      unfold o at *
      omega
    have p := (parity_price hm hl sub).2
    rw [← same_parity] at p
    unfold o at lim
    linarith only [p,mul_le_mul_of_nonneg_left lim (sub_nonneg.mpr hl)]

/-! ## A reproducible coupling

The first e slots take both high values. Continue with a-e slots
taking only the first high, then b-e taking only the second high.
All remaining slots take both low values. -/

def indicator (N : ℕ) (a : ℤ) (i : Fin N) : ℤ := if (i.val:ℤ) < a then 1 else 0

def fstRow (N : ℕ) (a : ℤ) : ListZ N := indicator N a

def sndRow (N : ℕ) (a b e : ℤ) : ListZ N := fun i =>
  indicator N e i + indicator N (a+b-e) i - indicator N a i

def bit (t : ℤ) := t = 0 ∨ t = 1

def Binary (x : ListZ N) := ∀ i, bit (x i)

def Table (N : ℕ) (a b e : ℤ) (x y : ListZ N) : Prop :=
  mass x = a ∧ mass y = b ∧ Binary x ∧ Binary y ∧ (∑ i, x i*y i) = e

theorem indicator_sum (ha : 0 ≤ a) (h : a ≤ N) : ∑ i, indicator N a i = a := by
  have filt : (range N).filter (fun j : ℕ => (j:ℤ) < a) = range a.toNat := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  change (∑ i : Fin N, if ((i.val:ℤ) < a) then (1:ℤ) else 0) = a
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if (j:ℤ)<a then (1:ℤ) else 0),
    ← sum_filter,filt,sum_const,card_range,nsmul_eq_mul,Int.toNat_of_nonneg ha,mul_one]

theorem constructed (hv : Valid N a b) (he : Allowed b e) :
    Table N a b e (fstRow N a) (sndRow N a b e) := by
  unfold Valid at hv
  unfold Allowed at he
  have first := indicator_sum (N := N) (a := a) (by omega) (by omega)
  have common := indicator_sum (N := N) (a := e) (by omega) (by omega)
  have active := indicator_sum (N := N) (a := a+b-e) (by omega) (by omega)
  refine ⟨first,?_,?_,?_,?_⟩
  · unfold mass sndRow
    rw [sum_sub_distrib,sum_add_distrib,common,active,first]
    ring
  · intro i
    unfold bit fstRow indicator
    split_ifs <;> omega
  · intro i
    unfold bit sndRow indicator
    split_ifs <;> omega
  · refine Eq.trans (sum_congr rfl ?_) common
    intro i _
    unfold fstRow sndRow indicator
    split_ifs <;> simp <;> omega

theorem bit_nonnegative {x : ℤ} (h : bit x) : 0 ≤ x := by unfold bit at h; omega

theorem bit_identity {x y : ℤ} (hx : bit x) (hy : bit y) (f : ℤ → ℤ → ℤ) :
    f x y = f 0 0 + x*(f 1 0-f 0 0) + y*(f 0 1-f 0 0) +
      x*y*(f 1 1-f 1 0-f 0 1+f 0 0) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> ring

/-- The masses and the overlap determine every sum of a sitewise
function on a binary coupling. -/
theorem table_sum (h : Table N a b e x y) (f : ℤ → ℤ → ℤ) :
    (∑ i, f (x i) (y i)) = e*f 1 1 + (a-e)*f 1 0 + (b-e)*f 0 1 +
      (N-a-b+e)*f 0 0 := by
  obtain ⟨hx,hy,h1,h2,both⟩ := h
  have one (i) := bit_identity (h1 i) (h2 i) f
  unfold mass at hx hy
  simp only [one,sum_add_distrib,← sum_mul,hx,hy,both,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem plus_exact (hv : Valid N a b) (h : Table N a b e x y) :
    plusCost a b x y = plus N a b e := by
  have eq := table_sum h (fun i j => max ((N:ℤ)*(i+j)-(a+b)) 0)
  unfold Valid at hv
  have h11 : 0 ≤ (N:ℤ)*(1+1)-(a+b) := by omega
  have h10 : 0 ≤ (N:ℤ)*(1+0)-(a+b) := by omega
  have h01 : 0 ≤ (N:ℤ)*(0+1)-(a+b) := by omega
  have h00 : (N:ℤ)*(0+0)-(a+b) ≤ 0 := by omega
  simp only [plusCost,positive,Pi.add_apply,eq,max_eq_left h11,max_eq_left h10,
    max_eq_left h01,max_eq_right h00,plus]
  ring

theorem minus_exact (hv : Valid N a b) (h : Table N a b e x y) :
    minusCost a b x y = minus N a b e := by
  have eq := table_sum h (fun i j => max ((N:ℤ)*(i-j)-(a-b)) 0)
  unfold Valid at hv
  have h11 : (N:ℤ)*(1-1)-(a-b) ≤ 0 := by omega
  have h10 : 0 ≤ (N:ℤ)*(1-0)-(a-b) := by omega
  have h01 : (N:ℤ)*(0-1)-(a-b) ≤ 0 := by omega
  have h00 : (N:ℤ)*(0-0)-(a-b) ≤ 0 := by omega
  simp only [minusCost,positive,Pi.sub_apply,eq,max_eq_right h11,max_eq_left h10,
    max_eq_right h01,max_eq_right h00,minus]
  ring

theorem score_exact (hv : Valid N a b) (h : Table N a b e x y) :
    score a b x y = price N a b e := by
  rw [score,plus_exact hv h,minus_exact hv h,price]

/-! ## From clipped prices to exact minimax statements -/

def E (k : ℤ) : ℝ := (budget k : ℝ) / (k:ℝ)

def excess (a b : ℤ) (x y : ListZ N) : ℝ :=
  (score a b x y : ℝ) / (N:ℝ)

theorem coupling_dominates (hv : Valid N a b) (hx : mass x = a) (hy : mass y = b) :
    ∃ x' y' : ListZ N, ∃ e : ℤ, Table N a b e x' y' ∧ Allowed b e ∧
      plusCost a b x' y' ≤ plusCost a b x y ∧ minusCost a b x' y' ≤ minusCost a b x y := by
  obtain ⟨allowed,le1,le2⟩ := parity_reduction hv hx hy
  have h := constructed hv allowed
  exact ⟨_,_,_,h,allowed,(plus_exact hv h).trans_le le1,(minus_exact hv h).trans_le le2⟩

/-- The upper and lower bounds have the same exact rational value.
The lower bound is against arbitrary signed integer lists. -/
theorem sharp_E (hk : 2 ≤ N) :
    (∀ a b, Valid N a b →
      ∃ x y : ListZ N, ∃ e, Table N a b e x y ∧ Allowed b e ∧
        transfers b e ≤ overlap N ∧ excess a b x y ≤ E N) ∧
    (∃ a b, Valid N a b ∧ 0 < b ∧ ∀ x y : ListZ N, mass x = a → mass y = b →
      E N ≤ excess a b x y) := by
  have hN : (2:ℤ) ≤ N := by exact_mod_cast hk
  have denom : 0 ≤ (N:ℝ) := by positivity
  constructor
  · intro a b hv
    obtain ⟨allowed,limit,transfer⟩ := clipped hN hv
    have tab := constructed hv allowed
    refine ⟨_,_,_,tab,allowed,transfer,?_⟩
    rw [excess,E,score_exact hv tab,Int.cast_natCast]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr limit) denom
  · have hv := witness_valid hN
    refine ⟨_,_,hv,witness_positive hN,?_⟩
    intro x y hx hy
    obtain ⟨_,p,m⟩ := parity_reduction hv hx hy
    have le := (witness_lower hN _).trans (max_le_max p m)
    rw [E,excess,Int.cast_natCast]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr le) denom

def sameLoss (x y : ListZ N) : ℤ := ∑ i, max (x i+y i-1) 0

def oppositeLoss (x y : ListZ N) : ℤ := ∑ i, max (x i-y i) 0

/-- On all integer rows, the same
and opposite losses together dominate the first inventory. -/
theorem loss_sum (x y : ListZ N) : mass x ≤ sameLoss x y + oppositeLoss x y := by
  rw [mass,sameLoss,oppositeLoss,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  omega

theorem loss_lower (hx : mass x = (N:ℤ)/2) :
    overlap N ≤ max (sameLoss x y) (oppositeLoss x y) := by
  have h := loss_sum x y
  unfold overlap
  omega

theorem loss_binary (h : Table N a b e x y) :
    sameLoss x y = e ∧ oppositeLoss x y = a-e := by
  have h1 := table_sum h (fun x y => max (x+y-1) 0)
  have h2 := table_sum h (fun x y => max (x-y) 0)
  norm_num at h1 h2
  exact ⟨h1,h2⟩

/-- The second constant is sharp already for equal inventories of
floor(k/2). Their chosen table also satisfies the first bound. -/
theorem sharp_Z (hk : 2 ≤ N) :
    let a := (N:ℤ)/2
    (∃ x y : ListZ N, ∃ e, Table N a a e x y ∧
      max (sameLoss x y) (oppositeLoss x y) = overlap N ∧ excess a a x y ≤ E N) ∧
    (∀ x y : ListZ N, mass x = a → overlap N ≤ max (sameLoss x y) (oppositeLoss x y)) := by
  intro a
  have valid : Valid N a a := by unfold Valid a; omega
  obtain ⟨x,y,e,table,_,trans,cost⟩ := (sharp_E hk).1 a a valid
  obtain ⟨plus,minus⟩ := loss_binary table
  have low := loss_lower (y := y) table.1
  refine ⟨⟨x,y,e,table,le_antisymm ?_ low,cost⟩,fun _ _ eq => loss_lower eq⟩
  rw [plus,minus]
  exact trans

/-! ## All affine hinges, simultaneously

A hinge is the positive part of an affine function of one integer.
On the sum list each overlap produces one extra two and one extra
zero in place of two ones. On the difference list each unmatched
second high produces one minus one and one extra one in place of
two zeros. These are the only losses against optimal integer data.
-/

def hinge (t g : ℝ) (n : ℤ) := max (t + g * n) 0

def cost (t g : ℝ) (z : ListZ N) := ∑ i, hinge t g (z i)

def chord (N : ℕ) (c : ℤ) (t g : ℝ) :=
  ((N:ℝ)-c)*hinge t g 0 + c*hinge t g 1

def bend (t g : ℝ) (j : ℤ) :=
  hinge t g (j+1) - 2*hinge t g j + hinge t g (j-1)

theorem max_step (s d : ℝ) :
    min d 0 ≤ max (s+d) 0 - max s 0 ∧ max (s+d) 0 - max s 0 ≤ max d 0 := by
  constructor
  · rw [le_sub_iff_add_le]
    rcases le_total s 0 with h | h
    · rw [max_eq_right h,add_zero]
      exact (min_le_right _ _).trans (le_max_right _ _)
    · rw [max_eq_left h,add_comm]
      exact (add_le_add le_rfl (min_le_left _ _)).trans (le_max_left _ _)
  · rw [sub_le_iff_le_add,add_comm]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem bend_bounds (t g : ℝ) (j : ℤ) : 0 ≤ bend t g j ∧ bend t g j ≤ |g| := by
  have lo := le_max_left (t+g*(j:ℝ)-g) 0
  have hi := le_max_left (t+g*(j:ℝ)+g) 0
  have l0 := le_max_right (t+g*(j:ℝ)-g) 0
  have h0 := le_max_right (t+g*(j:ℝ)+g) 0
  have upper := (max_step (t+g*j) g).2
  have lower := (max_step (t+g*j-g) g).1
  rw [sub_add_cancel] at lower
  have eq : max g 0 - min g 0 = |g| := by
    rcases le_total g 0 with h | h
    · rw [max_eq_right h,min_eq_left h,zero_sub,abs_of_nonpos h]
    · rw [max_eq_left h,min_eq_right h,sub_zero,abs_of_nonneg h]
  unfold bend hinge
  rw [Int.cast_add,Int.cast_sub,Int.cast_one,mul_add,mul_sub,mul_one,
    ← add_assoc,← add_sub_assoc]
  constructor
  · rcases le_total (t+g*(j:ℝ)) 0 with h | h
    · rw [max_eq_right h]; linarith only [h0,l0]
    · rw [max_eq_left h]; linarith only [lo,hi]
  · linarith only [upper,lower,eq]

/-- Integer support through the adjacent arguments zero and one. -/
theorem hinge_lower (t g : ℝ) (n : ℤ) :
    hinge t g 0 + (n:ℝ) * (hinge t g 1 - hinge t g 0) ≤ hinge t g n := by
  simp only [hinge,Int.cast_zero,Int.cast_one,mul_zero,add_zero,mul_one]
  have g0 := le_max_right (t+g*n) 0
  have gt := le_max_left (t+g*n) 0
  rcases show n ≤ 0 ∨ 1 ≤ n by omega with l | r
  · have nl : (n:ℝ) ≤ 0 := by exact_mod_cast l
    rcases le_total t 0 with h | h
    · rw [max_eq_right h]
      linarith only [g0,mul_nonpos_of_nonpos_of_nonneg nl (le_max_right (t+g) 0)]
    · rw [max_eq_left h]
      linarith only [gt,mul_le_mul_of_nonpos_left (le_max_left (t+g) 0) nl]
  · have nr : 1 ≤ (n:ℝ) := by exact_mod_cast r
    rcases le_total (t+g) 0 with h | h
    · rw [max_eq_right h]
      linarith only [g0,mul_nonneg (sub_nonneg.mpr nr) (le_max_right t 0)]
    · rw [max_eq_left h]
      linarith only [gt,mul_le_mul_of_nonneg_left (le_max_left t 0) (sub_nonneg.mpr nr)]

theorem chord_lower (hz : mass z = a) (t g : ℝ) : chord N a t g ≤ cost t g z := by
  have h := sum_le_sum (s := univ) fun i _ => hinge_lower t g (z i)
  unfold mass at hz
  unfold cost chord
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,
    ← Int.cast_sum,hz] at h
  linarith only [h]

theorem chord_attained (hz : mass z = a) (binary : Binary z) (t g : ℝ) :
    cost t g z = chord N a t g := by
  have one (i) : hinge t g (z i) =
      hinge t g 0 + ((z i):ℝ) * (hinge t g 1 - hinge t g 0) := by
    rcases binary i with h | h <;> rw [h] <;> simp
  unfold mass at hz
  unfold cost chord
  rw [sum_congr rfl fun i _ => one i,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← sum_mul,← Int.cast_sum,hz]
  ring

theorem table_real (h : Table N a b e x y) (f : ℤ → ℤ → ℝ) :
    (∑ i, f (x i) (y i)) = e*f 1 1 + ((a:ℝ)-e)*f 1 0 + ((b:ℝ)-e)*f 0 1 +
      ((N:ℝ)-a-b+e)*f 0 0 := by
  obtain ⟨hx,hy,h1,h2,both⟩ := h
  have one (i) : f (x i) (y i) =
      f 0 0 + (x i:ℝ)*(f 1 0-f 0 0) + (y i:ℝ)*(f 0 1-f 0 0) +
        ((x i*y i:ℤ):ℝ)*(f 1 1-f 1 0-f 0 1+f 0 0) := by
    rcases h1 i with u | u <;> rcases h2 i with v | v <;> rw [u,v] <;> push_cast <;> ring
  unfold mass at hx hy
  simp only [one,sum_add_distrib,← sum_mul,← Int.cast_sum,hx,hy,both,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem plus_hinge_identity (table : Table N a b e x y) (t g : ℝ) :
    cost t g (x+y) = chord N (a+b) t g + e*bend t g 1 := by
  have eq := table_real table (fun i j => hinge t g (i+j))
  simp only [cost,Pi.add_apply,eq,chord,bend,Int.cast_add,zero_add,add_zero,sub_self]
  ring

theorem minus_hinge_identity (table : Table N a b e x y) (t g : ℝ) :
    cost t g (x-y) = chord N (a-b) t g + ((b:ℝ)-e)*bend t g 0 := by
  have eq := table_real table (fun i j => hinge t g (i-j))
  simp only [cost,Pi.sub_apply,eq,chord,bend,Int.cast_sub,zero_add,sub_zero,sub_self]
  ring

theorem hinge_regret (table : Table N a b e x y) (allowed : Allowed b e)
    (limit : transfers b e ≤ overlap N) (t g : ℝ) :
    (∀ z : ListZ N, mass z = a+b → cost t g (x+y) ≤ cost t g z + overlap N*|g|) ∧
    (∀ z : ListZ N, mass z = a-b → cost t g (x-y) ≤ cost t g z + overlap N*|g|) := by
  have le1 : (e:ℝ) ≤ overlap N := Int.cast_le.mpr ((le_max_left _ _).trans limit)
  have le2 : (b:ℝ) - e ≤ overlap N := by
    rw [← Int.cast_sub]
    exact Int.cast_le.mpr ((le_max_right _ _).trans limit)
  have nn : (0:ℝ) ≤ overlap N := (Int.cast_nonneg.mpr allowed.1).trans le1
  constructor
  · intro z hz
    rw [plus_hinge_identity table]
    exact add_le_add (chord_lower hz _ _)
      (mul_le_mul le1 (bend_bounds t g 1).2 (bend_bounds t g 1).1 nn)
  · intro z hz
    rw [minus_hinge_identity table]
    exact add_le_add (chord_lower hz _ _)
      (mul_le_mul le2 (bend_bounds t g 0).2 (bend_bounds t g 0).1 nn)

theorem simultaneous (hk : 2 ≤ N) (hv : Valid N a b) :
    ∃ x y : ListZ N, ∃ e, Table N a b e x y ∧ excess a b x y ≤ E N ∧
    ∀ t g : ℝ,
      (∀ z : ListZ N, mass z = a+b → cost t g (x+y) ≤ cost t g z + overlap N*|g|) ∧
      (∀ z : ListZ N, mass z = a-b → cost t g (x-y) ≤ cost t g z + overlap N*|g|) := by
  obtain ⟨x,y,e,table,allowed,limit,upper⟩ := (sharp_E hk).1 a b hv
  exact ⟨x,y,e,table,upper,hinge_regret table allowed limit⟩

/-! ## Removing the residue convention

The same assignment works for positive sums and every hinge on
both the sum and the difference. The properties survive all
integer translations and simultaneous reflection. -/

def Good (z : ListZ N) : Prop :=
  positive (mass z) z ≤ budget N ∧
  ∀ t g : ℝ, ∀ w : ListZ N, mass w = mass z →
    cost t g z ≤ cost t g w + overlap N*|g|

def Both (x y : ListZ N) := Good (x+y) ∧ Good (x-y)

def shift (a : ℤ) (z : ListZ N) : ListZ N := fun i => z i + a

def complement (z : ListZ N) : ListZ N := shift 1 (-z)

theorem shift_total (a : ℤ) (z : ListZ N) : mass (shift a z) = mass z + N*a := by
  simp only [mass,shift,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem negative_total (z : ListZ N) : mass (-z) = -mass z := by simp [mass]

theorem complement_total (z : ListZ N) : mass (complement z) = N - mass z := by
  rw [complement,shift_total,negative_total,mul_one]
  ring

theorem shifted_positive (a : ℤ) (z : ListZ N) :
    positive (mass (shift a z)) (shift a z) = positive (mass z) z := by
  rw [shift_total]
  apply sum_congr rfl
  intro i _
  rw [shift]
  congr 1
  ring

theorem negated_positive (z : ListZ N) :
    positive (mass (-z)) (-z) = positive (mass z) z := by
  have one (i) : max ((N:ℤ)*(-z) i - mass (-z)) 0 =
      max ((N:ℤ)*z i - mass z) 0 - ((N:ℤ)*z i - mass z) := by
    rw [negative_total,Pi.neg_apply,mul_neg]
    omega
  have zero : (∑ i, ((N:ℤ)*z i - mass z)) = 0 := by
    rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sub_self _
  rw [positive,sum_congr rfl (fun i _ => one i),sum_sub_distrib,zero,sub_zero]
  rfl

theorem shift_cost (a : ℤ) (z : ListZ N) (t g : ℝ) :
    cost t g (shift a z) = cost (t+g*a) g z := by
  apply sum_congr rfl
  intro i _
  rw [hinge,hinge,shift,Int.cast_add]
  congr 1
  ring

theorem negative_cost (z : ListZ N) (t g : ℝ) : cost t g (-z) = cost t (-g) z := by
  simp [cost,hinge]

theorem good_shift (h : Good z) (a : ℤ) : Good (shift a z) := by
  refine ⟨by rw [shifted_positive]; exact h.1,?_⟩
  intro t g w hw
  have eq : shift a (shift (-a) w) = w := by funext i; simp [shift]
  have sums : mass (shift (-a) w) = mass z := by
    rw [shift_total,hw,shift_total]
    ring
  have le := h.2 (t+g*a) g _ sums
  rwa [← shift_cost,← shift_cost,eq] at le

theorem good_negative (h : Good z) : Good (-z) := by
  refine ⟨by rw [negated_positive]; exact h.1,?_⟩
  intro t g w hw
  have sums : mass (-w) = mass z := by rw [negative_total,hw,negative_total,neg_neg]
  have le := h.2 t (-g) _ sums
  rwa [← negative_cost,← negative_cost,neg_neg,abs_neg] at le

theorem both_shift (h : Both x y) (a b : ℤ) : Both (shift a x) (shift b y) := by
  have eq1 : shift a x + shift b y = shift (a+b) (x+y) := by
    funext i
    simp only [shift,Pi.add_apply]
    ring
  have eq2 : shift a x - shift b y = shift (a-b) (x-y) := by
    funext i
    simp only [shift,Pi.sub_apply]
    ring
  rw [Both,eq1,eq2]
  exact ⟨good_shift h.1 _,good_shift h.2 _⟩

theorem both_swap (h : Both x y) : Both y x := by
  rw [Both,add_comm,← neg_sub x y]
  exact ⟨h.1,good_negative h.2⟩

theorem both_complement (h : Both x y) : Both (complement x) (complement y) := by
  have hx : -x + -y = -(x+y) := by funext i; simp [neg_add,add_comm]
  have hy : -x - -y = -(x-y) := by funext i; simp [neg_sub,sub_eq_add_neg,add_comm]
  apply both_shift
  rw [Both,hx,hy]
  exact ⟨good_negative h.1,good_negative h.2⟩

theorem good_canonical (hk : 2 ≤ N) (h : Valid N a b) :
    ∃ x y : ListZ N, mass x = a ∧ mass y = b ∧ Binary x ∧ Binary y ∧ Both x y := by
  have hN : (2:ℤ) ≤ N := by exact_mod_cast hk
  obtain ⟨ok,price,limit⟩ := clipped hN h
  have table := constructed h ok
  refine ⟨_,_,table.1,table.2.1,table.2.2.1,table.2.2.2.1,?_,?_⟩
  · unfold Good
    rw [mass_add,table.1,table.2.1]
    exact ⟨(plus_exact h table).trans_le ((le_max_left _ _).trans price),
      fun t g => (hinge_regret table ok limit t g).1⟩
  · unfold Good
    rw [mass_sub,table.1,table.2.1]
    exact ⟨(minus_exact h table).trans_le ((le_max_right _ _).trans price),
      fun t g => (hinge_regret table ok limit t g).2⟩

theorem binary_complement (h : Binary z) : Binary (complement z) := by
  intro i
  rcases h i with hi | hi <;> simp [complement,shift,hi,bit]

theorem good_half (hk : 2 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ N) :
    ∃ x y : ListZ N, mass x = a ∧ mass y = b ∧ Binary x ∧ Binary y ∧ Both x y := by
  rcases le_total b a with le | le
  · exact good_canonical hk ⟨hb,le,hs⟩
  obtain ⟨x,y,hx,hy,bx,by',good⟩ := good_canonical hk
    (show Valid N b a from ⟨ha,le,by omega⟩)
  exact ⟨y,x,hy,hx,by',bx,both_swap good⟩

theorem good_residues (hk : 2 ≤ N) (ha : 0 ≤ a) (ha' : a ≤ N)
    (hb : 0 ≤ b) (hb' : b ≤ N) :
    ∃ x y : ListZ N, mass x = a ∧ mass y = b ∧ Binary x ∧ Binary y ∧ Both x y := by
  by_cases hs : a+b ≤ N
  · exact good_half hk ha hb hs
  obtain ⟨x,y,hx,hy,bx,by',good⟩ := good_half hk (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
    (by omega)
  exact ⟨complement x,complement y,by rw [complement_total,hx]; ring,
    by rw [complement_total,hy]; ring,
    binary_complement bx,binary_complement by',both_complement good⟩

/-! ## Returning to physical count tables

The leading site is used only for the unassigned places.
It suffices here to assume q at least two. -/

def Rounded (a : ℤ) (x : ListZ N) : Prop :=
  mass x = a ∧ ∀ i, 0 ≤ x i ∧ |(N:ℤ)*x i-a| < N

def Fills (q a b c : ℤ) (x y z : ListZ N) : Prop :=
  mass x = a ∧ mass y = b ∧ mass z = c ∧
    ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i+y i+z i=q

def remainder (q : ℤ) (x y : ListZ N) : ListZ N := fun i => q - x i - y i

theorem rounded_shift (hp : (0:ℤ) < N) (ha : 0 ≤ a)
    (hm : mass z = a % N) (hz : Binary z) : Rounded a (shift (a/N) z) := by
  have parts := Int.ediv_add_emod a N
  have rem := Int.emod_lt_of_pos a hp
  have nn := Int.emod_nonneg a hp.ne'
  have div := Int.ediv_nonneg ha hp.le
  constructor
  · rw [shift_total,hm,add_comm]
    exact parts
  intro i
  have low : z i ≤ a % N := by
    rw [← hm]
    exact single_le_sum (f := z) (fun j _ => bit_nonnegative (hz j)) (mem_univ i)
  rw [shift,mul_add,abs_lt]
  rcases hz i with h | h <;> rw [h] at low ⊢ <;> simp only [mul_zero,mul_one] <;> omega

theorem universal_lists (hk : 2 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x y : ListZ N, Rounded a x ∧ Rounded b y ∧ Both x y := by
  have hn : (0:ℤ) < N := by omega
  obtain ⟨x,y,hx,hy,bx,by',ok⟩ := good_residues hk
    (Int.emod_nonneg a hn.ne') (Int.emod_lt_of_pos a hn).le
    (Int.emod_nonneg b hn.ne') (Int.emod_lt_of_pos b hn).le
  exact ⟨_,_,rounded_shift hn ha hx bx,rounded_shift hn hb hy by',both_shift ok _ _⟩

theorem filler_sum (q : ℤ) (x y : ListZ N) :
    mass (remainder q x y) = N*q - mass x - mass y := by
  simp only [remainder,mass,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem physical_table {q c : ℤ} (hk : 2 ≤ N) (hq : 2 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (total : a+b+c=N*q)
    (large : a ≤ c) (large' : b ≤ c) :
    ∃ x y z : ListZ N, Fills q a b c x y z ∧ Rounded a x ∧ Rounded b y ∧ Both x y ∧
      ∀ i, |(N:ℤ)*z i-c| < 2*(N:ℤ) := by
  obtain ⟨x,y,hx,hy,good⟩ := universal_lists hk ha hb
  have nn : (0:ℤ) ≤ N := by omega
  refine ⟨x,y,remainder q x y,⟨hx.1,hy.1,?_,?_⟩,hx,hy,good,?_⟩
  · rw [filler_sum,hx.1,hy.1]
    omega
  · intro i
    have h2 := (abs_lt.mp (hx.2 i).2).2
    have h3 := (abs_lt.mp (hy.2 i).2).2
    refine ⟨(hx.2 i).1,(hy.2 i).1,?_,by unfold remainder; ring⟩
    by_contra! neg
    by_cases room : c < N
    · have low (t : ℤ) (h : (N:ℤ)*t < N+(N:ℤ)) : t ≤ 1 := by
        by_contra! bad
        have more := mul_le_mul_of_nonneg_left (show 2 ≤ t by omega) nn
        omega
      have u := low (x i) (by omega)
      have v := low (y i) (by omega)
      unfold remainder at neg
      omega
    have ne : remainder q x y i ≤ -1 := by omega
    have upper := mul_le_mul_of_nonneg_left ne nn
    rw [remainder,mul_sub,mul_sub] at upper
    omega
  · intro i
    have h2 := abs_lt.mp (hx.2 i).2
    have h3 := abs_lt.mp (hy.2 i).2
    rw [remainder,mul_sub,mul_sub,abs_lt]
    omega

/-! ## Two simultaneous signed tests for the first lower bound

The coefficients A and B are the magnitudes of two log slopes.
This purely algebraic argument needs no bound on the counts in
a single slot. The continuous endpoint comparison is separate.
-/

abbrev Vector (N : ℕ) := Fin N → ℝ

def gain (u : Vector N) : ℝ := ∑ i, max (u i) 0

def dev (a : ℤ) (x : ListZ N) : Vector N := fun i => (x i:ℝ) - (a:ℝ)/N

def signed (A B : ℝ) (u v : Vector N) : Vector N := fun i => A*u i + B*v i

section Signals

variable {A B : ℝ} {u v : Vector N}

theorem dev_zero (hk : 0 < N) (hx : mass x = a) : ∑ i, dev a x i = 0 := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  unfold mass at hx
  simp only [dev,sum_sub_distrib,← Int.cast_sum,hx,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_div_cancel₀ _ hn,sub_self]

theorem dev_add (a b : ℤ) (x y : ListZ N) : dev (a+b) (x+y) = dev a x + dev b y := by
  funext i
  simp only [dev,Pi.add_apply,Int.cast_add,add_div]
  ring

theorem dev_sub (a b : ℤ) (x y : ListZ N) : dev (a-b) (x-y) = dev a x - dev b y := by
  funext i
  simp only [dev,Pi.sub_apply,Int.cast_sub,sub_div]
  ring

theorem dev_gain (hk : 0 < N) (a : ℤ) (x : ListZ N) :
    gain (dev a x) = (positive a x : ℝ)/(N:ℝ) := by
  have hp : 0 < (N:ℝ) := by positivity
  rw [gain,eq_div_iff hp.ne',sum_mul,positive,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [max_mul_of_nonneg _ _ hp.le,dev,sub_mul,div_mul_cancel₀ _ hp.ne',zero_mul,
    Int.cast_max,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_zero,mul_comm]

theorem gain_excess (hk : 0 < N) (a b : ℤ) (x y : ListZ N) :
    excess a b x y =
      max (gain (dev a x + dev b y)) (gain (dev a x - dev b y)) := by
  rw [← dev_add,← dev_sub,dev_gain hk,dev_gain hk,excess,score,plusCost,minusCost,
    Int.cast_max]
  exact (max_div_div_right (show (0:ℝ) ≤ N by positivity) _ _).symm

theorem gain_negative (h : ∑ i, u i = 0) : gain (-u) = gain u := by
  have one (i) : max ((-u) i) 0 = max (u i) 0 - u i := by
    rw [Pi.neg_apply]
    rcases le_total (u i) 0 with lo | hi
    · rw [max_eq_right lo,max_eq_left (neg_nonneg.mpr lo),zero_sub]
    · rw [max_eq_left hi,max_eq_right (neg_nonpos.mpr hi),sub_self]
  rw [gain,sum_congr rfl fun i _ => one i,sum_sub_distrib,h,sub_zero]
  rfl

theorem signed_zero (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) (A B : ℝ) :
    ∑ i, signed A B u v i = 0 := by
  simp only [signed,sum_add_distrib,← mul_sum,hu,hv,mul_zero,zero_add]

theorem signed_row (hb : 0 ≤ B) (hab : B ≤ A) (x y : ℝ) :
    (2*A)*(B*max (x+y) 0) ≤
    (A+B)*max (A*x+B*y) 0 + (A-B)*max (-(A*x-B*y)) 0 := by
  have hp := hb.trans hab
  have h1 := add_nonneg hp hb
  have h2 := sub_nonneg.mpr hab
  rcases le_total (x+y) 0 with lo | hi
  · rw [max_eq_right lo,mul_zero,mul_zero]
    exact add_nonneg (mul_nonneg h1 (le_max_right _ _)) (mul_nonneg h2 (le_max_right _ _))
  · rw [max_eq_left hi]
    linarith only [mul_le_mul_of_nonneg_left (le_max_left (A*x+B*y) 0) h1,
      mul_le_mul_of_nonneg_left (le_max_left (-(A*x-B*y)) 0) h2]

theorem signed_plus (ha : 0 < A) (hb : 0 ≤ B) (hab : B ≤ A)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    B * gain (u+v) ≤ max (gain (signed A B u v)) (gain (signed A B u (-v))) := by
  let p := signed A B u v
  let m := signed A B u (-v)
  have one (i) : (2*A)*(B*max ((u+v) i) 0) ≤
      (A+B)*max (p i) 0 + (A-B)*max ((-m) i) 0 := by
    simpa only [p,m,signed,Pi.add_apply,Pi.neg_apply,mul_neg,sub_eq_add_neg]
      using signed_row hb hab (u i) (v i)
  have sum := sum_le_sum (s := univ) fun i _ => one i
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at sum
  change (2*A)*(B*gain (u+v)) ≤ (A+B)*gain p + (A-B)*gain (-m) at sum
  have hz : (∑ i, m i) = 0 := signed_zero hu (by simp [hv]) _ _
  rw [gain_negative hz] at sum
  apply (mul_le_mul_left (show 0 < 2*A by positivity)).mp
  change (2*A)*(B*gain (u+v)) ≤ (2*A) * max (gain p) (gain m)
  have le1 := mul_le_mul_of_nonneg_left (le_max_left (gain p) (gain m)) (add_nonneg ha.le hb)
  have le2 := mul_le_mul_of_nonneg_left (le_max_right (gain p) (gain m)) (sub_nonneg.mpr hab)
  linarith only [sum,le1,le2]

theorem two_signs (ha : 0 < A) (hb : 0 ≤ B) (hab : B ≤ A)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    B * max (gain (u+v)) (gain (u-v)) ≤
      max (gain (signed A B u v)) (gain (signed A B u (-v))) := by
  have plus := signed_plus ha hb hab hu hv
  have minus := signed_plus ha hb hab hu (v := -v) (by simp [hv])
  rw [neg_neg,max_comm,← sub_eq_add_neg] at minus
  rw [mul_max_of_nonneg _ _ hb]
  exact max_le plus minus

/-- The same two configurations work against every assignment
on the explicit inventory attaining E. -/
theorem force_E (hk : 2 ≤ N) (ha : 0 < A) (hb : 0 ≤ B) (hab : B ≤ A)
    (hx : mass x = first N) (hy : mass y = second N) :
    B * E N ≤ max
      (gain (signed A B (dev (first N) x) (dev (second N) y)))
      (gain (signed A B (dev (first N) x) (-dev (second N) y))) := by
  have pos : 0 < N := by omega
  have hk' : (2:ℤ) ≤ N := by exact_mod_cast hk
  obtain ⟨_,p,m⟩ := parity_reduction (witness_valid hk') hx hy
  have low : E N ≤ excess (first N) (second N) x y := by
    rw [E,excess,Int.cast_natCast]
    exact div_le_div_of_nonneg_right
      (Int.cast_le.mpr ((witness_lower hk' _).trans (max_le_max p m))) (by positivity)
  rw [gain_excess pos] at low
  exact (mul_le_mul_of_nonneg_left low hb).trans
    (two_signs ha hb hab (dev_zero pos hx) (dev_zero pos hy))

end Signals

/-! ## The second pair of signed tests -/

def sameTest (C : ℝ) (x y : ListZ N) :=
  ∑ i, max (C * ((x i:ℝ) + y i - 1) - y i) 0

def oppositeTest (C : ℝ) (x y : ListZ N) :=
  ∑ i, max (C * ((x i:ℝ) - y i)) 0

theorem same_test_bound {C : ℝ} (hc : 0 ≤ C) (nonnegative : ∀ i, 0 ≤ y i) :
    C * sameLoss x y - (mass y:ℝ) ≤ sameTest C x y := by
  rw [sameLoss,mass,Int.cast_sum,Int.cast_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [Int.cast_max,Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_zero,
    mul_max_of_nonneg _ _ hc,mul_zero]
  rcases le_total (C*((x i:ℝ)+y i-1)) 0 with neg | pos
  · rw [max_eq_right neg]
    exact (sub_nonpos.mpr (Int.cast_nonneg.mpr (nonnegative i))).trans (le_max_right _ _)
  · rw [max_eq_left pos]
    exact le_max_left _ _

theorem opposite_test_eq {C : ℝ} (hc : 0 ≤ C) (x y : ListZ N) :
    oppositeTest C x y = C * oppositeLoss x y := by
  rw [oppositeLoss,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_max,Int.cast_sub,Int.cast_zero,mul_max_of_nonneg _ _ hc,mul_zero]

theorem force_Z {C : ℝ} (hc : 0 ≤ C)
    (hx : mass x = (N:ℤ)/2) (hy : mass y = (N:ℤ)/2) (nonnegative : ∀ i, 0 ≤ y i) :
    C * overlap N - (((N:ℤ)/2:ℤ):ℝ) ≤ max (sameTest C x y) (oppositeTest C x y) := by
  have h1 := same_test_bound (x := x) hc nonnegative
  have h2 := opposite_test_eq hc x y
  have h3 := (Int.cast_le (R := ℝ)).mpr (loss_lower (y := y) hx)
  rw [Int.cast_max] at h3
  have h4 : (0:ℝ) ≤ mass y := Int.cast_nonneg.mpr
    (sum_nonneg (fun i _ => nonnegative i))
  rw [hy] at h1 h4
  rcases le_total (sameLoss x y : ℝ) (oppositeLoss x y : ℝ) with le | ge
  · rw [max_eq_right le] at h3
    apply le_max_of_le_right
    rw [h2]
    exact (sub_le_self _ h4).trans (mul_le_mul_of_nonneg_left h3 hc)
  · rw [max_eq_left ge] at h3
    exact (sub_le_sub (mul_le_mul_of_nonneg_left h3 hc) le_rfl).trans
      (h1.trans (le_max_left _ _))

/-- If two tests force the target on every possible output, at
least one forces it with probability at least one half. The finite
weights can be arbitrary, including zero. -/
theorem half_barrier {ι : Type} [Fintype ι] (p A B : ι → ℝ) (target : ℝ)
    (nonnegative : ∀ i, 0 ≤ p i) (normalized : ∑ i, p i = 1)
    (forced : ∀ i, target ≤ max (A i) (B i)) :
    (1:ℝ) ≤ 2 * max (∑ i, if target ≤ A i then p i else 0)
      (∑ i, if target ≤ B i then p i else 0) := by
  have one (i) : p i ≤ (if target ≤ A i then p i else 0) +
      (if target ≤ B i then p i else 0) := by
    have h := le_max_iff.mp (forced i)
    by_cases ha : target ≤ A i
    · rw [if_pos ha]
      apply le_add_of_nonneg_right
      split_ifs
      · exact nonnegative i
      · exact le_refl _
    · rw [if_neg ha,if_pos (h.resolve_left ha),zero_add]
  have both := sum_le_sum (s := univ) fun i _ => one i
  rw [normalized,sum_add_distrib] at both
  exact both.trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))

/-! ## Perturbing a hinge by a secondary coefficient

Both compared lists have the same secondary inventory b. Therefore
the secondary perturbation is centered in each list separately.
The penalty below is 2 b times the absolute coefficient.
-/

def perturbed (t g l : ℝ) (b : ℤ) (x y : ListZ N) : ℝ :=
  ∑ i, max (t + g*x i + l*dev b y i) 0

theorem gain_nonnegative (u : Vector N) : 0 ≤ gain u :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem gain_scale {A : ℝ} (ha : 0 ≤ A) (u : Vector N) :
    gain (fun i => A * u i) = A * gain u := by
  simp only [gain,mul_sum,mul_max_of_nonneg _ _ ha,mul_zero]

theorem centered_scale (A : ℝ) (u : Vector N) (hu : ∑ i, u i = 0) :
    gain (fun i => A * u i) = |A| * gain u := by
  rcases le_total 0 A with pos | neg
  · rw [abs_of_nonneg pos,gain_scale pos]
  · rw [abs_of_nonpos neg,← gain_negative hu,← gain_scale (neg_nonneg.mpr neg)]
    simp only [Pi.neg_apply,neg_mul_neg]

theorem gain_inventory (hy : mass y = b) (hn : ∀ i, 0 ≤ y i) :
    gain (dev b y) ≤ (b:ℝ) := by
  have b0 : 0 ≤ b := by rw [← hy]; exact sum_nonneg fun _ _ => hn _
  have h (i) : max (dev b y i) 0 ≤ (y i:ℝ) := max_le
    (sub_le_self _ (by positivity : 0 ≤ (b:ℝ)/N)) (Int.cast_nonneg.mpr (hn i))
  have le := sum_le_sum (s := univ) fun i _ => h i
  unfold mass at hy
  rw [← Int.cast_sum,hy] at le
  exact le

theorem perturb_bounds (hk : 0 < N) (hy : mass y = b) (hn : ∀ i, 0 ≤ y i)
    (x : ListZ N) (t g l : ℝ) :
    perturbed t g l b x y ≤ cost t g x + |l| * b ∧
      cost t g x ≤ perturbed t g l b x y + |l| * b := by
  have raw (a : ℝ) : (∑ i, max (a * dev b y i) 0) ≤ |a| * b := by
    change gain (fun i => a * dev b y i) ≤ _
    rw [centered_scale _ _ (dev_zero hk hy)]
    exact mul_le_mul_of_nonneg_left (gain_inventory hy hn) (abs_nonneg _)
  have one (i) := max_step (t + g*x i) (l*dev b y i)
  constructor
  · apply sub_le_iff_le_add'.mp
    rw [perturbed,cost,← sum_sub_distrib]
    exact (sum_le_sum fun i _ => (one i).2).trans (raw l)
  · apply sub_le_iff_le_add'.mp
    rw [perturbed,cost,← sum_sub_distrib]
    have bound := raw (-l)
    rw [abs_neg] at bound
    refine (sum_le_sum ?_).trans bound
    intro i _
    rw [neg_mul,hinge]
    have h := (one i).1
    rcases le_total (l*dev b y i) 0 with neg | pos
    · rw [min_eq_left neg] at h
      rw [max_eq_left (neg_nonneg.mpr neg)]
      linarith only [h]
    · rw [min_eq_right pos] at h
      rw [max_eq_right (neg_nonpos.mpr pos)]
      linarith only [h]

theorem perturbed_regret {w : ListZ N} (hk : 0 < N) (good : Good x)
    (same : mass z = mass x) (hy : mass y = b) (hw : mass w = b)
    (ny : ∀ i, 0 ≤ y i) (nw : ∀ i, 0 ≤ w i) (t g l : ℝ) :
    perturbed t g l b x y ≤ perturbed t g l b z w + overlap N*|g| + 2*b*|l| := by
  linarith only [(perturb_bounds hk hy ny x t g l).1,good.2 t g z same,
    (perturb_bounds hk hw nw z t g l).2]

/-! ## One-coordinate prices and two-endpoint comparisons -/

def singleBudget (k : ℤ) := (baseline k : ℝ)/(k:ℝ)

theorem rounded_binary (hk : 0 < N) (h : Rounded a x) :
    Binary (shift (-(a / N)) x) := by
  have pos : (0:ℤ) < N := by omega
  have parts := Int.ediv_add_emod a N
  have lo := Int.emod_nonneg a pos.ne'
  have hi := Int.emod_lt_of_pos a pos
  intro i
  have range := abs_lt.mp (h.2 i).2
  have small : a/N ≤ x i := by
    by_contra! wrong
    have bad := mul_le_mul_of_nonneg_left (show x i ≤ a/N - 1 by omega) pos.le
    rw [mul_sub,mul_one] at bad
    omega
  have large : x i ≤ a/N + 1 := by
    by_contra! wrong
    have bad := mul_le_mul_of_nonneg_left (show a/N+2 ≤ x i by omega) pos.le
    rw [mul_add] at bad
    omega
  unfold shift bit
  omega

theorem rounded_price (hk : 0 < N) (h : Rounded a x) :
    positive a x = (a%N)*((N:ℤ)-a%N) := by
  have pos : (0:ℤ) < N := by omega
  let u := shift (-(a/N)) x
  have total : mass u = a%N := by
    unfold u
    rw [shift_total,h.1,mul_neg,Int.emod_def]
    ring
  have eq : positive a x = positive (a%N) u := by
    have hs := shifted_positive (-(a/N)) x
    rw [h.1] at hs
    rw [← total]
    exact hs.symm
  have lo := Int.emod_nonneg a pos.ne'
  have hi := Int.emod_lt_of_pos a pos
  have one (i) : max ((N:ℤ)*u i-a%N) 0 = u i*((N:ℤ)-a%N) := by
    have hu : bit (u i) := rounded_binary hk h i
    rcases hu with hu | hu <;> rw [hu] <;> simp only [mul_one,mul_zero,zero_mul,one_mul] <;>
      omega
  rw [eq,positive,sum_congr rfl (fun i _ => one i),← sum_mul]
  exact congrArg (fun t => t*((N:ℤ)-a%N)) total

theorem single_bound (hk : 0 < N) (h : Rounded a x) :
    gain (dev a x) ≤ singleBudget N := by
  have raw : (a%N)*((N:ℤ)-a%N) ≤ baseline N := by
    have h1 : 4*((a%N)*((N:ℤ)-a%N)) ≤ (N:ℤ)^2 := by
      linarith only [sq_nonneg ((N:ℤ)-2*(a%N))]
    unfold baseline
    omega
  rw [dev_gain hk,rounded_price hk h,singleBudget,Int.cast_natCast]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr raw) (by positivity)

theorem paired_bound (hk : 0 < N) (hx : mass x = a) (hy : mass y = b) (h : Both x y) :
    gain (dev a x+dev b y) ≤ E N ∧ gain (dev a x-dev b y) ≤ E N := by
  rw [← max_le_iff,← gain_excess hk,excess,E,Int.cast_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Int.cast_le.mpr
  have h1 := h.1.1
  have h2 := h.2.1
  rw [mass_add,hx,hy] at h1
  rw [mass_sub,hx,hy] at h2
  exact max_le h1 h2

section Linear

variable {A B : ℝ} {u v : Vector N}

theorem gain_add (u v : Vector N) : gain (u+v) ≤ gain u + gain v := by
  rw [gain,gain,gain,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem gain_two {H T : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : gain u ≤ H) (hv : gain v ≤ H) (both : gain (u+v) ≤ T) :
    gain (signed A B u v) ≤ min A B*T + |A-B| * H := by
  rcases le_total A B with ab | ba
  · have eq : signed A B u v = (fun i => A*(u+v) i) + (fun i => (B-A)*v i) := by
      funext i
      simp only [signed,Pi.add_apply]
      ring
    rw [eq,min_eq_left ab,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ab)]
    apply le_trans (gain_add _ _)
    rw [gain_scale ha,gain_scale (sub_nonneg.mpr ab)]
    exact add_le_add (mul_le_mul_of_nonneg_left both ha)
      (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ab))
  · have eq : signed A B u v = (fun i => B*(u+v) i) + (fun i => (A-B)*u i) := by
      funext i
      simp only [signed,Pi.add_apply]
      ring
    rw [eq,min_eq_right ba,abs_of_nonneg (sub_nonneg.mpr ba)]
    apply le_trans (gain_add _ _)
    rw [gain_scale hb,gain_scale (sub_nonneg.mpr ba)]
    exact add_le_add (mul_le_mul_of_nonneg_left both hb)
      (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ba))

theorem two_ends (hk : 0 < N) (hx : Rounded a x) (hy : Rounded b y) (h : Both x y)
    (ha : 0 ≤ A) (hb : 0 ≤ B) :
    let bound := min A B*E N + |A-B| * singleBudget N
    gain (signed A B (dev a x) (dev b y)) ≤ bound ∧
    (∑ i, max (A*dev a x i) (B*dev b y i)) ≤ bound := by
  have hu := single_bound hk hx
  have hv := single_bound hk hy
  obtain ⟨h1,h2⟩ := paired_bound hk hx.1 hy.1 h
  refine ⟨gain_two ha hb hu hv h1,?_⟩
  have hz := dev_zero hk hy.1
  have hn := gain_negative hz
  rw [sub_eq_add_neg] at h2
  have zip := gain_two ha hb hu (hn.trans_le hv) h2
  have one (i) :
      max (A*dev a x i) (B*dev b y i) =
      max (signed A B (dev a x) (-dev b y) i) 0 + B*dev b y i := by
    rw [signed,Pi.neg_apply,mul_neg,← sub_eq_add_neg,← max_add_add_right,sub_add_cancel,zero_add]
  rw [sum_congr rfl fun i _ => one i,sum_add_distrib,← mul_sum,hz,mul_zero,add_zero]
  exact zip

end Linear

/-! ## Normalized constants and their gaps -/

theorem E_bounds (hk : 2 ≤ k) :
    9*(k:ℝ)/32 ≤ E k ∧ E k ≤ (k:ℝ) := by
  have h1 : 9*(k:ℝ)^2 ≤ 32*budget k := by exact_mod_cast (asymptotic_bounds hk).1
  have h2 : 32*(budget k:ℝ) ≤ 9*(k:ℝ)^2 + 12*k + 4 := by
    exact_mod_cast (asymptotic_bounds hk).2
  have pos : (2:ℝ) ≤ k := by exact_mod_cast hk
  have mult : 2*(k:ℝ) ≤ (k:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right pos (by linarith)
  have kp : (0:ℝ) < k := by linarith
  rw [E,le_div_iff₀ kp,div_le_iff₀ kp]
  constructor <;> linarith only [h1,h2,mult,pos]

theorem first_gap (hk : 2 ≤ k) : (k:ℝ)/32 ≤ E k - singleBudget k := by
  have gap : (k:ℝ)^2 ≤ 32*((budget k:ℝ)-baseline k) := by exact_mod_cast baseline_gap hk
  have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [E,singleBudget,← sub_div,le_div_iff₀ pos]
  linarith only [gap]

theorem second_gap (hk : 2 ≤ k) (h : ¬ Exceptional k) :
    (k:ℝ)/50 ≤ E k - overlap k := by
  have gap : (k:ℝ)^2 ≤ 50*((budget k:ℝ)-k*overlap k) := by
    exact_mod_cast overlap_gap hk h
  have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [le_sub_iff_add_le,E,le_div_iff₀ pos]
  linarith only [gap]

theorem E_equal (hk : 2 ≤ k) : E k = (overlap k:ℝ) ↔ Exceptional k := by
  have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [E,div_eq_iff pos.ne',mul_comm]
  exact_mod_cast overlap_equal hk

theorem overlap_bounds (hk : 2 ≤ k) :
    0 ≤ (overlap k:ℝ) ∧ (overlap k:ℝ) ≤ E k := by
  have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  constructor
  · exact_mod_cast (show 0 ≤ overlap k by unfold overlap; omega)
  · rw [E,le_div_iff₀ pos,mul_comm]
    exact_mod_cast overlap_le hk

/-- The denominator 50 in the uniform positive gap is best possible. -/
theorem sharp_gap :
    (∀ k : ℤ, 2 ≤ k → ¬ Exceptional k → (k:ℝ)/50 ≤ E k - overlap k) ∧
    (∃ k : ℤ, 2 ≤ k ∧ ¬ Exceptional k ∧ (k:ℝ)/50 = E k - overlap k) := by
  exact ⟨fun _ => second_gap,10,by norm_num,by norm_num [Exceptional],
    by norm_num [E,budget,mid,overlap]⟩

/-! ## Conditional scalar comparison

The following implications isolate the final scalar optimization.
The estimates from continuous probes are explicit hypotheses. -/

def target (k : ℤ) (L : ℝ) := max (E k*(L-Real.log L)) ((overlap k:ℝ)*L)

def corrected (k : ℤ) (L : ℝ) : ℝ := by
  classical
  exact if Exceptional k then E k*L else E k*(L-Real.log L)

theorem log_scaled {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x ≤ x/y + Real.log y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith only [h]

theorem normalized_target {L : ℝ} (hk : 2 ≤ k) (hL : 1 ≤ L) :
    corrected k L ≤ target k L ∧
    target k L ≤ corrected k L + k*Real.log 100 := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have small := (overlap_bounds hk).2
  have E0 := (overlap_bounds hk).1.trans small
  have ln := Real.log_nonneg hL
  have pos : (0:ℝ) ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  have extra := mul_nonneg kp.le pos
  rw [corrected,target]
  split_ifs with special
  · rw [(E_equal hk).mpr special] at *
    rw [max_eq_right (mul_le_mul_of_nonneg_left (sub_le_self _ ln) E0)]
    exact ⟨le_rfl,le_add_of_nonneg_right extra⟩
  · refine ⟨le_max_left _ _,max_le (le_add_of_nonneg_right extra) ?_⟩
    have cmp := mul_le_mul_of_nonneg_right (second_gap hk special) (zero_le_one.trans hL)
    have log1 := mul_le_mul_of_nonneg_right (E_bounds hk).2 ln
    have log2 := mul_le_mul_of_nonneg_left
      (log_scaled (zero_lt_one.trans_le hL) (show (0:ℝ) < 100 by norm_num)) kp.le
    linarith only [cmp,log1,log2,mul_nonneg kp.le (zero_le_one.trans hL)]

/-- If the two probe estimates hold with constant C, then the
leading expression has a uniform additive error bounded explicitly
by a constant depending only on C times the number of slots. -/
theorem upper_envelope {L m D R C : ℝ}
    (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) (hD : 1 ≤ D) (hc : 1 ≤ C)
    (raw : R ≤ E k*(L-Real.log m) - (E k-singleBudget k)*(D-1) + C*k)
    (second : R ≤ (overlap k:ℝ)*L + C*k*m*D + C*k) :
    R ≤ corrected k L + (C + Real.log (3200*C) + 1)*(k:ℝ) := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have lp := zero_lt_one.trans_le hL
  have cp := zero_lt_one.trans_le hc
  have mp := zero_lt_one.trans_le hm
  have dp := zero_lt_one.trans_le hD
  have E0 := (overlap_bounds hk).1.trans (overlap_bounds hk).2
  have ln := Real.log_nonneg hm
  have cost := mul_le_mul_of_nonneg_right (first_gap hk) (sub_nonneg.mpr hD)
  have extra := Real.log_nonneg (show 1 ≤ 3200*C by linarith only [hc])
  rw [corrected]
  split_ifs with special
  · linarith only [raw,mul_nonneg E0 ln,cost,mul_nonneg extra kp.le,kp,
      mul_nonneg kp.le (sub_nonneg.mpr hD)]
  by_cases small : 100*C*m*D ≤ L
  · have first := mul_le_mul_of_nonneg_left small kp.le
    have gap := mul_le_mul_of_nonneg_right (second_gap hk special) lp.le
    have h1 := mul_le_mul_of_nonneg_right (E_bounds hk).2 (Real.log_nonneg hL)
    have h2 := mul_le_mul_of_nonneg_left
      (log_scaled lp (show (0:ℝ) < 100 by norm_num)) kp.le
    have h3 := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num : (0:ℝ) < 100) (show 100 ≤ 3200*C by linarith only [hc]))
      kp.le
    linarith only [first,gap,h1,h2,h3,second,kp]
  · have h0 : L ≤ 3200*C*m*(D/32) := by linarith only [lt_of_not_ge small]
    have h1 := Real.log_le_log lp h0
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show 0 < D/32 by positivity)
    have h3 : Real.log L - Real.log m ≤ Real.log (3200*C) + D/32 := by
      linarith only [h1,h2]
    have h4 := mul_le_mul_of_nonneg_left h3 E0
    have h5 := mul_le_mul_of_nonneg_right (E_bounds hk).2
      (add_nonneg extra (show 0 ≤ D/32 by positivity))
    linarith only [h4,h5,cost,raw,kp]

theorem lower_envelope {L R : ℝ} (hk : 2 ≤ k)
    (first : E k*(L-Real.log L-11)-k ≤ R)
    (other : (overlap k:ℝ)*(L-10)-(k:ℝ)/2 ≤ R) :
    target k L - 12*k ≤ R := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 := (E_bounds hk).2
  have h2 := (overlap_bounds hk).2
  rw [target,sub_le_iff_le_add,max_le_iff]
  constructor <;> linarith only [kp,first,other,h1,h2]

/-! ## Integer comparators for the two signed tests

One sign is fixed when constructing a comparator. It can depend on
that sign. The universal choice above and the forcing inequalities
use one common table before the sign is known.
-/

/-- Round a real list of integer total, retaining its total and
changing every entry by at most one. -/
theorem list_round {u : Vector N} (ha : (∑ i, u i) = a) :
    ∃ x : ListZ N, mass x = a ∧ ∀ i, |(x i:ℝ)-u i| ≤ 1 := by
  let p : ListZ N := fun i => ⌊u i⌋
  have low (i) : (p i:ℝ) ≤ u i := Int.floor_le _
  have high (i) : u i ≤ (p i:ℝ) + 1 := (Int.lt_floor_add_one _).le
  have h1 := sum_le_sum (s := univ) fun i _ => low i
  have h2 := sum_le_sum (s := univ) fun i _ => high i
  rw [ha,← Int.cast_sum] at h1
  rw [ha,sum_add_distrib,← Int.cast_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h2
  have lo : mass p ≤ a := by unfold mass; exact_mod_cast h1
  have hi : a ≤ mass p + (N:ℤ) := by unfold mass; exact_mod_cast h2
  let d := a - mass p
  have total : mass (indicator N d) = d := indicator_sum (by unfold d; omega)
    (by unfold d; omega)
  refine ⟨p + indicator N d,by rw [mass_add,total]; unfold d; ring,?_⟩
  intro i
  rw [Pi.add_apply,Int.cast_add,indicator]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;>
    linarith only [low i,high i]

def Sign (s : ℤ) := s = 1 ∨ s = -1

/-- Choose the binary sum or difference first, then round the
first inventory. Its rounding error is exactly the signed signal
because the two slope magnitudes differ by one. -/
theorem balance_sign {s : ℤ} {B : ℝ} (hk : 0 < N) (hv : Valid N a b)
    (hs : Sign s) (hb : 0 ≤ B) :
    ∃ x y : ListZ N, mass x = a ∧ mass y = b ∧ ∀ i,
      |(x i:ℝ)| ≤ B+2 ∧ |(y i:ℝ)| ≤ B+2 ∧
      |(B+1)*dev a x i + s*B*dev b y i| ≤ 1 := by
  have np : (0:ℝ) < N := by positivity
  have range : 0 ≤ a+s*b ∧ a+s*b ≤ N := by
    unfold Valid at hv
    rcases hs with rfl | rfl <;> simp only [one_mul,neg_one_mul] <;> omega
  let c := a+s*b
  let w : ListZ N := indicator N c
  have total : mass w = c := indicator_sum range.1 range.2
  let u : Vector N := fun i => (a:ℝ)/N - B*dev c w i
  have sum : (∑ i, u i) = a := by
    simp only [u,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ np.ne',← mul_sum,dev_zero hk total,mul_zero,sub_zero]
  obtain ⟨x,hx,error⟩ := list_round sum
  let y : ListZ N := fun i => s*(w i-x i)
  have hy : mass y = b := by
    unfold mass y
    rw [← mul_sum,sum_sub_distrib,show ∑ i, w i = c from total,show ∑ i, x i = a from hx]
    unfold c
    rcases hs with rfl | rfl <;> ring
  refine ⟨x,y,hx,hy,?_⟩
  intro i
  have ratio (r : ℤ) (lo : 0 ≤ r) (hi : r ≤ N) :
      0 ≤ (r:ℝ)/N ∧ (r:ℝ)/N ≤ 1 := by
    exact ⟨div_nonneg (by exact_mod_cast lo) np.le,
      (div_le_one np).mpr (by exact_mod_cast hi)⟩
  have ra := ratio a (by unfold Valid at hv; omega) (by unfold Valid at hv; omega)
  have rc := ratio c range.1 range.2
  have rw0 : 0 ≤ (w i:ℝ) ∧ (w i:ℝ) ≤ 1 := by
    unfold w indicator
    split_ifs <;> norm_num
  have dw : -1 ≤ dev c w i ∧ dev c w i ≤ 1 := by
    unfold dev
    constructor <;> linarith only [rc.1,rc.2,rw0.1,rw0.2]
  have bx : -B-1 ≤ (x i:ℝ) ∧ (x i:ℝ) ≤ B+2 := by
    have er := abs_le.mp (error i)
    unfold u at er
    constructor <;> linarith only [ra.1,ra.2,er.1,er.2,
      mul_le_mul_of_nonneg_left dw.1 hb,mul_le_mul_of_nonneg_left dw.2 hb]
  refine ⟨abs_le.mpr ⟨by linarith only [bx.1],bx.2⟩,?_,?_⟩
  · unfold y
    rw [Int.cast_mul,Int.cast_sub,abs_mul]
    have s1 : |(s:ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [s1,one_mul,abs_le]
    constructor <;> linarith only [bx.1,bx.2,rw0.1,rw0.2]
  · have eq : (B+1)*dev a x i + s*B*dev b y i = (x i:ℝ)-u i := by
      dsimp only [dev,y,u,c]
      rcases hs with rfl | rfl <;> push_cast <;> ring
    rw [eq]
    exact error i

theorem shift_dev (hk : 0 < N) (m a : ℤ) (x : ListZ N) :
    dev (a+N*m) (shift m x) = dev a x := by
  have np : (N:ℝ) ≠ 0 := by positivity
  funext i
  simp only [dev,shift,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,
    mul_div_cancel_left₀ _ np]
  ring

/-- Adding the common integer part makes all rows feasible. -/
theorem comparator {s m q : ℤ} {B : ℝ} (hk : 0 < N) (hv : Valid N a b)
    (hs : Sign s) (hb : 0 ≤ B) (hm : B+2 ≤ m) (hq : 4*m ≤ q) :
    ∃ x y z : ListZ N, Fills q (a+N*m) (b+N*m) (N*q-(a+N*m)-(b+N*m)) x y z ∧
      ∀ i, (x i:ℝ) ≤ m+B+2 ∧ (y i:ℝ) ≤ m+B+2 ∧
      |(B+1)*dev (a+N*m) x i + s*B*dev (b+N*m) y i| ≤ 1 := by
  obtain ⟨x,y,hx,hy,h⟩ := balance_sign hk hv hs hb
  have total1 : mass (shift m x) = a+N*m := by rw [shift_total,hx]
  have total2 : mass (shift m y) = b+N*m := by rw [shift_total,hy]
  refine ⟨shift m x,shift m y,remainder q (shift m x) (shift m y),
    ⟨total1,total2,by rw [filler_sum,total1,total2],?_⟩,?_⟩
  · intro i
    have bx : |x i| ≤ m := by exact_mod_cast (h i).1.trans hm
    have by' : |y i| ≤ m := by exact_mod_cast (h i).2.1.trans hm
    rw [abs_le] at bx by'
    unfold remainder shift
    omega
  · rw [shift_dev hk,shift_dev hk]
    intro i
    refine ⟨?_,?_,(h i).2.2⟩ <;> rw [shift,Int.cast_add] <;>
      linarith only [(abs_le.mp (h i).1).2,(abs_le.mp (h i).2.1).2]

/-- Return to unshifted residues for the first lower bound. -/
theorem residue_dev (hk : 0 < N) (m a : ℤ) (x : ListZ N) :
    dev a (shift (-m) x) = dev (a+N*m) x := by
  have h := shift_dev hk m a (shift (-m) x)
  have eq : shift m (shift (-m) x) = x := by funext i; simp [shift]
  rw [eq] at h
  exact h.symm

def signal (s : ℤ) (B : ℝ) (a b : ℤ) (x y : ListZ N) :=
  signed (B+1) (s*B) (dev a x) (dev b y)

theorem forced_sign {m : ℤ} {B : ℝ} (hk : 2 ≤ N) (hb : 0 ≤ B)
    (ha : a = first N+N*m) (hb' : b = second N+N*m)
    (hx : mass x = a) (hy : mass y = b) :
    ∃ s : ℤ, Sign s ∧ B*E N ≤ gain (signal s B a b x y) := by
  have h : 0 < N := by omega
  have h1 : mass (shift (-m) x) = first N := by rw [shift_total,hx,ha]; ring
  have h2 : mass (shift (-m) y) = second N := by rw [shift_total,hy,hb']; ring
  have raw := force_E hk (show 0 < B+1 by linarith only [hb]) hb
    (show B ≤ B+1 by linarith) h1 h2
  rw [residue_dev h,residue_dev h,← ha,← hb'] at raw
  rcases le_max_iff.mp raw with plus | minus
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [signal,Int.cast_one,one_mul]
    exact plus
  · refine ⟨-1,Or.inr rfl,?_⟩
    have eq : signed (B+1) (-B) (dev a x) (dev b y) =
        signed (B+1) B (dev a x) (-dev b y) := by
      funext i
      simp only [signed,Pi.neg_apply,neg_mul,mul_neg]
    rw [signal,Int.cast_neg,Int.cast_one,neg_one_mul,eq]
    exact minus

/-- Any common output faces at least one test with large gain.
For that test a feasible comparator has gain at most the width,
and each of its two minority counts is at most m+B+2. -/
theorem comparison_E {m q : ℤ} {B : ℝ} (hk : 2 ≤ N) (hb : 0 ≤ B)
    (hm : B+2 ≤ m) (hq : 4*m ≤ q)
    (ha : a = first N+N*m) (hb' : b = second N+N*m)
    (hx : mass x = a) (hy : mass y = b) :
    ∃ s : ℤ, Sign s ∧ ∃ u v w : ListZ N, Fills q a b (N*q-a-b) u v w ∧
      (∀ i, (u i:ℝ) ≤ m+B+2 ∧ (v i:ℝ) ≤ m+B+2 ∧ |signal s B a b u v i| ≤ 1) ∧
      B*E N - N ≤ gain (signal s B a b x y) - gain (signal s B a b u v) := by
  obtain ⟨s,hs,large⟩ := forced_sign hk hb ha hb' hx hy
  have valid : Valid N (first N) (second N) := witness_valid (by exact_mod_cast hk)
  obtain ⟨u,v,w,t,small⟩ := comparator (show 0 < N by omega) valid hs hb hm hq
  rw [← ha,← hb'] at t small
  refine ⟨s,hs,u,v,w,t,small,sub_le_sub large ?_⟩
  have row (i) : max (signal s B a b u v i) 0 ≤ 1 :=
    max_le (abs_le.mp (small i).2.2).2 zero_le_one
  have total := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at total
  exact total

/-! ## Exact comparison for the second pair of tests -/

theorem binary_filled {q : ℤ} (hq : 2 ≤ q) (h : Table N a b e x y) :
    Fills q a b (N*q-a-b) x y (remainder q x y) := by
  refine ⟨h.1,h.2.1,by rw [filler_sum,h.1,h.2.1],?_⟩
  intro i
  have bx := h.2.2.1 i
  have by' := h.2.2.2.1 i
  unfold bit at bx by'
  unfold remainder
  omega

theorem same_test_binary {C : ℝ} (hc : 0 ≤ C) (h : Table N a b e x y) :
    sameTest C x y = e*max (C-1) 0 := by
  have eq := table_real h (fun i j => max (C*((i:ℝ)+j-1)-j) 0)
  have lo : -C ≤ 0 := neg_nonpos.mpr hc
  norm_num [sameTest,eq,show C*(1+1-1)-1 = C-1 by ring,max_eq_right lo]

/-- The two binary comparators use disjoint high positions for
the first test and identical high positions for the second. -/
theorem comparison_Z {q : ℤ} {C : ℝ} (hq : 2 ≤ q) (hc : 0 ≤ C)
    (ha : a = (N:ℤ)/2) (hx : mass x = a) (hy : mass y = a) (ny : ∀ i, 0 ≤ y i) :
    ∃ u v w : ListZ N, Fills q a a (N*q-a-a) u v w ∧ Binary u ∧ Binary v ∧
      ((sameTest C u v = 0 ∧ C*overlap N-(a:ℝ) ≤ sameTest C x y) ∨
       (oppositeTest C u v = 0 ∧ C*overlap N-(a:ℝ) ≤ oppositeTest C x y)) := by
  have valid : Valid N a a := by unfold Valid; omega
  have h := force_Z hc (hx.trans ha) (hy.trans ha) ny
  rw [← ha] at h
  rcases le_max_iff.mp h with same | other
  · have t := constructed valid (show Allowed a 0 by unfold Allowed; omega)
    refine ⟨_,_,_,binary_filled hq t,t.2.2.1,t.2.2.2.1,Or.inl ⟨?_,same⟩⟩
    rw [same_test_binary hc t,Int.cast_zero,zero_mul]
  · have t := constructed valid (show Allowed a a by unfold Allowed; omega)
    refine ⟨_,_,_,binary_filled hq t,t.2.2.1,t.2.2.2.1,Or.inr ⟨?_,other⟩⟩
    rw [opposite_test_eq hc,(loss_binary t).2,sub_self,Int.cast_zero,mul_zero]

/-! ## What the two analytic estimates would imply

The scalar R can be a log regret. Hypotheses on R are stated
here, with all approximation constants exposed. No assertion is
made here about where the probes come from.
-/

def probeCost (A B δ : ℝ) (a b : ℤ) (x y : ListZ N) :=
  max (gain (signed A B (dev a x) (dev b y)))
    (∑ i, max (A*dev a x i) (B*dev b y i)) + δ*gain (dev b y)

def depth (U A B : ℝ) := 1 + U - min (min A B) U

theorem depth_one (U A B : ℝ) : 1 ≤ depth U A B := by
  unfold depth
  linarith only [min_le_right (min A B) U]

theorem probe_bound {A B δ U C : ℝ} (hk : 2 ≤ N)
    (hx : Rounded a x) (hy : Rounded b y) (good : Both x y)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (price : max A B + δ ≤ U+C) :
    probeCost A B δ a b x y ≤
      E N*U - (E N-singleBudget N)*(depth U A B-1) + C*N := by
  have hn : 0 < N := by omega
  have hk' : (2:ℤ) ≤ N := by exact_mod_cast hk
  obtain ⟨h1,h2⟩ := two_ends hn hx hy good ha hb
  have h3 := mul_le_mul_of_nonneg_left (single_bound hn hy) hd
  have h4 := add_le_add (max_le h1 h2) h3
  have low : 0 ≤ singleBudget N := (gain_nonnegative _).trans (single_bound hn hx)
  have kp : (0:ℝ) ≤ N := by positivity
  have gap := first_gap hk'
  have small := (E_bounds hk').2
  rw [Int.cast_natCast] at gap small
  have cmp : singleBudget N ≤ E N := by linarith only [gap,kp]
  have identity : max A B = min A B + |A-B| := by
    rcases le_total A B with ab | ba
    · rw [max_eq_right ab,min_eq_left ab,abs_of_nonpos (sub_nonpos.mpr ab)]
      ring
    · rw [max_eq_left ba,min_eq_right ba,abs_of_nonneg (sub_nonneg.mpr ba)]
      ring
  rw [identity] at price
  rw [probeCost,depth]
  rcases le_total (min A B) U with little | big
  · rw [min_eq_left little]
    linarith only [h4,mul_le_mul_of_nonneg_right price low,
      mul_le_mul_of_nonneg_left (cmp.trans small) hc]
  · rw [min_eq_right big]
    linarith only [h4,mul_le_mul_of_nonneg_right price (low.trans cmp),
      mul_le_mul_of_nonneg_left small hc,
      mul_le_mul_of_nonneg_left cmp (add_nonneg (abs_nonneg (A-B)) hd)]

/-- The comparator's secondary column need only be nonnegative
and have the prescribed total. The tested coordinate may be a
signed sum of columns, and its total must agree on the two tables. -/
theorem secondary_probe {v w : ListZ N} {L R C m D t g l : ℝ}
    (hk : 2 ≤ N) (hc : 0 ≤ C) (hd : 1 ≤ D) (good : Good z)
    (hz : mass w = mass z) (hy : mass y = b) (hv : mass v = b)
    (ny : ∀ i, 0 ≤ y i) (nv : ∀ i, 0 ≤ v i)
    (hm : N + (b:ℝ) ≤ N*m) (hg : |g| ≤ L+C) (hl : |l| ≤ C*D)
    (approx : R ≤ perturbed t g l b z y - perturbed t g l b w v + C*N*D) :
    R ≤ (overlap N:ℝ)*L + (2*C)*N*m*D + (2*C)*N := by
  have hk' : (2:ℤ) ≤ N := by exact_mod_cast hk
  have kp : (0:ℝ) ≤ N := by positivity
  have nn : (0:ℝ) ≤ b := Int.cast_nonneg.mpr (hy ▸
    (show 0 ≤ mass y from sum_nonneg fun i _ => ny i))
  have zz := overlap_bounds hk'
  have small := zz.2.trans (E_bounds hk').2
  rw [Int.cast_natCast] at small
  have bound := perturbed_regret (by omega) good hz hy hv ny nv t g l
  have nonneg := zero_le_one.trans hd
  linarith only [approx,bound,mul_le_mul_of_nonneg_left hg zz.1,
    mul_le_mul_of_nonneg_left small hc,mul_le_mul_of_nonneg_left hl nn,
    mul_le_mul_of_nonneg_right hm (mul_nonneg hc nonneg),
    mul_nonneg hc kp,mul_nonneg (mul_nonneg hc kp) nonneg]

theorem low_slope {L R C : ℝ} (hk : 2 ≤ k) (hL : 1 ≤ L)
    (low : R ≤ singleBudget k*L + C*k) :
    R ≤ corrected k L + (C+Real.log 32)*k := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have lp := zero_lt_one.trans_le hL
  have gap := mul_le_mul_of_nonneg_right (first_gap hk) lp.le
  have log1 := mul_le_mul_of_nonneg_right (E_bounds hk).2 (Real.log_nonneg hL)
  have log2 := mul_le_mul_of_nonneg_left
    (log_scaled lp (show (0:ℝ) < 32 by norm_num)) kp.le
  rw [corrected]
  split_ifs
  · linarith only [low,gap,mul_nonneg kp.le lp.le,
      mul_nonneg kp.le (Real.log_nonneg (show (1:ℝ) ≤ 32 by norm_num))]
  · linarith only [low,gap,log1,log2]

/-- Combine the two probe hypotheses. Crucially the same rounded
table is used in both, regardless of the coefficients. -/
theorem high_slope {v w : ListZ N} {L R C m A B δ t g l : ℝ}
    (hk : 2 ≤ N) (hc : 1 ≤ C) (hL : 1 ≤ L) (hm : 1 ≤ m) (mass2 : N + (b:ℝ) ≤ N*m)
    (hx : Rounded a x) (hy : Rounded b y) (good : Both x y)
    (chooseSign : z = x+y ∨ z = x-y) (hz : mass w = mass z)
    (hv : mass v = b) (nv : ∀ i, 0 ≤ v i)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ δ)
    (price : max A B + δ ≤ L-Real.log m+C)
    (hg : |g| ≤ L+C) (hl : |l| ≤ C*depth (L-Real.log m) A B)
    (raw : R ≤ probeCost A B δ a b x y + C*N)
    (approx : R ≤ perturbed t g l b z y - perturbed t g l b w v +
      C*N*depth (L-Real.log m) A B) :
    R ≤ corrected N L + (2*C + Real.log (3200*(2*C)) + 1)*N := by
  have hk' : (2:ℤ) ≤ N := by exact_mod_cast hk
  have cz := zero_le_one.trans hc
  have gd : Good z := by
    rcases chooseSign with rfl | rfl
    · exact good.1
    · exact good.2
  have hd' := depth_one (L-Real.log m) A B
  have h1 := probe_bound hk hx hy good ha hb hd cz price
  have h2 := secondary_probe hk cz hd' gd hz hy.1 hv (fun i => (hy.2 i).1) nv
    mass2 hg hl approx
  have h3 : 1 ≤ 2*C := by linarith only [hc]
  have h := upper_envelope (R := R) hk' hL hm hd' h3
  rw [Int.cast_natCast] at h
  exact h (by linarith only [raw,h1]) h2

#print axioms peak_error
#print axioms peak_product
#print axioms product_bound
#print axioms asymptotic_bounds
#print axioms baseline_gap
#print axioms baseline_bound
#print axioms overlap_gap
#print axioms overlap_equal
#print axioms overlap_le
#print axioms clipping_range
#print axioms plus_monotone
#print axioms minus_antitone
#print axioms clip_plus
#print axioms clip_minus
#print axioms clipped
#print axioms witness_valid
#print axioms witness_positive
#print axioms witness_lower
#print axioms minimax_price
#print axioms transfer_lower
#print axioms minimax_transfers
#print axioms mass_add
#print axioms mass_sub
#print axioms same_parity
#print axioms parity_total
#print axioms parity_bounds
#print axioms parity_price
#print axioms integer_baseline
#print axioms parity_reduction
#print axioms indicator_sum
#print axioms constructed
#print axioms bit_nonnegative
#print axioms bit_identity
#print axioms table_sum
#print axioms plus_exact
#print axioms minus_exact
#print axioms score_exact
#print axioms coupling_dominates
#print axioms sharp_E
#print axioms loss_sum
#print axioms loss_lower
#print axioms loss_binary
#print axioms sharp_Z
#print axioms max_step
#print axioms bend_bounds
#print axioms hinge_lower
#print axioms chord_lower
#print axioms chord_attained
#print axioms table_real
#print axioms plus_hinge_identity
#print axioms minus_hinge_identity
#print axioms hinge_regret
#print axioms simultaneous
#print axioms shift_total
#print axioms negative_total
#print axioms complement_total
#print axioms shifted_positive
#print axioms negated_positive
#print axioms shift_cost
#print axioms negative_cost
#print axioms good_shift
#print axioms good_negative
#print axioms both_shift
#print axioms both_swap
#print axioms both_complement
#print axioms good_canonical
#print axioms binary_complement
#print axioms good_half
#print axioms good_residues
#print axioms rounded_shift
#print axioms universal_lists
#print axioms filler_sum
#print axioms physical_table
#print axioms dev_zero
#print axioms dev_add
#print axioms dev_sub
#print axioms dev_gain
#print axioms gain_excess
#print axioms gain_negative
#print axioms signed_zero
#print axioms signed_row
#print axioms signed_plus
#print axioms two_signs
#print axioms force_E
#print axioms same_test_bound
#print axioms opposite_test_eq
#print axioms force_Z
#print axioms half_barrier
#print axioms gain_nonnegative
#print axioms gain_scale
#print axioms centered_scale
#print axioms gain_inventory
#print axioms perturb_bounds
#print axioms perturbed_regret
#print axioms rounded_binary
#print axioms rounded_price
#print axioms single_bound
#print axioms paired_bound
#print axioms gain_add
#print axioms gain_two
#print axioms two_ends
#print axioms E_bounds
#print axioms first_gap
#print axioms second_gap
#print axioms E_equal
#print axioms overlap_bounds
#print axioms sharp_gap
#print axioms log_scaled
#print axioms normalized_target
#print axioms upper_envelope
#print axioms lower_envelope
#print axioms list_round
#print axioms balance_sign
#print axioms shift_dev
#print axioms comparator
#print axioms residue_dev
#print axioms forced_sign
#print axioms comparison_E
#print axioms binary_filled
#print axioms same_test_binary
#print axioms comparison_Z
#print axioms depth_one
#print axioms probe_bound
#print axioms secondary_probe
#print axioms low_slope
#print axioms high_slope

end Blind
