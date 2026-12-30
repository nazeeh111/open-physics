import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.Order

noncomputable section
open Finset MeasureTheory
namespace CopyBound
section
/-!
# A finite minimax obstruction from neighbouring hypotheses

A word of length N is encoded by the subset of its one positions.
Given each word the rule may output any Borel probability law on
the real line, but the same rule is used under every hypothesis.
-/

variable {m n i j : ℕ} {ε δ : ℝ} {w p t : ℕ → ℝ}

/-- Sum of the minima along a path with vertices 0,...,m. -/
def overlap (m : ℕ) (w : ℕ → ℝ) := ∑ i ∈ range m, min (w i) (w (i+1))

/-- Orient the path away from any one vertex. Each other vertex
then pays for at most one edge. -/
theorem path_pay (w : ℕ → ℝ) (hj : j ≤ m) :
    overlap m w + w j ≤ ∑ i ∈ range (m+1), w i := by
  unfold overlap
  induction m generalizing j with
  | zero =>
    have h : j=0 := by omega
    simp [h]
  | succ m ih =>
    rw [sum_range_succ _ (m+1),sum_range_succ (fun i => min (w i) (w (i+1))) m]
    by_cases h : j ≤ m
    · linarith only [ih h, min_le_right (w m) (w (m+1))]
    have e : j=m+1 := by omega
    rw [e]
    linarith only [ih (le_refl m), min_le_left (w m) (w (m+1))]

theorem path_failure {s : ℕ → ℝ}
    (hw : ∀ i ≤ m, 0 ≤ w i) (hs : ∀ i ≤ m, 0 ≤ s i)
    (ht : ∑ i ∈ range (m+1), s i ≤ 1) :
    overlap m w ≤ ∑ i ∈ range (m+1), w i * (1-s i) := by
  obtain ⟨j,hj,maximal⟩ := exists_max_image (range (m+1)) w
    (show (range (m+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
  have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  have hs' : ∑ i ∈ range (m+1), w i * s i ≤ w j := by
    calc
      _ ≤ ∑ i ∈ range (m+1), w j * s i := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (maximal i hi) (hs i (Nat.le_of_lt_succ (mem_range.mp hi)))
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_of_le_one_right (hw _ hj') ht
  simp only [mul_sub,mul_one,sum_sub_distrib]
  linarith only [hs',path_pay w hj']

theorem overlap_mono {v : ℕ → ℝ} (h : ∀ i ≤ m, w i ≤ v i) :
    overlap m w ≤ overlap m v := by
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  exact min_le_min (h i (by omega)) (h _ (by omega))

theorem overlap_scale (m : ℕ) (w : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c * overlap m w = overlap m (fun i => c * w i) := by
  simp only [overlap,mul_sum,mul_min_of_nonneg _ _ hc]

/-- Separation is imposed only on successive targets, in increasing order. -/
def Spaced (m : ℕ) (t : ℕ → ℝ) (ε : ℝ) := ∀ i < m, 2*ε < t (i+1)-t i

def window (t ε : ℝ) := Set.Icc (t-ε) (t+ε)

theorem window_compl (a ε : ℝ) :
    (window a ε)ᶜ = {z : ℝ | ε < |z-a|} := by
  ext z
  simp only [Set.mem_compl_iff,window,Set.mem_Icc,Set.mem_setOf_eq,←not_le,abs_le]
  have e : (a-ε ≤ z ∧ z ≤ a+ε) ↔ (-ε ≤ z-a ∧ z-a ≤ ε) := by
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  exact not_congr e

theorem spaced_all (ht : Spaced m t ε) (he : 0 ≤ ε) (hij : i<j) (hj : j≤m) :
    2*ε < t j - t i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := ht j (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hi | hi
    · linarith only [h,he,ih hi (by omega)]
    subst i
    exact h

theorem windows_disjoint (ht : Spaced m t ε) (he : 0 ≤ ε) :
    Set.PairwiseDisjoint (↑(range (m+1)) : Set ℕ) (fun j => window (t j) ε) := by
  intro i hi j hj hne
  have hi' : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  apply Set.disjoint_left.mpr
  intro z hz hz'
  change t i-ε ≤ z ∧ z ≤ t i+ε at hz
  change t j-ε ≤ z ∧ z ≤ t j+ε at hz'
  rcases lt_or_gt_of_ne hne with h | h
  · linarith only [hz.2,hz'.1,spaced_all ht he h hj']
  · linarith only [hz.1,hz'.2,spaced_all ht he h hi']

theorem window_budget (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ht : Spaced m t ε) (he : 0 ≤ ε) :
    ∑ i ∈ range (m+1), μ.real (window (t i) ε) ≤ 1 := by
  rw [←measureReal_biUnion_finset (windows_disjoint ht he) (fun _ _ => measurableSet_Icc)]
  exact measureReal_le_one

theorem conditional_loss (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hw : ∀ i ≤ m, 0 ≤ w i) (ht : Spaced m t ε) (he : 0 ≤ ε) :
    overlap m w ≤ ∑ i ∈ range (m+1), w i * μ.real {z : ℝ | ε < |z-t i|} := by
  have h := path_failure hw (fun _ _ => measureReal_nonneg) (window_budget μ ht he)
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [←window_compl, measureReal_compl (show MeasurableSet (window (t i) ε)
    from measurableSet_Icc),measureReal_univ_eq_one]

/-- The one positions of a word are indexed from zero. -/
def words (n : ℕ) := (range n).powerset

def perWord (n j : ℕ) (x : ℝ) := x^j * (1-x)^(n-j)

def mass (n j : ℕ) (x : ℝ) := (n.choose j : ℝ) * perWord n j x

theorem group_words (n : ℕ) (f : ℕ → ℝ) :
    ∑ A ∈ words n, f A.card =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * f j := by
  rw [words,sum_powerset,card_range]
  exact sum_congr rfl fun j _ => by
    rw [sum_powersetCard j (range n) f,card_range,nsmul_eq_mul]

theorem mass_sum (n : ℕ) (x : ℝ) :
    ∑ j ∈ range (n+1), mass n j x = 1 := by
  have h := add_pow x (1-x) n
  rw [show x+(1-x)=1 by ring,one_pow] at h
  exact Eq.trans (sum_congr rfl (fun j _ => mul_comm _ _)) h.symm

theorem word_sum (n : ℕ) (x : ℝ) : ∑ A ∈ words n, perWord n A.card x = 1 := by
  rw [group_words n (fun j => perWord n j x)]
  exact mass_sum n x

theorem perWord_nn (n j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ perWord n j x :=
  mul_nonneg (pow_nonneg hx.1 j) (pow_nonneg (sub_nonneg.mpr hx.2) _)

theorem mass_pos {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hj : j ≤ n) :
    0 < mass n j x := by
  have h : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  exact mul_pos h (mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _))

/-- An arbitrary randomized output law for every observed word. -/
structure Rule where
  out : Finset ℕ → Measure ℝ
  prob : ∀ A, IsProbabilityMeasure (out A)

def loss (R : Rule) (n : ℕ) (x a ε : ℝ) :=
  ∑ A ∈ words n, perWord n A.card x * (R.out A).real {z : ℝ | ε < |z-a|}

def bound (n m : ℕ) (p w : ℕ → ℝ) :=
  ∑ j ∈ range (n+1), overlap m (fun i => w i * mass n j (p i))

theorem collapse (n m : ℕ) (p w : ℕ → ℝ) :
    ∑ A ∈ words n, overlap m (fun i => w i * perWord n A.card (p i)) = bound n m p w := by
  rw [group_words n (fun j => overlap m (fun i => w i * perWord n j (p i))),bound]
  apply sum_congr rfl
  intro j _
  rw [overlap_scale m _ (Nat.cast_nonneg _)]
  simp only [mass,mul_left_comm (n.choose j : ℝ)]

/-- No sufficiency assumption about the number of ones is needed.
First apply the loss bound to each word. Only then group by count. -/
theorem bayes_bound (R : Rule) (n : ℕ)
    (hp : ∀ i ≤ m, p i ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ i ≤ m, 0 ≤ w i) (ht : Spaced m t ε) (he : 0 ≤ ε) :
    bound n m p w ≤ ∑ i ∈ range (m+1), w i * loss R n (p i) (t i) ε := by
  rw [←collapse]
  simp only [loss,mul_sum,←mul_assoc]
  rw [sum_comm (s:=range (m+1))]
  refine sum_le_sum fun A _ => ?_
  haveI := R.prob A
  exact conditional_loss (R.out A) (fun i hi =>
    mul_nonneg (hw i hi) (perWord_nn n A.card (hp i hi))) ht he

theorem minimax (R : Rule)
    (hp : ∀ i ≤ m, p i ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ i ≤ m, 0 ≤ w i) (ht : Spaced m t ε) (he : 0 ≤ ε)
    (h : δ * (∑ i ∈ range (m+1), w i) < bound n m p w) :
    ∃ i ≤ m, δ < loss R n (p i) (t i) ε := by
  by_contra! hu
  have h' := bayes_bound R n hp hw ht he
  rw [mul_comm, sum_mul] at h
  exact not_le_of_gt h (h'.trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hu i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (hw i (Nat.le_of_lt_succ (mem_range.mp hi)))))

end

section
/-! Positive integral parameters a,c specify probability a/(a+c).
The local recurrence uses only natural-number multiplication and division. -/

variable {a c U L R k n m j : ℕ}

def rate (a c : ℕ) : ℝ := a / ((a:ℝ)+c)
def pointMass (n a c j : ℕ) := mass n j (rate a c)
def stepNum (n a j : ℕ) := (n-j)*a
def stepDen (c j : ℕ) := (j+1)*c
def mode (n a c : ℕ) := ((n+1)*a)/(a+c)

theorem rate_pos (ha : 0<a) (hc : 0<c) : rate a c ∈ Set.Ioo (0:ℝ) 1 := by
  unfold rate
  constructor
  · positivity
  exact (div_lt_one (by positivity)).mpr (by linarith [show (0:ℝ) < c by positivity])

theorem rate_compl (ha : 0<a) (hc : 0<c) :
    1-rate a c = (c:ℝ)/((a:ℝ)+c) := by
  have h : 0 < (a:ℝ)+c := by positivity
  unfold rate
  field_simp

theorem pm_pos (ha : 0<a) (hc : 0<c) (hj : j≤n) :
    0 < pointMass n a c j := mass_pos (rate_pos ha hc) hj

theorem ratio_identity (ha : 0<a) (hc : 0<c) (hj : j<n) :
    pointMass n a c (j+1) * (stepDen c j : ℝ) =
    pointMass n a c j * (stepNum n a j : ℝ) := by
  let x := rate a c
  have h : x*c = (1-x)*a := by
    unfold x
    rw [rate_compl ha hc,rate]
    ring
  have hchoose : (n.choose (j+1):ℝ) * ((j+1:ℕ):ℝ)
      = (n.choose j : ℝ) * ((n-j:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n j
  unfold pointMass mass perWord stepDen stepNum
  have hpow : (1-rate a c)^(n-j) = (1-rate a c)^(n-(j+1))*(1-rate a c) := by
    rw [show n-j = n-(j+1)+1 by omega,pow_succ]
  rw [Nat.cast_mul,Nat.cast_mul,pow_succ (rate a c) j,hpow]
  calc
    _ = ((n.choose (j+1):ℝ) * ((j+1:ℕ):ℝ)) * (x^j * (1-x)^(n-(j+1))) * (x*c) := by
      unfold x
      ring
    _ = _ := by
      rw [hchoose,h]
      unfold x
      ring

theorem mode_le (ha : 0<a) (hc : 0<c) : mode n a c ≤ n := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (show 0<a+c by omega)).mpr
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos n)

theorem den_pos (hc : 0<c) (j : ℕ) : 0 < stepDen c j := Nat.mul_pos (by omega) hc
theorem num_pos (ha : 0<a) (hj : j<n) : 0 < stepNum n a j :=
  Nat.mul_pos (Nat.sub_pos_of_lt hj) ha

theorem step_equiv (hj : j<n) :
    stepDen c j ≤ stepNum n a j ↔ (j+1)*(a+c) ≤ (n+1)*a := by
  unfold stepDen stepNum
  rw [Nat.sub_mul,Nat.mul_add,Nat.add_mul j 1 a,Nat.add_mul n 1 a]
  have h := Nat.mul_le_mul_right a hj.le
  omega

theorem before_mode (ha : 0<a) (hc : 0<c) (hj : j<mode n a c) :
    pointMass n a c j ≤ pointMass n a c (j+1) := by
  have hn := hj.trans_le (mode_le ha hc)
  have hstep : stepDen c j ≤ stepNum n a j :=
    (step_equiv hn).mpr ((Nat.le_div_iff_mul_le (by omega : 0<a+c)).mp hj)
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<stepDen c j by exact_mod_cast den_pos hc j)
  rw [ratio_identity ha hc hn]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hstep) (pm_pos ha hc hn.le).le

theorem after_mode (ha : 0<a) (hc : 0<c) (hj : mode n a c ≤ j) (hn : j<n) :
    pointMass n a c (j+1) ≤ pointMass n a c j := by
  have hstep : stepNum n a j ≤ stepDen c j := by
    apply le_of_not_ge
    intro h
    have h' : j+1 ≤ mode n a c :=
      (Nat.le_div_iff_mul_le (by omega : 0<a+c)).mpr ((step_equiv hn).mp h)
    omega
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<stepDen c j by exact_mod_cast den_pos hc j)
  rw [ratio_identity ha hc hn]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hstep) (pm_pos ha hc hn.le).le

theorem left_mono (ha : 0<a) (hc : 0<c) (hj : j≤k) (hk : k≤mode n a c) :
    pointMass n a c j ≤ pointMass n a c k := by
  induction k with
  | zero =>
    have hzero : j=0 := by omega
    rw [hzero]
  | succ k ih =>
    by_cases h : j≤k
    · exact (ih h (by omega)).trans (before_mode ha hc hk)
    obtain rfl : j=k+1 := by omega
    exact le_rfl

theorem right_mono (ha : 0<a) (hc : 0<c) (hj : mode n a c ≤ j)
    (hk : j≤k) (hn : k≤n) : pointMass n a c k ≤ pointMass n a c j := by
  induction k with
  | zero =>
    have hzero : j=0 := by omega
    rw [hzero]
  | succ k ih =>
    by_cases h : j≤k
    · exact (after_mode ha hc (hj.trans h) hn).trans (ih h (by omega))
    obtain rfl : j=k+1 := by omega
    exact le_rfl

/-- Affine ratio step rounded inward for a lower endpoint and
outward for an upper endpoint. -/
theorem floor_product (A V : ℕ) : A/V*V ≤ A := Nat.div_mul_le_self _ _

theorem ceil_product (A : ℕ) {V : ℕ} (hv : 0<V) :
    A ≤ ((A+V-1)/V)*V := by
  have h := Nat.lt_mul_div_succ (A+V-1) hv
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm V] at h
  omega

def Encloses (U lo hi : ℕ) (base x : ℝ) :=
  (lo:ℝ)*base ≤ (U:ℝ)*x ∧ (U:ℝ)*x ≤ (hi:ℝ)*base

theorem step_enclosure {x y B : ℝ} {u v l h l' h' : ℕ}
    (hb : 0 ≤ B) (hv : 0<v) (ratio : y*(v:ℝ) = x*(u:ℝ))
    (lo : l'*v ≤ l*u) (hi : h*u ≤ h'*v)
    (hn : Encloses U l h B x) : Encloses U l' h' B y := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hlo : (l':ℝ)*v ≤ (l:ℝ)*u := by exact_mod_cast lo
  have hhi : (h:ℝ)*u ≤ (h':ℝ)*v := by exact_mod_cast hi
  constructor
  · apply le_of_mul_le_mul_right _ hv'
    linarith only [congrArg (fun z : ℝ => (U:ℝ)*z) ratio,
      mul_le_mul_of_nonneg_right hlo hb,
      mul_le_mul_of_nonneg_right hn.1 (Nat.cast_nonneg (α:=ℝ) u)]
  · apply le_of_mul_le_mul_right _ hv'
    linarith only [congrArg (fun z : ℝ => (U:ℝ)*z) ratio,
      mul_le_mul_of_nonneg_right hhi hb,
      mul_le_mul_of_nonneg_right hn.2 (Nat.cast_nonneg (α:=ℝ) u)]

end

section
/-! A reciprocal mass bound by backward summation.
The upper sum has a terminal constant n+1 that bounds the entire remaining
tail whenever the last inspected index has passed a mode. The lower sum
drops what remains. Both sums use integer arithmetic. -/

variable {n j t a c b d U : ℕ} {f g : ℕ → ℝ}

def tail (n j : ℕ) (f : ℕ → ℝ) := ∑ s ∈ range (n-j+1), f (j+s)

def turn (n : ℕ) (f : ℕ → ℝ) (j : ℕ) := f (n-j)

def total (n : ℕ) (f : ℕ → ℝ) := ∑ s ∈ range (n+1), f s

def Major (n a c : ℕ) (f : ℕ → ℝ) :=
  ∀ j < n, f (j+1) * (stepDen c j : ℝ) ≤ f j * (stepNum n a j : ℝ)

def Minor (n a c : ℕ) (f : ℕ → ℝ) :=
  ∀ j < n, f j * (stepNum n a j : ℝ) ≤ f (j+1) * (stepDen c j : ℝ)

def Nonneg (n : ℕ) (f : ℕ → ℝ) := ∀ j ≤ n, 0 ≤ f j

theorem flip_nn (h : Nonneg n f) : Nonneg n (turn n f) :=
  fun _ _ => h _ (Nat.sub_le _ _)

theorem tail_next (f : ℕ → ℝ) (hj : j<n) :
    tail n j f = f j + tail n (j+1) f := by
  unfold tail
  have h : n-j = n-(j+1)+1 := by omega
  rw [sum_range_succ' (fun s => f (j+s)) (n-j),h,add_comm]
  simp only [Nat.add_zero]
  apply congrArg (f j + ·)
  exact sum_congr rfl fun i _ => congrArg f (by omega)

theorem tail_reverse (f : ℕ → ℝ) (hj : j≤n) :
    tail n (n-j) (turn n f) = ∑ s ∈ range (j+1), f s := by
  rw [tail,show n-(n-j)=j by omega]
  apply sum_bij (fun i _ => j-i)
  · intro i _
    exact mem_range.mpr (by omega)
  · intro i hi k hk eq
    have := mem_range.mp hi
    have := mem_range.mp hk
    omega
  · intro i hi
    have := mem_range.mp hi
    exact ⟨j-i,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    have := mem_range.mp hi
    change f (n-(n-j+i))=f (j-i)
    exact congrArg f (by omega)

theorem tails_join (f : ℕ → ℝ) (hj : j<n) :
    total n f = tail n (n-j) (turn n f) + tail n (j+1) f := by
  rw [tail_reverse f hj.le,total,show n+1 = (j+1)+(n-(j+1)+1) by omega]
  rw [sum_range_add]
  rfl

theorem tails_touch (f : ℕ → ℝ) (hj : j<n) :
    total n f + f j = tail n j f + tail n (n-j) (turn n f) := by
  rw [tails_join f hj,tail_next f hj]
  ring

theorem mirror_major (ha : Minor n a c f) : Major n c a (turn n f) := by
  intro j hj
  have h := ha (n-(j+1)) (by omega)
  rw [stepNum,stepDen,show n-(j+1)+1=n-j by omega,show n-(n-(j+1))=j+1 by omega] at h
  exact h

theorem mirror_minor (ha : Major n a c f) : Minor n c a (turn n f) := by
  intro j hj
  have h := ha (n-(j+1)) (by omega)
  rw [stepNum,stepDen,show n-(j+1)+1=n-j by omega,show n-(n-(j+1))=j+1 by omega] at h
  exact h

theorem decreasing (ha : 0<a) (hc : 0<c) (h : Major n a c f) (hn : Nonneg n f)
    (hj : mode n a c ≤ j) {k : ℕ} (hk : j≤k) (hu : k≤n) :
    f k ≤ f j := by
  induction k with
  | zero => rw [show j=0 by omega]
  | succ k ih =>
    by_cases hle : j≤k
    · have he : stepNum n a k ≤ stepDen c k := by
        apply le_of_not_ge
        intro he
        have hz : k+1 ≤ mode n a c :=
          (Nat.le_div_iff_mul_le (by omega : 0<a+c)).mpr ((step_equiv hu).mp he)
        omega
      refine le_trans ?_ (ih hle (by omega))
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<stepDen c k by exact_mod_cast den_pos hc k)
      exact (h k hu).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast he) (hn k (by omega)))
    rw [show j=k+1 by omega]

theorem tail_max (ha : 0<a) (hc : 0<c) (h : Major n a c f) (hn : Nonneg n f)
    (hj : mode n a c ≤ j) (hu : j≤n) :
    tail n j f ≤ ((n+1:ℕ):ℝ)*f j := by
  calc
    _ ≤ ∑ _ ∈ range (n-j+1), f j := by
      unfold tail
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact decreasing ha hc h hn hj (by omega) (by omega)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (hn j hu)

def up (n a c U : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => U*(n+1)
  | t+1, j => U + ((n-j)*a*(up n a c U t (j+1)) + (j+1)*c-1)/((j+1)*c)

def low (n a c U : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, j => U + ((n-j)*a*(low n a c U t (j+1)))/((j+1)*c)

theorem upper_tail (ha : 0<a) (hc : 0<c) (hf : Major n a c f) (hn : Nonneg n f)
    (hj : mode n a c ≤ j+t) (hu : j+t ≤ n) (U : ℕ) :
    (U:ℝ)*tail n j f ≤ (up n a c U t j : ℝ)*f j := by
  induction t generalizing j with
  | zero =>
    rw [up,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (tail_max ha hc hf hn (by omega) (by omega))
      (Nat.cast_nonneg _)
  | succ t ih =>
    have hj' : j<n := by omega
    let A := up n a c U t (j+1)
    let D := stepDen c j
    let V := stepNum n a j
    let C := (V*A+D-1)/D
    have h0 := den_pos hc j
    have hr : (V:ℝ)*(A:ℝ) ≤ (C:ℝ)*(D:ℝ) := by
      exact_mod_cast (show V*A ≤ C*D from ceil_product (V*A) h0)
    have hi : (U:ℝ)*tail n (j+1) f ≤ (A:ℝ)*f (j+1) := ih (j:=j+1) (by omega) (by omega)
    have hh : (A:ℝ)*f (j+1) ≤ (C:ℝ)*f j := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<D by exact_mod_cast h0)
      have he : f (j+1)*(D:ℝ) ≤ f j*(V:ℝ) := hf j hj'
      linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) A),
        mul_le_mul_of_nonneg_right hr (hn j hj'.le)]
    rw [tail_next f hj',mul_add,up]
    change _ ≤ ((U+C:ℕ):ℝ)*f j
    rw [Nat.cast_add,add_mul]
    exact add_le_add le_rfl (hi.trans hh)

theorem lower_tail (hc : 0<c) (hf : Minor n a c f) (hn : Nonneg n f)
    (hu : j+t ≤ n) (U : ℕ) :
    (low n a c U t j : ℝ)*f j ≤ (U:ℝ)*tail n j f := by
  induction t generalizing j with
  | zero =>
    rw [low,Nat.cast_zero,zero_mul]
    apply mul_nonneg (Nat.cast_nonneg _)
    unfold tail
    exact sum_nonneg (fun k hk => hn (j+k) (by have := mem_range.mp hk;omega))
  | succ t ih =>
    have hj' : j<n := by omega
    let A := low n a c U t (j+1)
    let D := stepDen c j
    let V := stepNum n a j
    let C := V*A/D
    have h0 := den_pos hc j
    have hr : (C:ℝ)*(D:ℝ) ≤ (V:ℝ)*(A:ℝ) := by
      exact_mod_cast (show C*D ≤ V*A from floor_product _ _)
    have hi : (A:ℝ)*f (j+1) ≤ (U:ℝ)*tail n (j+1) f := ih (j:=j+1) (by omega)
    have hh : (C:ℝ)*f j ≤ (A:ℝ)*f (j+1) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<D by exact_mod_cast h0)
      have he : f j*(V:ℝ) ≤ f (j+1)*(D:ℝ) := hf j hj'
      linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) A),
        mul_le_mul_of_nonneg_right hr (hn j hj'.le)]
    rw [tail_next f hj',mul_add,low]
    change ((U+C:ℕ):ℝ)*f j ≤ _
    rw [Nat.cast_add,add_mul]
    exact add_le_add le_rfl (hh.trans hi)

/-! Probabilities and adjacent tests. Each site encodes the two
Bernoulli numerators a and c, followed by an unnormalised prior weight. -/

structure Site where
  a : ℕ
  c : ℕ
  w : ℕ

def Site.x (s : Site) := rate s.a s.c

def Fits (n t j : ℕ) (s : Site) :=
  0<s.a ∧ 0<s.c ∧ j+1+t ≤ n ∧ t ≤ j ∧
  mode n s.a s.c ≤ j+t ∧ mode n s.c s.a ≤ n-j+t

def atom (n : ℕ) (s : Site) (j : ℕ) : ℝ := (s.w:ℝ) * pointMass n s.a s.c j

def reciprocal (n U t j : ℕ) (s : Site) : ℕ :=
  up n s.a s.c U t j + up n s.c s.a U t (n-j) - U

theorem reciprocal_bound {s : Site} (fits : Fits n t j s) (U : ℕ) :
    (U:ℝ) ≤ (reciprocal n U t j s : ℝ) * pointMass n s.a s.c j := by
  obtain ⟨ha,hc,hj,hl,h1,h2⟩ := fits
  let P := pointMass n s.a s.c
  let V := up n s.a s.c U t j
  let W := up n s.c s.a U t (n-j)
  have hn : j < n := by omega
  have hi : Nonneg n P := fun _ hi => (pm_pos ha hc hi).le
  have hm : Major n s.a s.c P := fun _ hi => (ratio_identity ha hc hi).le
  have hk : Minor n s.a s.c P := fun _ hi => (ratio_identity ha hc hi).ge
  have e1 : (U:ℝ) * tail n j P ≤ (V:ℝ) * P j :=
    upper_tail ha hc hm hi h1 (by omega) U
  have e2 := upper_tail hc ha (mirror_major hk) (flip_nn hi) h2 (by omega) U
  have e3 : turn n P (n-j)=P j := by rw [turn, Nat.sub_sub_self hn.le]
  rw [e3] at e2
  change (U:ℝ)*tail n (n-j) (turn n P) ≤ (W:ℝ)*P j at e2
  have sum : total n P = 1 := mass_sum n _
  have e0 : (U:ℝ)*(1 + P j) ≤ ((V:ℝ)+W)*P j := by
    have e := tails_touch P hn
    rw [sum] at e
    rw [e,mul_add,add_mul]
    exact add_le_add e1 e2
  have e : (U:ℝ) ≤ ((V:ℝ)+W-U)*P j := by linarith only [e0]
  have hnat : V+W ≤ (V+W-U)+U := by omega
  have sub : (V:ℝ)+W-U ≤ ((V+W-U:ℕ):ℝ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast hnat
  exact e.trans (mul_le_mul_of_nonneg_right sub (hi _ hn.le))

def leftAtom (U Z : ℕ) (s : Site) := s.w * U * U / Z
def rightAtom (n U j Z : ℕ) (s : Site) :=
  s.w * U * (U * stepNum n s.a j) / (Z * stepDen s.c j)

theorem floor_bound {D N : ℕ} {x : ℝ} (hd : 0<D)
    (hk : (N:ℝ) ≤ (D:ℝ)*x) (w U : ℕ) :
    ((w*U*N/D:ℕ):ℝ) ≤ (U:ℝ)*((w:ℝ)*x) := by
  have hf : ((w*U*N/D:ℕ):ℝ)*(D:ℝ) ≤ (w:ℝ)*U*N := by
    exact_mod_cast floor_product (w*U*N) D
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<D by positivity)
  linarith only [hf,mul_le_mul_of_nonneg_left hk (show (0:ℝ) ≤ (w:ℝ)*U by positivity)]

theorem anchors {s : Site} {Z : ℕ} (hU : 0<U) (fits : Fits n t j s)
    (hZ : reciprocal n U t j s = Z) :
    (leftAtom U Z s : ℝ) ≤ (U:ℝ)*atom n s j ∧
    (rightAtom n U j Z s : ℝ) ≤ (U:ℝ)*atom n s (j+1) := by
  have h := reciprocal_bound fits U
  rw [hZ] at h
  have hp : 0<Z := by
    by_contra! hz
    rw [show Z=0 by omega,Nat.cast_zero,zero_mul] at h
    exact not_le_of_gt (show (0:ℝ)<U by positivity) h
  have hj := fits.2.2.1
  have hh := ratio_identity fits.1 fits.2.1 (show j<n by omega)
  have hs : ((U * stepNum n s.a j : ℕ):ℝ) ≤
      ((Z * stepDen s.c j : ℕ):ℝ) * pointMass n s.a s.c (j+1) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right h
      (Nat.cast_nonneg (α:=ℝ) (stepNum n s.a j)),
      congrArg (fun x : ℝ => (Z:ℝ)*x) hh]
  exact ⟨floor_bound hp h s.w U,
    floor_bound (Nat.mul_pos hp (den_pos fits.2.1 j)) hs s.w U⟩

def meets (n : ℕ) (s z : Site) (j : ℕ) := min (atom n s j) (atom n z j)

theorem atom_nn {s : Site} (ha : 0<s.a) (hc : 0<s.c) (n : ℕ) :
    Nonneg n (atom n s) :=
  fun _ hj => mul_nonneg (Nat.cast_nonneg _) (pm_pos ha hc hj).le

theorem atom_ratio {s : Site} (ha : 0<s.a) (hc : 0<s.c) (hj : j<n) :
    atom n s (j+1)*((j+1:ℕ):ℝ)*(s.c:ℝ) = atom n s j*((n-j:ℕ):ℝ)*(s.a:ℝ) := by
  have h := ratio_identity ha hc hj
  rw [stepDen,stepNum,Nat.cast_mul,Nat.cast_mul] at h
  unfold atom
  linarith only [congrArg (fun x : ℝ => (s.w:ℝ)*x) h]

theorem atom_minor {s : Site} (ha : 0<s.a) (hc : 0<s.c) (h : a*s.c ≤ c*s.a) (n : ℕ) :
    Minor n a c (atom n s) := by
  intro j hj
  have e : (a:ℝ)*s.c ≤ (c:ℝ)*s.a := by exact_mod_cast h
  have h0 := atom_nn ha hc n j hj.le
  rw [stepNum,stepDen,Nat.cast_mul,Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<s.c by positivity)
  linarith only [mul_le_mul_of_nonneg_left e
    (show (0:ℝ) ≤ atom n s j * ((n-j:ℕ):ℝ) by positivity),
    congrArg (fun x : ℝ => (c:ℝ)*x) (atom_ratio ha hc hj)]

theorem atom_major {s : Site} (ha : 0<s.a) (hc : 0<s.c) (h : c*s.a ≤ a*s.c) (n : ℕ) :
    Major n a c (atom n s) := by
  intro j hj
  have e : (c:ℝ)*s.a ≤ (a:ℝ)*s.c := by exact_mod_cast h
  have h0 := atom_nn ha hc n j hj.le
  rw [stepNum,stepDen,Nat.cast_mul,Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<s.c by positivity)
  linarith only [mul_le_mul_of_nonneg_left e
    (show (0:ℝ) ≤ atom n s j * ((n-j:ℕ):ℝ) by positivity),
    congrArg (fun x : ℝ => (c:ℝ)*x) (atom_ratio ha hc hj)]

theorem minimum_minor (hf : Minor n a c f) (hg : Minor n a c g) :
    Minor n a c (fun k => min (f k) (g k)) := by
  intro k hk
  rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg _),min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact min_le_min (hf k hk) (hg k hk)

theorem minimum_major (hf : Major n a c f) (hg : Major n a c g) :
    Major n a c (fun k => min (f k) (g k)) := by
  intro k hk
  rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg _),min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact min_le_min (hf k hk) (hg k hk)

end

section
variable {n t j a c m U : ℕ}
/-! Integer data for an edge of the path. Each record supplies a pivot,
two reciprocal bounds and two outward sums. The reader recomputes all
four integers by the directed recurrences. -/

structure Edge where
  pivot : ℕ
  H : ℕ
  K : ℕ
  L : ℕ
  R : ℕ

def numerator (s : Site) : ℕ :=
  16^64 * (s.a^124 * ((s.a+s.c)^2-s.a^2)^4 + s.c^124 * ((s.a+s.c)^2-s.c^2)^4)

def denominator (s : Site) : ℕ := 15^60*(s.a+s.c)^132

def checked (n U t : ℕ) (s z : Site) (e : Edge) : Prop :=
  Fits n t e.pivot s ∧ Fits n t e.pivot z ∧
  s.a*z.c ≤ s.c*z.a ∧
  reciprocal n U t e.pivot s = e.H ∧ reciprocal n U t e.pivot z = e.K ∧
  low n z.c z.a U t (n-e.pivot) = e.L ∧ low n s.a s.c U t (e.pivot+1) = e.R ∧
  denominator s = denominator z ∧
  50*numerator s + denominator s < 50*numerator z

def score (n U : ℕ) (s z : Site) (e : Edge) : ℕ :=
  min (leftAtom U e.H s) (leftAtom U e.K z) * e.L +
  min (rightAtom n U e.pivot e.H s) (rightAtom n U e.pivot e.K z) * e.R

def natTotal (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => natTotal f r + f r

def scoreSum (n U m : ℕ) (S : ℕ → Site) (E : ℕ → Edge) :=
  natTotal (fun i => score n U (S i) (S (i+1)) (E i)) m

def weightSum (m : ℕ) (S : ℕ → Site) := natTotal (fun i => (S i).w) (m+1)

/-- Each edge has its own pivot. Below this pivot we use the larger
success rate to bound the reversed likelihood ratios, and above it
we use the smaller success rate in the forward direction. -/
theorem edge_lower {s z : Site} {e : Edge} (hU : 0<U)
    (he : checked n U t s z e) :
    (score n U s z e : ℝ) ≤ (U:ℝ)^2 * total n (meets n s z) := by
  obtain ⟨hs,hz,horder,hleft,hright,hlo,hhi,_⟩ := he
  let i := e.pivot
  let f := meets n s z
  have h1 := hs.1
  have h2 := hs.2.1
  have h3 := hz.1
  have h4 := hz.2.1
  have ht : i+1+t ≤ n := hs.2.2.1
  have ht' : t ≤ i := hs.2.2.2.1
  have hi : i<n := by omega
  have n1 := atom_nn (s:=s) h1 h2 n
  have n2 := atom_nn (s:=z) h3 h4 n
  have hn : Nonneg n f := fun k hk => le_min (n1 k hk) (n2 k hk)
  have left : Major n z.a z.c f := minimum_major
    (atom_major (s:=s) h1 h2 (by rw [Nat.mul_comm z.c,Nat.mul_comm z.a]; exact horder) n)
    (atom_major (s:=z) h3 h4 (by rw [Nat.mul_comm]) n)
  have right : Minor n s.a s.c f := minimum_minor
    (atom_minor (s:=s) h1 h2 (by rw [Nat.mul_comm]) n)
    (atom_minor (s:=z) h3 h4 horder n)
  obtain ⟨a0,a1⟩ := anchors hU hs hleft
  obtain ⟨b0,b1⟩ := anchors hU hz hright
  let X := min (leftAtom U e.H s) (leftAtom U e.K z)
  let Y := min (rightAtom n U i e.H s) (rightAtom n U i e.K z)
  have h0 : (X:ℝ) ≤ (U:ℝ) * f i := by
    unfold X f meets
    rw [Nat.cast_min,mul_min_of_nonneg _ _ (Nat.cast_nonneg U)]
    exact min_le_min a0 b0
  have h1' : (Y:ℝ) ≤ (U:ℝ) * f (i+1) := by
    unfold Y f meets
    rw [Nat.cast_min,mul_min_of_nonneg _ _ (Nat.cast_nonneg U)]
    exact min_le_min a1 b1
  have hl := lower_tail h3 (mirror_minor left) (flip_nn hn)
    (show n-e.pivot+t ≤ n by change n-i+t≤n;omega) U
  have hr := lower_tail h2 right hn (show e.pivot+1+t ≤ n from ht) U
  rw [hlo, show turn n f (n-e.pivot)=f i by rw [turn,Nat.sub_sub_self hi.le]] at hl
  rw [hhi] at hr
  change ((X*e.L+Y*e.R:ℕ):ℝ) ≤ (U:ℝ)^2 * total n f
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,tails_join f hi]
  change (e.L:ℝ) * f i ≤ (U:ℝ) * tail n (n-i) (turn n f) at hl
  change (e.R:ℝ) * f (i+1) ≤ (U:ℝ) * tail n (i+1) f at hr
  linarith only [mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α:=ℝ) e.L),
    mul_le_mul_of_nonneg_right h1' (Nat.cast_nonneg (α:=ℝ) e.R),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) U),
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) U)]

theorem sum_nat (f : ℕ → ℕ) (m : ℕ) :
    (natTotal f m : ℝ) = ∑ i ∈ range m, (f i : ℝ) := by
  induction m with
  | zero => simp [natTotal]
  | succ m ih => rw [natTotal,Nat.cast_add,ih,sum_range_succ]

def prior (S : ℕ → Site) (i : ℕ) := ((S i).w : ℝ)
def coin (S : ℕ → Site) (i : ℕ) := (S i).x

theorem sum_votes (S : ℕ → Site) (m : ℕ) :
    (weightSum m S : ℝ) = ∑ i ∈ range (m+1), prior S i := sum_nat _ _

theorem edges_sum (S : ℕ → Site) (m n : ℕ) :
    ∑ i ∈ range m, total n (meets n (S i) (S (i+1))) =
      bound n m (coin S) (prior S) := by
  unfold total
  rw [sum_comm]
  rfl

theorem path_lower {S : ℕ → Site} {E : ℕ → Edge}
    (hU : 0<U) (valid : ∀ i<m, checked n U t (S i) (S (i+1)) (E i)) :
    (scoreSum n U m S E : ℝ) ≤ (U:ℝ)^2 * bound n m (coin S) (prior S) := by
  rw [scoreSum,sum_nat,←edges_sum,mul_sum]
  exact sum_le_sum fun i hi => edge_lower hU (valid i (mem_range.mp hi))

/-! Spectral target at width four and local degree sixteen. -/

def wave (x : ℝ) := x^124 * (1-x^2)^4

def spectral (x : ℝ) := (16^64/15^60) * (wave x + wave (1-x))

theorem wave_ratio {x D : ℝ} (h : 0<D) :
    wave (x/D) = x^124 * (D^2-x^2)^4 / D^132 := by
  have e : 1 - x^2/D^2 = (D^2-x^2)/D^2 := by
    rw [sub_div,div_self (by positivity)]
  rw [wave,div_pow,div_pow,e,div_pow,div_mul_div_comm,←pow_mul,←pow_add]

theorem spectral_ratio (s : Site) (ha : 0<s.a) (hc : 0<s.c) :
    spectral s.x = (numerator s : ℝ) / (denominator s : ℝ) := by
  have hi : s.a^2 ≤ (s.a+s.c)^2 :=
    Nat.pow_le_pow_left (by omega) _
  have hj : s.c^2 ≤ (s.a+s.c)^2 :=
    Nat.pow_le_pow_left (by omega) _
  have hk : 0 < (s.a:ℝ)+s.c := by positivity
  rw [spectral,Site.x,rate_compl ha hc,rate,wave_ratio hk,wave_ratio hk,numerator,denominator]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hi,Nat.cast_sub hj,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [←add_div,div_mul_div_comm]

theorem spectral_gap {s z : Site} {e : Edge} (he : checked n U t s z e) :
    2*(1/100:ℝ) < spectral z.x - spectral s.x := by
  obtain ⟨hs,hz,_,_,_,_,_,hd,hg⟩ := he
  have pos : (0:ℝ)<denominator s := by
    have := hs.1
    unfold denominator
    positivity
  have h : 50*(numerator s:ℝ)+denominator s < 50*(numerator z:ℝ) := by
    exact_mod_cast hg
  rw [spectral_ratio z hz.1 hz.2.1,spectral_ratio s hs.1 hs.2.1,←hd,←sub_div]
  apply (lt_div_iff₀ pos).mpr
  linarith only [h]

def values (S : ℕ → Site) (i : ℕ) := spectral (S i).x

theorem valid_coins {S : ℕ → Site} {E : ℕ → Edge}
    (hm : 0<m) (valid : ∀ i<m, checked n U t (S i) (S (i+1)) (E i)) :
    ∀ i ≤ m, coin S i ∈ Set.Icc (0:ℝ) 1 := by
  intro i hi
  have hp : 0<(S i).a ∧ 0<(S i).c := by
    rcases hi.eq_or_lt with h|h
    · have hs := (valid (m-1) (by omega)).2.1
      rw [show m-1+1 = i by omega] at hs
      exact ⟨hs.1,hs.2.1⟩
    have hs := (valid i h).1
    exact ⟨hs.1,hs.2.1⟩
  have hh := rate_pos hp.1 hp.2
  exact ⟨hh.1.le,hh.2.le⟩

theorem score_bayes (R : Rule) {S : ℕ → Site} {E : ℕ → Edge} (hU : 0<U)
    (hm : 0<m) (valid : ∀ i<m, checked n U t (S i) (S (i+1)) (E i)) :
    (scoreSum n U m S E : ℝ) ≤
      (U:ℝ)^2 * ∑ i ∈ range (m+1), prior S i * loss R n (coin S i) (values S i) (1/100) :=
  (path_lower hU valid).trans (mul_le_mul_of_nonneg_left
    (bayes_bound R n (valid_coins hm valid) (fun _ _ => Nat.cast_nonneg _)
      (fun i hi => spectral_gap (valid i hi)) (by norm_num)) (sq_nonneg _))

theorem witness_ratio (R : Rule) {S : ℕ → Site} {E : ℕ → Edge} (hU : 0<U)
    (hm : 0<m) (valid : ∀ i<m, checked n U t (S i) (S (i+1)) (E i))
    {X Y : ℕ} (hY : 0<Y)
    (hx : Y * scoreSum n U m S E = X * U^2 * weightSum m S) :
    (X:ℝ)/Y * (∑ i ∈ range (m+1), prior S i) ≤
      ∑ i ∈ range (m+1), prior S i * loss R n (coin S i) (values S i) (1/100) := by
  have h : (Y:ℝ)*(scoreSum n U m S E:ℝ) = (X:ℝ)*(U:ℝ)^2*(weightSum m S:ℝ) := by
    exact_mod_cast hx
  rw [←sum_votes,div_mul_eq_mul_div]
  apply (div_le_iff₀ (show (0:ℝ)<Y by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(U:ℝ)^2 by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left (score_bayes R hU hm valid)
    (Nat.cast_nonneg (α:=ℝ) Y)]

theorem reject_uniform {m : ℕ} (w b : ℕ → ℝ) {u v : ℝ}
    (hw : ∀ i≤m, 0 ≤ w i) (hp : 0 < ∑ i ∈ range (m+1), w i)
    (hv : v<u) (h : u * (∑ i ∈ range (m+1), w i) ≤ ∑ i ∈ range (m+1), w i * b i) :
    ∃ i≤m, v<b i := by
  by_contra! he
  have hu := mul_lt_mul_of_pos_right hv hp
  refine not_le_of_gt (hu.trans_le h) ?_
  rw [mul_comm, sum_mul]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (he i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (hw i (Nat.le_of_lt_succ (mem_range.mp hi)))

end

section
variable {n m : ℕ}
/-! Matrix form of the lower bound. A finite test may use any
positive semidefinite effects with sum at most the identity.
In particular, they need not be diagonal. -/

open scoped ComplexOrder

abbrev Word (n : ℕ) := ↥(words n)
abbrev Operator (n : ℕ) := Matrix (Word n) (Word n) ℂ

def state (n : ℕ) (x : ℝ) : Operator n :=
  Matrix.diagonal (fun A : Word n => (perWord n A.val.card x : ℂ))

theorem sum_word (n : ℕ) (f : Finset ℕ → ℝ) :
    (∑ A : Word n, f A.val) = ∑ A ∈ words n, f A := by
  exact sum_attach (words n) f

theorem sum_likelihood (n : ℕ) (x : ℝ) :
    ∑ A : Word n, perWord n A.val.card x = 1 :=
  (sum_word n (fun A => perWord n A.card x)).trans (word_sum n x)

theorem state_positive (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (state n x).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨perWord_nn n i.val.card hx, rfl⟩

theorem state_trace (n : ℕ) (x : ℝ) : Matrix.trace (state n x) = 1 := by
  have h := congrArg (fun r : ℝ => (r:ℂ)) (sum_likelihood n x)
  simpa [state,Matrix.trace] using h

theorem diagonal_positive {M : Operator n} (h : M.PosSemidef) (A : Word n) :
    0 ≤ (M A A).re := by
  have he : star (Pi.single A (1:ℂ) : Word n → ℂ) = (Pi.single A (1:ℂ) : Word n → ℂ) := by
    funext i
    by_cases e : i=A
    · subst i
      simp
    · simp [Pi.single_eq_of_ne e]
  have hd := h.2 (Pi.single A 1)
  rw [he] at hd
  have pos : 0 ≤ M A A := by simpa using hd
  exact (Complex.nonneg_iff.mp pos).1

structure Decision (n m : ℕ) where
  effect : ℕ → Operator n
  pos : ∀ i≤m, (effect i).PosSemidef
  residual : (1 - ∑ i ∈ range (m+1), effect i).PosSemidef

theorem diagonal_budget (D : Decision n m) (A : Word n) :
    ∑ i ∈ range (m+1), (D.effect i A A).re ≤ 1 := by
  have h := diagonal_positive D.residual A
  simpa [Matrix.sum_apply,Complex.re_sum] using h

theorem trace_identity (x : ℝ) (E : Operator n) :
    (Matrix.trace (state n x * E)).re =
    ∑ A : Word n, perWord n A.val.card x * (E A A).re := by
  simp [Matrix.trace,state,Complex.re_sum,Matrix.diagonal_mul,Complex.mul_re]

def miss (D : Decision n m) (x : ℝ) (i : ℕ) :=
  1 - (Matrix.trace (state n x * D.effect i)).re

theorem diagonal_loss (D : Decision n m) (x : ℝ) (i : ℕ) :
    miss D x i = ∑ A : Word n, perWord n A.val.card x * (1-(D.effect i A A).re) := by
  rw [miss,trace_identity]
  simp only [mul_sub,mul_one,sum_sub_distrib,sum_likelihood]

/-- The bound holds for arbitrary joint effects on the word space.
Their diagonal entries give a randomized decision for each word. -/
theorem test_bound (D : Decision n m) {p w : ℕ → ℝ}
    (hp : ∀ i≤m, p i ∈ Set.Icc (0:ℝ) 1) (hw : ∀ i≤m, 0 ≤ w i) :
    bound n m p w ≤ ∑ i ∈ range (m+1), w i * miss D (p i) i := by
  rw [←collapse]
  rw [←sum_word n (fun A => overlap m (fun i => w i * perWord n A.card (p i)))]
  simp only [diagonal_loss,mul_sum,←mul_assoc]
  rw [sum_comm (s:=range (m+1))]
  refine sum_le_sum fun A _ => ?_
  exact path_failure (fun i hi => mul_nonneg (hw i hi)
    (perWord_nn n A.val.card (hp i hi))) (fun i hi => diagonal_positive (D.pos i hi) A)
    (diagonal_budget D A)

/-! Entrywise product formula for independent diagonal qubits. -/

def entry (x : ℝ) (A B : Word n) (k : ℕ) : ℂ :=
  if k ∈ A.val then (if k ∈ B.val then (x:ℂ) else 0)
  else if k ∈ B.val then 0 else ((1-x:ℝ):ℂ)

theorem state_entry (x : ℝ) (A B : Word n) :
    state n x A B = ∏ k ∈ range n, entry x A B k := by
  classical
  have ha : A.val ⊆ range n := mem_powerset.mp A.property
  have hb : B.val ⊆ range n := mem_powerset.mp B.property
  by_cases h : A=B
  · subst B
    have hd : Disjoint A.val (range n \ A.val) :=
      Finset.disjoint_left.mpr fun _ hi h' => (mem_sdiff.mp h').2 hi
    have hu : A.val ∪ (range n \ A.val) = range n := by
      ext k
      rw [mem_union,mem_sdiff]
      exact ⟨fun hk => hk.elim (fun z => ha z) And.left,
        fun hk => by by_cases hka : k ∈ A.val
                     · exact Or.inl hka
                     · exact Or.inr ⟨hk,hka⟩⟩
    have h₁ : ∏ k ∈ A.val, entry x A A k = (x:ℂ)^A.val.card := by
      refine Eq.trans (prod_congr rfl (g:=fun _ => (x:ℂ)) fun i hi => ?_) (prod_const _)
      simp [entry,hi]
    have h₂ : ∏ k ∈ range n \ A.val, entry x A A k =
        ((1-x:ℝ):ℂ)^(n-A.val.card) := by
      refine Eq.trans (prod_congr rfl (g:=fun _ => ((1-x:ℝ):ℂ)) fun i hi => ?_) ?_
      · simp [entry,(mem_sdiff.mp hi).2]
      rw [prod_const,card_sdiff ha,card_range]
    rw [state,Matrix.diagonal_apply_eq,←hu,prod_union hd,h₁,h₂]
    simp [perWord]
  have hex : ∃ k ∈ range n, entry x A B k = 0 := by
    by_contra! hne
    apply h
    apply Subtype.ext
    ext k
    constructor
    · intro hk
      by_contra h'
      exact hne k (ha hk) (by simp [entry,hk,h'])
    intro hk
    by_contra h'
    exact hne k (hb hk) (by simp [entry,hk,h'])
  obtain ⟨k,hk,h0⟩ := hex
  rw [state,Matrix.diagonal_apply_ne _ h,prod_eq_zero hk h0]

/-! Finite additivity on Borel sets suffices for the reduction to effects. -/

structure Observable (n : ℕ) where
  event : Set ℝ → Operator n
  pos : ∀ A, MeasurableSet A → (event A).PosSemidef
  complete : event Set.univ = 1
  join : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
    event (A ∪ B) = event A + event B

theorem complement_event (O : Observable n) {A : Set ℝ} (ha : MeasurableSet A) :
    O.event Aᶜ = 1 - O.event A := by
  have h := O.join A Aᶜ ha ha.compl disjoint_compl_right
  rw [Set.union_compl_self,O.complete] at h
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact h.symm

theorem finite_union (O : Observable n) {f : ℕ → Set ℝ} (hf : ∀ i, MeasurableSet (f i))
    (S : Finset ℕ) (hd : Set.PairwiseDisjoint (↑S : Set ℕ) f) :
    MeasurableSet (⋃ i ∈ S, f i) ∧
    O.event (⋃ i ∈ S, f i) = ∑ i ∈ S, O.event (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    have he := complement_event O (A:=Set.univ) MeasurableSet.univ
    simp [O.complete] at he
    simp [he]
  | @insert i S hi ih =>
    have hp : Set.PairwiseDisjoint (↑S : Set ℕ) f := by
      intro j hj k hk hne
      exact hd (mem_insert_of_mem hj) (mem_insert_of_mem hk) hne
    obtain ⟨hm,hs⟩ := ih hp
    have hd' : Disjoint (f i) (⋃ j ∈ S, f j) := by
      apply Set.disjoint_left.mpr
      intro z hzi hz
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hj,hzj⟩ := Set.mem_iUnion.mp hj
      have hne : i≠j := by intro h; subst j; exact hi hj
      exact Set.disjoint_left.mp (hd (mem_insert_self _ _) (mem_insert_of_mem hj) hne) hzi hzj
    have hsum : (⋃ j ∈ insert i S, f j) = f i ∪ (⋃ j ∈ S, f j) := by
      ext z
      simp
    rw [hsum,sum_insert hi,O.join _ _ (hf i) hm hd',hs]
    exact ⟨(hf i).union hm,rfl⟩

def reduceTest (O : Observable n) {t : ℕ → ℝ} {ε : ℝ}
    (ht : Spaced m t ε) (he : 0≤ε) : Decision n m where
  effect := fun i => O.event (window (t i) ε)
  pos := fun i _ => O.pos _ measurableSet_Icc
  residual := by
    obtain ⟨hm,hs⟩ := finite_union O (f:=fun i => window (t i) ε)
        (fun _ => measurableSet_Icc) _ (windows_disjoint ht he)
    rw [←hs,←complement_event O hm]
    exact O.pos _ hm.compl

def testingLoss (O : Observable n) (x a ε : ℝ) :=
  (Matrix.trace (state n x * O.event {z : ℝ | ε < |z-a|})).re

theorem exact_reduction (O : Observable n) {t : ℕ → ℝ} {ε : ℝ}
    (ht : Spaced m t ε) (he : 0≤ε) (x : ℝ) (i : ℕ) :
    testingLoss O x (t i) ε = miss (reduceTest O ht he) x i := by
  rw [testingLoss,←window_compl,complement_event O (show MeasurableSet (window (t i) ε)
    from measurableSet_Icc),Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,state_trace]
  simp [miss,reduceTest]

end

section
variable {n m : ℕ}
/-! Refining a word by one extra bit can only decrease
the overlap lower bound. This proves exclusion at every
smaller sample count without any model of discarding registers. -/

theorem path_superadd (m : ℕ) (f g : ℕ → ℝ) :
    overlap m f + overlap m g ≤ overlap m (fun i => f i + g i) := by
  unfold overlap
  rw [←sum_add_distrib]
  exact sum_le_sum fun _ _ =>
    le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
      (add_le_add (min_le_right _ _) (min_le_right _ _))

theorem one_bit (n j : ℕ) (x : ℝ) (hj : j≤n) :
    perWord (n+1) j x + perWord (n+1) (j+1) x = perWord n j x := by
  unfold perWord
  rw [show n+1-(j+1)=n-j by omega,show n+1-j=n-j+1 by omega,
    pow_succ (1-x) (n-j),pow_succ x j]
  ring

theorem additional_bit (n m : ℕ) (p w : ℕ → ℝ) :
    bound (n+1) m p w ≤ bound n m p w := by
  rw [←collapse,←collapse,words,words,range_succ,sum_powerset_insert (not_mem_range_self),
    ←sum_add_distrib]
  apply sum_le_sum
  intro A hA
  have h := mem_powerset.mp hA
  have h0 : n ∉ A := fun hn => not_mem_range_self (h hn)
  have hc := card_le_card h
  rw [card_range] at hc
  rw [card_insert_of_not_mem h0]
  refine le_trans (path_superadd m _ _) ?_
  apply overlap_mono
  intro i _
  rw [←mul_add,one_bit _ _ _ hc]

theorem samples_mono {n N : ℕ} (hn : n≤N) (m : ℕ) (p w : ℕ → ℝ) :
    bound N m p w ≤ bound n m p w := by
  induction N with
  | zero => rw [show n=0 by omega]
  | succ k ih =>
    by_cases h : n ≤ k
    · exact (additional_bit k m p w).trans (ih h)
    rw [show n=k+1 by omega]

/-! The two-by-two operator and its response. -/

open scoped ComplexOrder

def qubit (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i=0 then ((1-x:ℝ):ℂ) else (x:ℂ))

theorem qubit_density {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (qubit x).PosSemidef ∧ Matrix.trace (qubit x) = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ if i=0 then ((1-x:ℝ):ℂ) else (x:ℂ)
    split
    · exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hx.2,rfl⟩
    · exact Complex.nonneg_iff.mpr ⟨hx.1,rfl⟩
  simp [qubit,Matrix.trace_diagonal,Fin.sum_univ_two]

def coord (A : Word n) (k : ℕ) : Fin 2 := if k ∈ A.val then 1 else 0

theorem qubit_entry (x : ℝ) (A B : Word n) (k : ℕ) :
    entry x A B k = qubit x (coord A k) (coord B k) := by
  by_cases g : k∈A.val <;> by_cases h : k∈B.val <;>
    simp [entry,qubit,coord,g,h,Matrix.diagonal_apply]

theorem tensor_coordinate (x : ℝ) (A B : Word n) :
    state n x A B = ∏ k ∈ range n, qubit x (coord A k) (coord B k) := by
  rw [state_entry]
  exact prod_congr rfl fun k _ => qubit_entry x A B k

def traceWindow (R : Matrix (Fin 2) (Fin 2) ℂ) :=
  (16^64/15^60:ℝ) * (Matrix.trace (R^124*(1-R^2)^4)).re

theorem target_qubit (x : ℝ) : traceWindow (qubit x) = spectral x := by
  unfold traceWindow qubit
  rw [Matrix.diagonal_pow,Matrix.diagonal_pow]
  rw [show (1:Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun _ => (1:ℂ))
    from Matrix.diagonal_one.symm]
  rw [Matrix.diagonal_sub,Matrix.diagonal_pow,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  have wave_real (y : ℝ) : (((y:ℂ)^124*(1-(y:ℂ)^2)^4)).re = wave y := by
    have h : ((wave y:ℝ):ℂ) = (y:ℂ)^124*(1-(y:ℂ)^2)^4 := by
      unfold wave
      simp [Complex.ofReal_pow]
    rw [←h,Complex.ofReal_re]
  simp only [Fin.sum_univ_two,Pi.pow_apply,
    if_true, show (1:Fin 2) ≠ 0 by decide,if_false,Complex.add_re,wave_real,spectral]
  rw [add_comm (wave (1-x))]

end

section
/-! The complete integer witness for the degree-16 window. -/

def copies : ℕ := 1692800
def unitScale : ℕ := 309485009821345068724781056
def depth : ℕ := 1792
def riskNum : ℕ := 2267917086853174665535697810846774435217874322759636597025003
def riskDen : ℕ := 45354820182364082114695049024917149059297120405625695943786496

def sites : ℕ → Site
  | 0 => ⟨14276907522581, 985723092477419, 1192232⟩
  | 1 => ⟨14659233171783, 985340766828217, 7393046⟩
  | 2 => ⟨15039266129059, 984960733870941, 29627739⟩
  | 3 => ⟨15417995902199, 984582004097801, 90528578⟩
  | 4 => ⟨15796362731669, 984203637268331, 219669318⟩
  | 5 => ⟨16175278169034, 983824721830966, 431211891⟩
  | 6 => ⟨16555643765591, 983444356234409, 692373701⟩
  | 7 => ⟨16938368949539, 983061631050461, 915443824⟩
  | 8 => ⟨17324389071383, 982675610928617, 1000000000⟩
  | 9 => ⟨17714684604831, 982285315395169, 902673252⟩
  | 10 => ⟨18110302604733, 981889697395267, 671357543⟩
  | 11 => ⟨18512381764455, 981487618235545, 408823186⟩
  | 12 => ⟨18922182827223, 981077817172777, 201758042⟩
  | 13 => ⟨19341126771705, 980658873228295, 79465395⟩
  | 14 => ⟨19770844257435, 980229155742565, 24398822⟩
  | 15 => ⟨20213241541146, 979786758458854, 5586067⟩
  | 16 => ⟨20670590937854, 979329409062146, 814371⟩
  | _ => ⟨0, 0, 0⟩

def edges : ℕ → Edge
  | 0 => ⟨24422, 464246179848608688549055348179, 2886278508299202803892359316575, 17101648505955360379139381872, 23336830998322009996146038099⟩
  | 1 => ⟨25082, 520403699804590384940206546076, 2086928430796375673495755429809, 18113153631599437881561381717, 23064856354623719893335380734⟩
  | 2 => ⟨25733, 552086465717823307328613735026, 1708016410476764066077119051887, 18907254639923399736230719716, 23102214504545455840332573899⟩
  | 3 => ⟨26382, 586917556956306538040901864270, 1444184322895449328434596868692, 19669203229057413020634369533, 23124604401403420131175161155⟩
  | 4 => ⟨27031, 628048928833173477632679235615, 1249351841076494280806539221039, 20412409290969168431399862891, 23111245084932953324804677466⟩
  | 5 => ⟨27682, 679964278541352354502442886606, 1096603931399705858829990438521, 21154885738243099669188101808, 23040697285110703254156177299⟩
  | 6 => ⟨28336, 740615972233776229755066171288, 981598728549661270560325205031, 21869201551810003674693670952, 22946166373390703912602164037⟩
  | 7 => ⟨28994, 806673199664855082632857281624, 900364237064258320404060966229, 22521782890013808711692496412, 22858370860502807794681417561⟩
  | 8 => ⟨29660, 903235504565526933454465603307, 822434642095495907903897407460, 23227282926783207773337046453, 22657539495750868662409865518⟩
  | 9 => ⟨30334, 1020798632085512165784732928550, 763031631381445325242519760495, 23895843863065868171362583753, 22435622743678194392057358382⟩
  | 10 => ⟨31018, 1167884096015450401666378466930, 717459067235365174191408996012, 24527801595873868396762946226, 22186016539458226009149399055⟩
  | 11 => ⟨31715, 1370965599793050301363672347667, 676954991550559873364157263021, 25169409622315689985050516274, 21866676971847433399798165689⟩
  | 12 => ⟨32426, 1630143676168489440684593363597, 649700959467721567890624147057, 25740300257024730506890623957, 21536167520588338849948714999⟩
  | 13 => ⟨33155, 2004580501343275056516987589363, 625916638731680946424927726773, 26309960378240712329866410535, 21135495112325318953680311390⟩
  | 14 => ⟨33906, 2596676670460859951912339300572, 600779456992680300735500428767, 26926203349477390487569797273, 20632799888582441090349646037⟩
  | 15 => ⟨34686, 3748354938784822432908118625454, 558672713220548238945353256569, 27790067181651744133719281822, 19922395126204145262231246401⟩
  | _ => ⟨0, 0, 0, 0, 0⟩

theorem edge_0 :
    checked copies unitScale depth (sites 0) (sites (0+1)) (edges 0) := by
  unfold checked Fits
  decide +kernel

theorem edge_1 :
    checked copies unitScale depth (sites 1) (sites (1+1)) (edges 1) := by
  unfold checked Fits
  decide +kernel

theorem edge_2 :
    checked copies unitScale depth (sites 2) (sites (2+1)) (edges 2) := by
  unfold checked Fits
  decide +kernel

theorem edge_3 :
    checked copies unitScale depth (sites 3) (sites (3+1)) (edges 3) := by
  unfold checked Fits
  decide +kernel

theorem edge_4 :
    checked copies unitScale depth (sites 4) (sites (4+1)) (edges 4) := by
  unfold checked Fits
  decide +kernel

theorem edge_5 :
    checked copies unitScale depth (sites 5) (sites (5+1)) (edges 5) := by
  unfold checked Fits
  decide +kernel

theorem edge_6 :
    checked copies unitScale depth (sites 6) (sites (6+1)) (edges 6) := by
  unfold checked Fits
  decide +kernel

theorem edge_7 :
    checked copies unitScale depth (sites 7) (sites (7+1)) (edges 7) := by
  unfold checked Fits
  decide +kernel

theorem edge_8 :
    checked copies unitScale depth (sites 8) (sites (8+1)) (edges 8) := by
  unfold checked Fits
  decide +kernel

theorem edge_9 :
    checked copies unitScale depth (sites 9) (sites (9+1)) (edges 9) := by
  unfold checked Fits
  decide +kernel

theorem edge_10 :
    checked copies unitScale depth (sites 10) (sites (10+1)) (edges 10) := by
  unfold checked Fits
  decide +kernel

theorem edge_11 :
    checked copies unitScale depth (sites 11) (sites (11+1)) (edges 11) := by
  unfold checked Fits
  decide +kernel

theorem edge_12 :
    checked copies unitScale depth (sites 12) (sites (12+1)) (edges 12) := by
  unfold checked Fits
  decide +kernel

theorem edge_13 :
    checked copies unitScale depth (sites 13) (sites (13+1)) (edges 13) := by
  unfold checked Fits
  decide +kernel

theorem edge_14 :
    checked copies unitScale depth (sites 14) (sites (14+1)) (edges 14) := by
  unfold checked Fits
  decide +kernel

theorem edge_15 :
    checked copies unitScale depth (sites 15) (sites (15+1)) (edges 15) := by
  unfold checked Fits
  decide +kernel

theorem score_identity :
    riskDen * scoreSum copies unitScale 16 sites edges =
      riskNum * unitScale^2 * weightSum 16 sites := by decide +kernel

theorem numerical_margin :
    50003882227605 * riskDen < 1000000000000000 * riskNum := by decide +kernel

theorem strict_threshold :
    riskDen < 20 * riskNum := by decide +kernel
theorem verified_edges (i : ℕ) (hi : i<16) :
    checked copies unitScale depth (sites i) (sites (i+1)) (edges i) := by
  rcases i with _ | i
  · exact edge_0
  rcases i with _ | i
  · exact edge_1
  rcases i with _ | i
  · exact edge_2
  rcases i with _ | i
  · exact edge_3
  rcases i with _ | i
  · exact edge_4
  rcases i with _ | i
  · exact edge_5
  rcases i with _ | i
  · exact edge_6
  rcases i with _ | i
  · exact edge_7
  rcases i with _ | i
  · exact edge_8
  rcases i with _ | i
  · exact edge_9
  rcases i with _ | i
  · exact edge_10
  rcases i with _ | i
  · exact edge_11
  rcases i with _ | i
  · exact edge_12
  rcases i with _ | i
  · exact edge_13
  rcases i with _ | i
  · exact edge_14
  rcases i with _ | i
  · exact edge_15
  omega

theorem choose_checked :
    ∀ i ≤ 16, coin sites i ∈ Set.Icc (0:ℝ) 1 :=
  valid_coins (by decide) verified_edges

theorem value_spacing : Spaced 16 (values sites) (1/100) :=
  fun i hi => spectral_gap (verified_edges i hi)

theorem weight_pos : 0 < ∑ i ∈ range (16+1), prior sites i := by
  rw [←sum_votes]
  exact_mod_cast (show 0<weightSum 16 sites by decide +kernel)

theorem sharp_ratio :
    (50003882227605:ℝ)/1000000000000000 < (riskNum:ℝ)/riskDen := by
  have hd : (0:ℝ)<riskDen := by exact_mod_cast (show 0<riskDen by decide +kernel)
  apply (div_lt_div_iff₀ (by norm_num) hd).mpr
  rw [mul_comm (riskNum:ℝ)]
  exact_mod_cast numerical_margin

theorem exceeds_target :
    (1:ℝ)/20 < (riskNum:ℝ)/riskDen := by
  exact lt_trans (by norm_num) sharp_ratio

theorem witness_bound :
    (riskNum:ℝ)/riskDen * (∑ i ∈ range (16+1), prior sites i)
      ≤ bound copies 16 (coin sites) (prior sites) := by
  have hy : (0:ℝ)<riskDen := by exact_mod_cast (show 0<riskDen by decide +kernel)
  have hu : 0<unitScale := by decide +kernel
  have h : (riskDen:ℝ)*(scoreSum copies unitScale 16 sites edges:ℝ) =
      (riskNum:ℝ)*(unitScale:ℝ)^2*(weightSum 16 sites:ℝ) := by
    exact_mod_cast score_identity
  rw [←sum_votes,div_mul_eq_mul_div]
  apply (div_le_iff₀ hy).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(unitScale:ℝ)^2 by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left (path_lower hu verified_edges) hy.le]

theorem bayes_numerical (R : Rule) :
    (riskNum:ℝ)/riskDen * (∑ i ∈ range (16+1), prior sites i) ≤
    ∑ i ∈ range (16+1), prior sites i * loss R copies (coin sites i) (values sites i) (1/100) :=
  witness_bound.trans (bayes_bound R copies choose_checked
    (fun _ _ => Nat.cast_nonneg _) value_spacing (by norm_num))

theorem worst_numerical (R : Rule) :
    ∃ i≤16, (50003882227605:ℝ)/1000000000000000 <
      loss R copies (coin sites i) (values sites i) (1/100) :=
  reject_uniform _ _ (fun _ _ => Nat.cast_nonneg _) weight_pos sharp_ratio (bayes_numerical R)

/-- An arbitrary randomized real answer from all 1,692,800 bits
fails the stipulated 95 percent guarantee at some site. -/
theorem classical_exclusion (R : Rule) :
    ∃ i≤16, (1:ℝ)/20 < loss R 1692800 (coin sites i)
      (spectral (coin sites i)) (1/100) :=
  reject_uniform _ _ (fun _ _ => Nat.cast_nonneg _) weight_pos exceeds_target (bayes_numerical R)

end
/-! The conclusion is uniform for every smaller number of copies.
The effects in an observable are allowed to act jointly on all
coordinates of the tensor product. -/

theorem complexity_bound {n : ℕ} (hn : n ≤ copies) (D : Decision n 16) :
    (riskNum:ℝ)/riskDen * (∑ i ∈ range (16+1), prior sites i)
      ≤ ∑ i ∈ range (16+1), prior sites i * miss D (coin sites i) i :=
  (witness_bound.trans (samples_mono hn 16 _ _)).trans
    (test_bound D choose_checked (fun _ _ => Nat.cast_nonneg _))

theorem quantum_numerical {n : ℕ} (hn : n ≤ copies) (O : Observable n) :
    (riskNum:ℝ)/riskDen * (∑ i ∈ range (16+1), prior sites i) ≤
    ∑ i ∈ range (16+1), prior sites i *
      testingLoss O (coin sites i) (values sites i) (1/100) := by
  have h : (0:ℝ)≤1/100 := by norm_num
  simp only [exact_reduction O value_spacing h]
  exact complexity_bound hn (reduceTest O value_spacing h)

theorem quantum_worst {n : ℕ} (hn : n ≤ copies) (O : Observable n) :
    ∃ i≤16, (50003882227605:ℝ)/1000000000000000 <
      testingLoss O (coin sites i) (values sites i) (1/100) :=
  reject_uniform _ _ (fun _ _ => Nat.cast_nonneg _) weight_pos sharp_ratio
    (quantum_numerical hn O)

/-- Every real-valued joint observable on at most 1,692,800 copies
has an error above 1/100 with probability greater than 1/20 for
some diagonal qubit. The target is the trace of the polynomial
matrix response and the failure probability is given by the Born rule. -/
theorem joint_exclusion {n : ℕ} (hn : n ≤ 1692800) (O : Observable n) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, (1:ℝ)/20 <
      (Matrix.trace (state n x * O.event {z : ℝ | 1/100 < |z-traceWindow (qubit x)|})).re := by
  obtain ⟨i,hi,h⟩ := quantum_worst hn O
  refine ⟨coin sites i,choose_checked i hi,?_⟩
  rw [target_qubit]
  exact lt_trans (by norm_num) h

/-! Dependency certificates -/

#print axioms path_pay
#print axioms path_failure
#print axioms overlap_mono
#print axioms overlap_scale
#print axioms window_compl
#print axioms spaced_all
#print axioms windows_disjoint
#print axioms window_budget
#print axioms conditional_loss
#print axioms group_words
#print axioms mass_sum
#print axioms word_sum
#print axioms perWord_nn
#print axioms mass_pos
#print axioms collapse
#print axioms bayes_bound
#print axioms minimax
#print axioms rate_pos
#print axioms rate_compl
#print axioms pm_pos
#print axioms ratio_identity
#print axioms mode_le
#print axioms den_pos
#print axioms num_pos
#print axioms step_equiv
#print axioms before_mode
#print axioms after_mode
#print axioms left_mono
#print axioms right_mono
#print axioms floor_product
#print axioms ceil_product
#print axioms step_enclosure
#print axioms flip_nn
#print axioms tail_next
#print axioms tail_reverse
#print axioms tails_join
#print axioms tails_touch
#print axioms mirror_major
#print axioms mirror_minor
#print axioms decreasing
#print axioms tail_max
#print axioms upper_tail
#print axioms lower_tail
#print axioms reciprocal_bound
#print axioms floor_bound
#print axioms anchors
#print axioms atom_nn
#print axioms atom_ratio
#print axioms atom_minor
#print axioms atom_major
#print axioms minimum_minor
#print axioms minimum_major
#print axioms edge_lower
#print axioms sum_nat
#print axioms sum_votes
#print axioms edges_sum
#print axioms path_lower
#print axioms wave_ratio
#print axioms spectral_ratio
#print axioms spectral_gap
#print axioms valid_coins
#print axioms score_bayes
#print axioms witness_ratio
#print axioms reject_uniform
#print axioms sum_word
#print axioms sum_likelihood
#print axioms state_positive
#print axioms state_trace
#print axioms diagonal_positive
#print axioms diagonal_budget
#print axioms trace_identity
#print axioms diagonal_loss
#print axioms test_bound
#print axioms state_entry
#print axioms complement_event
#print axioms finite_union
#print axioms exact_reduction
#print axioms path_superadd
#print axioms one_bit
#print axioms additional_bit
#print axioms samples_mono
#print axioms qubit_density
#print axioms qubit_entry
#print axioms tensor_coordinate
#print axioms target_qubit
#print axioms edge_0
#print axioms edge_1
#print axioms edge_2
#print axioms edge_3
#print axioms edge_4
#print axioms edge_5
#print axioms edge_6
#print axioms edge_7
#print axioms edge_8
#print axioms edge_9
#print axioms edge_10
#print axioms edge_11
#print axioms edge_12
#print axioms edge_13
#print axioms edge_14
#print axioms edge_15
#print axioms score_identity
#print axioms numerical_margin
#print axioms strict_threshold
#print axioms verified_edges
#print axioms choose_checked
#print axioms value_spacing
#print axioms weight_pos
#print axioms sharp_ratio
#print axioms exceeds_target
#print axioms witness_bound
#print axioms bayes_numerical
#print axioms worst_numerical
#print axioms classical_exclusion
#print axioms complexity_bound
#print axioms quantum_numerical
#print axioms quantum_worst
#print axioms joint_exclusion

end CopyBound
