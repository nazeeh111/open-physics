import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# A mixed-question bound from the two no-signalling marginals

The input symbols can be arbitrary finite types. Each tested output is a
bit. We use real inner products, so the assumptions also apply to complex
vectors after restriction of scalars and taking real parts of the marginal
identities. The two marginal spaces and the joint residual space may differ.

The hypotheses are equalities of Gram entries on all pairs of inputs.
They are the no-signalling identities and the marginal trace conditions
used in the paper. The interpretation in terms of quantum channels is
external to this file. The last section combines both endpoints and both
mixed questions for an explicit paired state, including the uniform
cubic parameter. No optimality statement over arbitrary states is made.
-/

namespace Cloning.ResponseSplit

noncomputable section
open scoped RealInnerProductSpace

/-- A tested output bit and one local input symbol. -/
abbrev Leg (A : Type*) := Bool × A

variable {A B : Type*} [Fintype A] [Fintype B]
variable {E M N : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup M] [InnerProductSpace ℝ M]
variable [NormedAddCommGroup N] [InnerProductSpace ℝ N]

/-- Summing over the first output leaves the second marginal,
with no dependence on the first input. The other marginal is
specified by exchanging the arguments of the joint array. -/
structure Marginal [DecidableEq A] (u : Leg A → Leg B → E)
    (v : Leg B → M) : Prop where
  gram (a a' : A) (q q' : Leg B) :
    (∑ i : Bool, ⟪u (i, a) q, u (i, a') q'⟫) =
    if a = a' then ⟪v q, v q'⟫ else 0
  normalized (b : B) : (∑ s : Bool, ‖v (s, b)‖ ^ 2) = 1

/-- The Bell contraction before the factor of one half from the two
normalized Bell vectors. -/
def bell (w : Leg A → Leg B → ℝ) (u : Leg A → Leg B → E) : E :=
  ∑ p, ∑ q, w p q • u p q

/-- Total weight in a row. Absolute values also allow signed real splits. -/
def mass (f : Leg A → Leg B → ℝ) (p : Leg A) : ℝ :=
  ∑ q, |f p q|

/-- This is the total coefficient of the squared marginal norm at one
output and input, after applying the row inequality. -/
def cost (f : Leg A → Leg B → ℝ) (q : Leg B) : ℝ :=
  ∑ p, mass f p * |f p q|

/-- A single price for each input symbol must cover both possible outputs. -/
def Covers (f : Leg A → Leg B → ℝ) (d : B → ℝ) : Prop :=
  ∀ (s : Bool) (b : B), cost f (s, b) ≤ d b

section Estimates

private lemma move_sum {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (h : I → J → K → ℝ) :
    (∑ i, ∑ j, ∑ k, h i j k) = ∑ j, ∑ k, ∑ i, h i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)


/-- Two nonnegative factors of the squared coefficient can be charged to
opposite sides of the Cauchy inequality. -/
theorem allocated {I : Type*} [Fintype I] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f x y : I → ℝ) (v : I → V)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hf : ∀ i, f i ^ 2 = x i * y i) :
    ‖∑ i, f i • v i‖ ^ 2 ≤ (∑ i, x i) * (∑ i, y i * ‖v i‖ ^ 2) := by
  have h := norm_sum_le Finset.univ (fun i => f i • v i)
  simp only [norm_smul, Real.norm_eq_abs] at h
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2) ?_
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => hx i
  · exact fun i _ => mul_nonneg (hy i) (sq_nonneg _)
  · intro i _
    rw [mul_pow, sq_abs, hf, mul_assoc]

/-- Weighted Cauchy for a row. Zero and negative coefficients are allowed. -/
theorem weighted {I : Type*} [Fintype I] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : I → ℝ) (v : I → V) :
    ‖∑ i, f i • v i‖ ^ 2 ≤ (∑ i, |f i|) * (∑ i, |f i| * ‖v i‖ ^ 2) :=
  allocated f (fun i => |f i|) (fun i => |f i|) v
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    (fun i => by rw [← sq, sq_abs])

/-- An endpoint upper bound for any finite address type C. Assign
nonnegative factors x and y to the coefficient at each column, address
and input. The x factors have total at most one per column. The y
factors have total at most the input price for each address and input.

In the sparse endpoint table with at most one occurrence of each
address and input, take y to equal the positive input price at each
occurrence and zero elsewhere. Then x is the coefficient squared divided
by that price. -/
theorem endpoint {C : Type*} [Fintype C] (f x y : B → C × A → ℝ)
    (v : C × A → E) (d : A → ℝ)
    (hx : ∀ b i, 0 ≤ x b i) (hy : ∀ b i, 0 ≤ y b i)
    (hf : ∀ b i, f b i ^ 2 = x b i * y b i)
    (hc : ∀ b, (∑ i, x b i) ≤ 1)
    (hp : ∀ i, (∑ b, y b i) ≤ d i.2)
    (hn : ∀ a, (∑ r, ‖v (r, a)‖ ^ 2) = 1) :
    (∑ b, ‖∑ i, f b i • v i‖ ^ 2) ≤ ∑ a, d a := by
  calc
    _ ≤ ∑ b, ∑ i, y b i * ‖v i‖ ^ 2 := by
      refine Finset.sum_le_sum fun b _ => ?_
      apply le_trans (allocated (f b) (x b) (y b) v (hx b) (hy b) (hf b))
      exact mul_le_of_le_one_left
        (Finset.sum_nonneg fun i _ => mul_nonneg (hy b i) (sq_nonneg _)) (hc b)
    _ = ∑ i, (∑ b, y b i) * ‖v i‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ i : C × A, d i.2 * ‖v i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (sq_nonneg _)
    _ = ∑ a, d a := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hn, mul_one]

/-- The two-output version of Cauchy. -/
theorem pair (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := sq_nonneg ‖x - y‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  linarith only [h]

/-- On a single side the coefficient assigned to each input need
only dominate the larger of the two possible costs. -/
theorem rowPrice (f : Leg A → Leg B → ℝ) (v : Leg B → M) (d : B → ℝ)
    (h : Covers f d) (hn : ∀ b : B, (∑ s : Bool, ‖v (s, b)‖ ^ 2) = 1) :
    (∑ p, ‖∑ q, f p q • v q‖ ^ 2) ≤ ∑ b, d b := by
  calc
    _ ≤ ∑ p, mass f p * (∑ q, |f p q| * ‖v q‖ ^ 2) :=
      Finset.sum_le_sum fun p _ => weighted (f p) v
    _ = ∑ q, cost f q * ‖v q‖ ^ 2 := by
      simp only [cost, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ q : Leg B, d q.2 * ‖v q‖ ^ 2 :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (h q.1 q.2) (sq_nonneg _)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hn, mul_one]

end Estimates

section Marginals

variable [DecidableEq A]

/-- Weighted contraction of a single row of the split, with the first
output replaced by i. -/
def part (f : Leg A → Leg B → ℝ) (u : Leg A → Leg B → E)
    (r i : Bool) (a : A) : E := ∑ q, f (r, a) q • u (i, a) q

omit [Fintype A] in
/-- Cross terms with different first inputs vanish after summing
over the first output, including coherent superpositions on the other side. -/
theorem partGram (f : Leg A → Leg B → ℝ) {u : Leg A → Leg B → E}
    {v : Leg B → M} (h : Marginal u v) (r : Bool) (a a' : A) :
    (∑ i : Bool, ⟪part f u r i a, part f u r i a'⟫) =
      if a = a' then ‖∑ q, f (r, a) q • v q‖ ^ 2 else 0 := by
  simp only [part, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [move_sum]
  simp_rw [← Finset.mul_sum, h.gram]
  by_cases ha : a = a'
  · subst a'
    simp only [if_true, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  · simp [ha]

/-- Summing over both possible first outputs evaluates one marginal
exactly. No assumption about the other marginal is needed here. -/
theorem summedOutput (f : Leg A → Leg B → ℝ) {u : Leg A → Leg B → E}
    {v : Leg B → M} (h : Marginal u v) (r : Bool) :
    (∑ i : Bool, ‖∑ a, part f u r i a‖ ^ 2) =
      ∑ a, ‖∑ q, f (r, a) q • v q‖ ^ 2 := by
  conv_lhs => simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
  rw [move_sum]
  simp_rw [partGram f h r]
  simp

/-- The sum of the squared norms in one half of the split is
bounded by the sum of prices on the opposite inputs. -/
theorem halfBound (f : Leg A → Leg B → ℝ) {u : Leg A → Leg B → E}
    {v : Leg B → M} (h : Marginal u v) (d : B → ℝ) (hd : Covers f d) :
    (∑ r : Bool, ‖∑ a, part f u r r a‖ ^ 2) ≤ ∑ b, d b := by
  apply le_trans _ (rowPrice f v d hd h.normalized)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← summedOutput f h r]
  exact Finset.single_le_sum (f := fun i => ‖∑ a, part f u r i a‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ r)

end Marginals

omit [Fintype A] [Fintype B] in
/-- Together the two marginal assumptions force orthonormality of all
joint input columns, including the off-diagonal trace conditions. -/
theorem jointTrace [DecidableEq A] [DecidableEq B]
    {u : Leg A → Leg B → E} {v : Leg A → M} {w : Leg B → N}
    (ha : Marginal (fun q p => u p q) v) (hb : Marginal u w)
    (a a' : A) (b b' : B) :
    (∑ i, ∑ j, ⟪u (i, a) (j, b), u (i, a') (j, b')⟫) =
      if a = a' ∧ b = b' then (1 : ℝ) else 0 := by
  by_cases h : b = b'
  · subst b'
    rw [Finset.sum_comm]
    simp_rw [hb.gram]
    by_cases k : a = a'
    · simpa [k, real_inner_self_eq_norm_sq] using hb.normalized b
    · simp [k]
  · simp_rw [ha.gram]
    simp [h]

/-- A split of the unnormalized amplitude into four row vectors. -/
theorem split_bell (w f : Leg A → Leg B → ℝ) (g : Leg B → Leg A → ℝ)
    (u : Leg A → Leg B → E) (hs : ∀ p q, w p q = f p q + g q p) :
    bell w u = (∑ r : Bool, ∑ a, part f u r r a) +
      ∑ s : Bool, ∑ b, part g (fun q p => u p q) s s b := by
  simp only [bell, hs, add_smul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q => g q p • u p q)]
  exact congrArg₂ (· + ·)
    (Fintype.sum_prod_type (fun p => ∑ q, f p q • u p q))
    (Fintype.sum_prod_type (fun q => ∑ p, g q p • u p q))

/-- The main mixed-question inequality. Each half of the split needs
only its own marginal identity and a price covering both outputs. -/
theorem mixed [DecidableEq A] [DecidableEq B]
    (w f : Leg A → Leg B → ℝ) (g : Leg B → Leg A → ℝ)
    (u : Leg A → Leg B → E) (a : Leg A → M) (b : Leg B → N)
    (ha : Marginal (fun q p => u p q) a) (hb : Marginal u b)
    (hs : ∀ p q, w p q = f p q + g q p)
    (d : A → ℝ) (e : B → ℝ) (hd : Covers g d) (he : Covers f e) :
    ‖bell w u‖ ^ 2 ≤ 4 * ((∑ p, d p) + ∑ q, e q) := by
  have h₁ := halfBound f hb e he
  have h₂ := halfBound g ha d hd
  rw [split_bell w f g u hs]
  apply le_trans (pair _ _)
  rw [Fintype.sum_bool] at h₁ h₂
  rw [Fintype.sum_bool (fun r => ∑ x, part f u r r x),
      Fintype.sum_bool (fun s => ∑ y, part g (fun q p => u p q) s s y)]
  have hp := pair (∑ x, part f u true true x) (∑ x, part f u false false x)
  have hq := pair (∑ y, part g (fun q p => u p q) true true y)
    (∑ y, part g (fun q p => u p q) false false y)
  linarith only [h₁, h₂, hp, hq]

section Paired

/-- A physical input consists of a bit and a slot in {0,1,2,3}. -/
abbrev Symbol := Bool × Fin 4

/-- One row in a slot table. -/
def four (x y z w : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then x else if i = 1 then y else if i = 2 then z else w

/-- The coefficients assigned to one side of the mixed contraction.
Here t is the weight parameter and c is the coefficient called gamma
in the paired case. Rows are indexed by output bit and input symbol.
The first branch handles the aligned bits, the second their opposites. -/
def pairedHalf (t c : ℝ) (p q : Leg Symbol) : ℝ :=
  let r := p.1
  let s := q.1
  let i := p.2.2
  let j := q.2.2
  if p.2.1 = r ∧ q.2.1 = s then
    if r = s then
      if i = j then four (1+c) ((1+t)/2) ((1+t)/2) 0 i else 0
    else if i = 0 ∧ j = 1 then (1+t)/4
    else if i = 1 ∧ j = 0 then 1+c-(1+t)/4
    else if i = 2 ∧ j = 2 then t/2
    else 0
  else if p.2.1 ≠ r ∧ q.2.1 ≠ s then
    if r = s then
      if i = 3 ∧ j = 0 then c else 0
    else if i = 2 ∧ j = 0 then 1+c
    else if i = 1 ∧ j = 1 then t/2
    else 0
  else 0

/-- The shared amplitudes for the first mixed question, before normalization. -/
def table (t c : ℝ) (p q : Leg Symbol) : ℝ :=
  let r := p.1
  let s := q.1
  let i := p.2.2
  let j := q.2.2
  if p.2.1 = r ∧ q.2.1 = s then
    if r = s then
      if i = j then four (2*(1+c)) (1+t) (1+t) 0 i else 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1+c
    else if i = 2 ∧ j = 2 then t
    else 0
  else if p.2.1 ≠ r ∧ q.2.1 ≠ s then
    if r = s then
      if (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then c else 0
    else if (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) then 1+c
    else if i = 1 ∧ j = 1 then t
    else 0
  else 0

set_option maxHeartbeats 2300000 in
/-- The two halves reproduce every one of the state coefficients. -/
theorem tableSplit (t c : ℝ) (p q : Leg Symbol) :
    table t c p q = pairedHalf t c p q + pairedHalf t c q p := by
  rcases p with ⟨r, a, i⟩
  rcases q with ⟨s, b, j⟩
  by_cases ha : a = r <;> by_cases hb : b = s <;>
    simp [table, pairedHalf, ha, hb] <;>
    by_cases hr : r = s <;>
    simp [hr, show s = r ↔ r = s from eq_comm] <;>
    fin_cases i <;> fin_cases j <;>
    simp +decide [four]
  all_goals ring

/-- The row sums on the first two slots, then on the third slot. -/
def g (t c : ℝ) : ℝ := 1+c+(1+t)/4

def ell (t : ℝ) : ℝ := (1+2*t)/2

/-- Aligned and opposite rows of the first half have different masses. -/
def rowMass (t c : ℝ) (p : Leg Symbol) : ℝ :=
  if p.1 = p.2.1 then four (g t c) (g t c) (ell t) 0 p.2.2
  else four 0 (t/2) (1+c) c p.2.2

/-- Prices for the four input slots. -/
def slotPrice (t c : ℝ) (a : Symbol) : ℝ :=
  four (g t c * (2*(1+c)-(1+t)/4)) (g t c * (3*(1+t)/4))
    (ell t ^ 2) 0 a.2

/-- Charge of an opposite output bit. -/
def otherPrice (t c : ℝ) (a : Symbol) : ℝ :=
  four (c^2+(1+c)^2) ((t/2)^2) 0 0 a.2

theorem halfAbs {t c : ℝ} (ht : 0 < t) (ht' : t < 1) (hc : 0 ≤ c)
    (p q : Leg Symbol) : |pairedHalf t c p q| = pairedHalf t c p q := by
  apply abs_of_nonneg
  simp only [pairedHalf, four]
  split_ifs <;> linarith

set_option maxHeartbeats 2500000 in
theorem pairedMass {t c : ℝ} (ht : 0 < t) (ht' : t < 1) (hc : 0 ≤ c)
    (p : Leg Symbol) : mass (pairedHalf t c) p = rowMass t c p := by
  simp only [mass, halfAbs ht ht' hc]
  rcases p with ⟨r, a, i⟩
  cases r <;> cases a <;> fin_cases i <;>
    simp +decide [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
      pairedHalf, rowMass, four, g, ell] <;> ring

set_option maxHeartbeats 3000000 in
theorem pairedCost {t c : ℝ} (ht : 0 < t) (ht' : t < 1) (hc : 0 ≤ c)
    (q : Leg Symbol) :
    cost (pairedHalf t c) q =
      if q.1 = q.2.1 then slotPrice t c q.2 else otherPrice t c q.2 := by
  simp only [cost, pairedMass ht ht' hc, halfAbs ht ht' hc]
  rcases q with ⟨s, b, j⟩
  cases s <;> cases b <;> fin_cases j <;>
    simp +decide [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
      rowMass, slotPrice, otherPrice, pairedHalf, four, g, ell] <;> ring

/-- The inequalities on the two opposite-output prices hold on
the full parameter interval. -/
theorem other_le {t c : ℝ} (ht : 0 < t) (ht' : t < 1) (hc : 0 ≤ c)
    (a : Symbol) : otherPrice t c a ≤ slotPrice t c a := by
  have h₀ : c^2 + (1+c)^2 ≤ g t c * (2*(1+c)-(1+t)/4) := by
    unfold g
    have k := mul_nonneg (by linarith : 0 ≤ 1+t)
      (by linarith : 0 ≤ 4*(1+c)-(1+t))
    linarith only [k, hc]
  have h₁ : (t/2)^2 ≤ g t c * (3*(1+t)/4) := by
    unfold g
    nlinarith [mul_nonneg hc ht.le, mul_nonneg ht.le (sub_nonneg.mpr ht'.le)]
  rcases a with ⟨r, k⟩
  fin_cases k <;> simp +decide [slotPrice, otherPrice, four] <;>
    first | exact h₀ | exact h₁ | exact sq_nonneg _

theorem pairedCovers {t c : ℝ} (ht : 0 < t) (ht' : t < 1) (hc : 0 ≤ c) :
    Covers (pairedHalf t c) (slotPrice t c) := by
  intro s b
  rw [pairedCost ht ht' hc]
  split
  · exact le_rfl
  · exact other_le ht ht' hc b

theorem totalPrice (t c : ℝ) :
    (∑ a, slotPrice t c a) = 2 * (2 * g t c ^ 2 + ell t ^ 2) := by
  simp +decide [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
    slotPrice, four, g, ell]
  ring

/-- The unnormalized bound for the 22-entry family. It holds for every
pair of no-signalling marginals satisfying the Gram identities. -/
theorem pairedBound {t c : ℝ} (ht : 0 < t) (ht' : t < 1) (hc : 0 ≤ c)
    (u : Leg Symbol → Leg Symbol → E) (a : Leg Symbol → M) (b : Leg Symbol → N)
    (ha : Marginal (fun q p => u p q) a) (hb : Marginal u b) :
    ‖bell (table t c) u‖ ^ 2 ≤ 16 * (2 * g t c ^ 2 + ell t ^ 2) := by
  have h := pairedCovers ht ht' hc
  apply le_trans (mixed (table t c) _ _ u a b ha hb (tableSplit t c) _ _ h h)
  rw [totalPrice]
  exact le_of_eq (by ring)

/-- Squared norm of the unnormalized state. -/
def totalMass (t c : ℝ) : ℝ :=
  2*((2*(1+c))^2 + 2*(1+t)^2 + 2*c^2) + 2*(4*(1+c)^2 + 2*t^2)

theorem mass_pos {t c : ℝ} (hc : 0 ≤ c) : 0 < totalMass t c := by
  unfold totalMass
  positivity

set_option maxHeartbeats 2600000 in
theorem tableMass (t c : ℝ) :
    (∑ p, ∑ q, (table t c p q)^2) = totalMass t c := by
  simp +decide [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
    table, four, totalMass]
  ring

/-- The response probability is the squared contraction divided by four
and by the squared norm of the state. -/
theorem pairedScore {t c : ℝ} (ht : 0 < t) (ht' : t < 1) (hc : 0 ≤ c)
    (u : Leg Symbol → Leg Symbol → E) (a : Leg Symbol → M) (b : Leg Symbol → N)
    (ha : Marginal (fun q p => u p q) a) (hb : Marginal u b) :
    ‖bell (table t c) u‖ ^ 2 / (4 * ∑ p, ∑ q, (table t c p q)^2) ≤
      4 * (2 * g t c ^ 2 + ell t ^ 2) / totalMass t c := by
  have hp : 0 < totalMass t c := mass_pos hc
  rw [tableMass, div_le_div_iff₀ (by positivity) hp]
  have k := mul_le_mul_of_nonneg_right (pairedBound ht ht' hc u a b ha hb) hp.le
  linarith only [k]

theorem gamma_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    0 < (2/t-1-t)/4 := by
  have h : 1+t < 2/t := by
    rw [lt_div_iff₀ ht]
    nlinarith [mul_pos ht (sub_pos.mpr ht')]
  linarith


section Attainment

/-- The residual slot when the returned bit equals the input bit. -/
def residual (a : Symbol) : Fin 4 :=
  if a.1 then Equiv.swap 0 1 a.2 else a.2

abbrev LocalSpace := EuclideanSpace ℝ (Fin 4)
abbrev JointSpace := EuclideanSpace ℝ (Fin 4 × Fin 4)

/-- Marginal vectors for the permutation decoder. -/
def localVec (p : Leg Symbol) : LocalSpace :=
  if p.1 = p.2.1 then EuclideanSpace.single (residual p.2) 1 else 0

/-- Joint vectors for two independent uses of the same permutation. -/
def jointVec (p q : Leg Symbol) : JointSpace :=
  if p.1 = p.2.1 ∧ q.1 = q.2.1 then
    EuclideanSpace.single (residual p.2, residual q.2) 1
  else 0

theorem residual_eq {a b : Symbol} (h : a.1 = b.1) :
    residual a = residual b ↔ a = b := by
  rcases a with ⟨i, k⟩
  rcases b with ⟨j, k'⟩
  change i = j at h
  subst j
  cases i <;> simp [residual]

theorem localNorm (a : Symbol) : (∑ i, ‖localVec (i, a)‖ ^ 2) = 1 := by
  rcases a with ⟨i, k⟩
  cases i <;> simp [Fintype.sum_bool, localVec]

/-- Componentwise tensor-product factorization of the two independent
local residual vectors. -/
theorem jointProduct (p q : Leg Symbol) (i j : Fin 4) :
    jointVec p q (i, j) = localVec p i * localVec q j := by
  by_cases hp : p.1 = p.2.1 <;> by_cases hq : q.1 = q.2.1 <;>
    by_cases hi : i = residual p.2 <;> by_cases hj : j = residual q.2 <;>
    simp [jointVec, localVec, hp, hq, EuclideanSpace.single_apply, hi, hj]

/-- The local decoder is an isometry on all eight basis inputs. -/
theorem localTrace (a b : Symbol) :
    (∑ i, ⟪localVec (i, a), localVec (i, b)⟫) =
      if a = b then (1 : ℝ) else 0 := by
  rcases a with ⟨r, j⟩
  rcases b with ⟨s, k⟩
  cases r <;> cases s <;>
    simp [Fintype.sum_bool, localVec, residual,
      EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]

private theorem oneOutput (a a' : Symbol) (q q' : Leg Symbol) (i : Bool) :
    ⟪jointVec (i, a) q, jointVec (i, a') q'⟫ =
      if i = a.1 then
        if a = a' then ⟪localVec q, localVec q'⟫ else 0
      else 0 := by
  by_cases h : i = a.1
  · by_cases h' : i = a'.1
    · have same := h.symm.trans h'
      by_cases ha : a = a'
      · subst a'
        by_cases u : q.1 = q.2.1 <;> by_cases v : q'.1 = q'.2.1 <;>
          simp [jointVec, localVec, h, u, v, EuclideanSpace.inner_single_left,
            EuclideanSpace.single_apply]
      · have hs : residual a ≠ residual a' := fun t => ha ((residual_eq same).mp t)
        by_cases u : q.1 = q.2.1 <;> by_cases v : q'.1 = q'.2.1 <;>
          simp [jointVec, h, same, u, v, ha, EuclideanSpace.inner_single_left,
            EuclideanSpace.single_apply, hs]
    · have hne : a ≠ a' := fun ha => h' (ha ▸ h)
      have hbit : a.1 ≠ a'.1 := fun e => h' (h.trans e)
      simp [jointVec, h, hbit, hne]
  · simp [jointVec, h]

private theorem commuted (p p' q q' : Leg Symbol) :
    ⟪jointVec q p, jointVec q' p'⟫ = ⟪jointVec p q, jointVec p' q'⟫ := by
  by_cases a : p.1 = p.2.1 <;> by_cases b : p'.1 = p'.2.1 <;>
    by_cases c : q.1 = q.2.1 <;> by_cases d : q'.1 = q'.2.1 <;>
    simp [jointVec, a, b, c, d, EuclideanSpace.inner_single_left,
      EuclideanSpace.single_apply, and_comm]

/-- The joint vectors satisfy the full marginal identities on both sides. -/
theorem jointMarginals : Marginal jointVec localVec ∧
    Marginal (fun p q => jointVec q p) localVec := by
  have h : Marginal jointVec localVec := by
    refine ⟨?_, localNorm⟩
    intro a a' q q'
    simp_rw [oneOutput]
    simp
  refine ⟨h, ?_, localNorm⟩
  intro a a' q q'
  exact Eq.trans (Finset.sum_congr rfl (fun i _ => commuted (i, a) (i, a') q q'))
    (h.gram a a' q q')

def basis (k : Fin 4) : JointSpace := EuclideanSpace.single (k,k) 1

set_option maxHeartbeats 3500000 in
/-- The three residual coefficients of the canonical decoder. -/
theorem jointBell (t c : ℝ) :
    bell (table t c) jointVec = (4*g t c) • basis 0 + (4*g t c) • basis 1 +
      (4*ell t) • basis 2 := by
  simp +decide [bell, table, jointVec, residual, basis, four, g, ell, Equiv.swap_apply_def,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four]
  module

/-- The squared contraction equals the universal upper bound for these amplitudes. -/
theorem jointAttains (t c : ℝ) :
    ‖bell (table t c) jointVec‖ ^ 2 = 16 * (2 * g t c ^ 2 + ell t ^ 2) := by
  rw [jointBell, ← real_inner_self_eq_norm_sq]
  simp +decide [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    basis, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
  ring

end Attainment

section OtherQuestion

/-- On the second mixed question the first player is tested against
the second referee digit. -/
def reversedTable (t c : ℝ) (p q : Leg Symbol) : ℝ :=
  table t c (q.1, p.2) (p.1, q.2)

/-- Interchange slots one and two on each player. -/
def shift : Symbol ≃ Symbol :=
  Equiv.prodCongr (Equiv.refl Bool) (Equiv.swap (1 : Fin 4) 2)

def act : Leg Symbol ≃ Leg Symbol :=
  Equiv.prodCongr (Equiv.refl Bool) shift

theorem act_twice (p : Leg Symbol) : act (act p) = p := by
  rcases p with ⟨r, s, k⟩
  simp [act, shift]

set_option maxHeartbeats 2400000 in
theorem reversed_shift (t c : ℝ) (p q : Leg Symbol) :
    reversedTable t c (act p) (act q) = table t c p q := by
  rcases p with ⟨r, a, i⟩
  rcases q with ⟨s, b, j⟩
  cases r <;> cases s <;> cases a <;> cases b <;>
    simp [reversedTable, table, act, shift] <;>
    fin_cases i <;> fin_cases j <;>
    simp +decide [four, Equiv.swap_apply_def]

theorem reverse_bell (t c : ℝ) (u : Leg Symbol → Leg Symbol → E) :
    bell (reversedTable t c) u =
      bell (table t c) (fun p q => u (act p) (act q)) := by
  unfold bell
  rw [← Equiv.sum_comp act]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp act]
  simp_rw [reversed_shift]

theorem shift_marginal {u : Leg Symbol → Leg Symbol → E} {v : Leg Symbol → M}
    (h : Marginal u v) :
    Marginal (fun p q => u (act p) (act q)) (fun q => v (act q)) := by
  constructor
  · intro a a' q q'
    change (∑ i, ⟪u (i, shift a) (act q), u (i, shift a') (act q')⟫) =
      if a = a' then ⟪v (act q), v (act q')⟫ else 0
    rw [h.gram]
    simp
  · exact fun b => h.normalized (shift b)

/-- The same bound holds when the two mixed outputs exchange wires. -/
theorem otherBound {t c : ℝ} (ht : 0 < t) (ht' : t < 1) (hc : 0 ≤ c)
    (u : Leg Symbol → Leg Symbol → E) (a : Leg Symbol → M) (b : Leg Symbol → N)
    (ha : Marginal (fun q p => u p q) a) (hb : Marginal u b) :
    ‖bell (reversedTable t c) u‖ ^ 2 ≤ 16 * (2 * g t c ^ 2 + ell t ^ 2) := by
  rw [reverse_bell]
  exact pairedBound ht ht' hc _ _ _ (shift_marginal ha) (shift_marginal hb)

/-- Explicit attainment after the same local change of slots. -/
theorem otherAttains (t c : ℝ) :
    ‖bell (reversedTable t c) (fun p q => jointVec (act p) (act q))‖ ^ 2 =
      16 * (2 * g t c ^ 2 + ell t ^ 2) := by
  rw [reverse_bell]
  simp_rw [act_twice]
  exact jointAttains t c

end OtherQuestion

section Endpoint

/-- An endpoint returns the two digits in mixed-question order. For
Bob this is the reverse of the referee order. -/
abbrev Address := Bool × Bool

def column (t c : ℝ) (b : Symbol) (i : Address × Symbol) : ℝ :=
  table t c (i.1.1, i.2) (i.1.2, b)

/-- Swapping the players also swaps the two addresses. Thus the same
endpoint argument applies with either player tested. -/
theorem tableSymm (t c : ℝ) (p q : Leg Symbol) :
    table t c p q = table t c q p := by
  rw [tableSplit t c p q, tableSplit t c q p, add_comm]

def central (c : ℝ) : ℝ := 4+5*c

def amount (c : ℝ) (a : Symbol) : ℝ :=
  central c * four (2*(1+c)) (1+c) (1+c) c a.2

/-- The scalar condition for the two noncentral columns at slots one
and two. -/
def endpointTest (t c : ℝ) : ℝ := 9*c^2 + 16*c + 5 - 4*t - 4*t^2

theorem amount_pos {c : ℝ} (hc : 0 < c) (a : Symbol) : 0 < amount c a := by
  rcases a with ⟨z,k⟩
  fin_cases k <;> simp +decide [amount, four, central] <;> positivity

theorem amount_sum (c : ℝ) :
    (∑ a : Symbol, amount c a) = 2 * central c ^ 2 := by
  simp +decide [amount, central, four, Fintype.sum_prod_type,
    Fintype.sum_bool, Fin.sum_univ_four]
  ring

set_option maxHeartbeats 3200000 in
theorem column_sum {t c : ℝ} (hc : 0 < c) (h : 0 ≤ endpointTest t c) (b : Symbol) :
    (∑ i, column t c b i ^ 2 / amount c i.2) ≤ 1 := by
  let m := 1+c
  let v := 1+t
  let u := 2*m
  let d := central c
  have hm : 0 < m := by unfold m; positivity
  have hu : 0 < u := by unfold u; positivity
  have hd : 0 < d := by unfold d central; positivity
  have core : u^2/(d*u)+c^2/(d*c)+m^2/(d*m)+m^2/(d*m) = 1 := by
    field_simp
    unfold u m d central
    ring
  have side : v^2/(d*m)+t^2/(d*m)+m^2/(d*u) ≤ 1 := by
    rw [← sub_nonneg]
    have id : 1-(v^2/(d*m)+t^2/(d*m)+m^2/(d*u)) =
        endpointTest t c / (2*d*m) := by
      field_simp
      unfold u m d central v endpointTest
      ring
    rw [id]
    exact div_nonneg h (by positivity)
  have last : c^2/(d*u) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < d*u)]
    unfold d central u m
    nlinarith
  rcases b with ⟨z,k⟩
  cases z <;> fin_cases k <;>
    simp +decide [column, table, four, amount, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_four]
  all_goals
    dsimp [u, v, m, d] at core side last
    first | linarith only [core] | linarith only [side] | linarith only [last]

set_option maxHeartbeats 3500000 in
theorem sparse_charge (t : ℝ) {c : ℝ} (hc : 0 < c) (i : Address × Symbol) :
    (∑ b, if column t c b i = 0 then 0 else amount c i.2) ≤ amount c i.2 := by
  have h := (amount_pos hc i.2).le
  rcases i with ⟨⟨r,s⟩,z,k⟩
  cases r <;> cases s <;> cases z <;> fin_cases k <;>
    simp +decide [column, table, four, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_four]
  all_goals first | exact h | split <;> first | exact h | exact le_rfl

/-- Endpoint probability bound before division by four times the
squared norm of the state. Here v consists of the residual vectors
of the local channel. Only the diagonal trace identities are needed. -/
theorem endpointBound (t : ℝ) {c : ℝ} (hc : 0 < c) (h : 0 ≤ endpointTest t c)
    (v : Address × Symbol → E) (hn : ∀ a, (∑ r, ‖v (r, a)‖ ^ 2) = 1) :
    (∑ b, ‖∑ i, column t c b i • v i‖ ^ 2) ≤ 2 * central c ^ 2 := by
  rw [← amount_sum]
  apply endpoint (column t c)
    (fun b i => column t c b i ^ 2 / amount c i.2)
    (fun b i => if column t c b i = 0 then 0 else amount c i.2)
    v (amount c) _ _ _ (column_sum hc h) (sparse_charge t hc) hn
  · exact fun b i => div_nonneg (sq_nonneg _) (amount_pos hc i.2).le
  · intro b i
    change 0 ≤ if column t c b i = 0 then 0 else amount c i.2
    split
    · exact le_rfl
    · exact (amount_pos hc i.2).le
  · intro b i
    change column t c b i ^ 2 =
      column t c b i ^ 2 / amount c i.2 * (if column t c b i = 0 then 0 else amount c i.2)
    split
    · rename_i he
      simp [he]
    · exact (div_mul_cancel₀ _ (amount_pos hc i.2).ne').symm

/-- Endpoint permutation written directly on the four input slots. -/
def send (a : Symbol) : Address × Bool :=
  let g := a.1
  if a.2 = 0 then ((g, g), g)
  else if a.2 = 1 then ((g, !g), !g)
  else if a.2 = 2 then ((!g, g), !g)
  else ((!g, !g), g)

def endpointVec (i : Address × Symbol) : EuclideanSpace ℝ Bool :=
  if i.1 = (send i.2).1 then EuclideanSpace.single (send i.2).2 1 else 0

set_option maxHeartbeats 1900000 in
/-- The endpoint residual vectors satisfy the full column isometry. -/
theorem endpointTrace (a b : Symbol) :
    (∑ r, ⟪endpointVec (r, a), endpointVec (r, b)⟫) =
    if a = b then (1 : ℝ) else 0 := by
  rcases a with ⟨s,j⟩
  rcases b with ⟨t,k⟩
  cases s <;> cases t <;> fin_cases j <;> fin_cases k <;>
    simp +decide [endpointVec, send, Fintype.sum_prod_type, Fintype.sum_bool,
      EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]

set_option maxHeartbeats 3500000 in
theorem endpointContract (t c : ℝ) (b : Symbol) :
    (∑ i, column t c b i • endpointVec i) =
      if b.2 = 0 then central c • EuclideanSpace.single b.1 1 else 0 := by
  rcases b with ⟨z,k⟩
  cases z <;> fin_cases k <;>
    simp +decide [column, endpointVec, send, table, four, central,
      Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four]
  all_goals module

/-- Attainment of the stated endpoint upper bound. -/
theorem endpointAttains (t c : ℝ) :
    (∑ b, ‖∑ i, column t c b i • endpointVec i‖ ^ 2) = 2 * central c ^ 2 := by
  simp_rw [endpointContract]
  simp +decide [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, norm_smul,
    sq_abs]

end Endpoint

section Scores

/-- Weight p on each endpoint and q on each mixed question. For
a probability distribution, 2p + 2q = 1. The proof also applies to
unnormalized weights. -/
def score (t c p q : ℝ)
    {L R X Y : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (l : Address × Symbol → L) (r : Address × Symbol → R)
    (x : Leg Symbol → Leg Symbol → X) (y : Leg Symbol → Leg Symbol → Y) : ℝ :=
  (p * ((∑ b, ‖∑ i, column t c b i • l i‖ ^ 2) +
      ∑ b, ‖∑ i, column t c b i • r i‖ ^ 2) +
   q * (‖bell (table t c) x‖ ^ 2 + ‖bell (reversedTable t c) y‖ ^ 2)) /
    (4 * totalMass t c)

/-- The two scalar equations are t s = 2 with s = 4c+1+t, and
p (4+5c) = q (4+s)c. -/
theorem balance {t c p q : ℝ} (ht : t*(4*c+1+t) = 2)
    (hw : p*central c = q*(4*g t c)*c) :
    p*central c ^ 2 + 8*q*(2*g t c ^ 2 + ell t ^ 2) = q*g t c*totalMass t c := by
  have hl : ell t = t*g t c := by
    unfold ell g
    linarith only [ht]
  have hm : totalMass t c = 4*c*central c + 8*g t c*(2+t^2) := by
    unfold totalMass central g
    have h := congrArg (fun z : ℝ => t*z) ht
    dsimp only at h
    linarith only [h]
  rw [hl, hm]
  have h := congrArg (fun z : ℝ => central c * z) hw
  dsimp only at h
  linarith only [h]

variable {L R X Y A₀ A₁ B₀ B₁ : Type*}
variable [NormedAddCommGroup L] [InnerProductSpace ℝ L]
variable [NormedAddCommGroup R] [InnerProductSpace ℝ R]
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [NormedAddCommGroup A₀] [InnerProductSpace ℝ A₀]
variable [NormedAddCommGroup A₁] [InnerProductSpace ℝ A₁]
variable [NormedAddCommGroup B₀] [InnerProductSpace ℝ B₀]
variable [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁]

/-- Admissibility assumptions for the four tested outputs. All
marginals are witnessed explicitly. -/
structure Valid (l : Address × Symbol → L) (r : Address × Symbol → R)
    (x : Leg Symbol → Leg Symbol → X) (y : Leg Symbol → Leg Symbol → Y)
    (a₀ : Leg Symbol → A₀) (a₁ : Leg Symbol → A₁)
    (b₀ : Leg Symbol → B₀) (b₁ : Leg Symbol → B₁) : Prop where
  left (b : Symbol) : (∑ i, ‖l (i, b)‖ ^ 2) = 1
  right (b : Symbol) : (∑ i, ‖r (i, b)‖ ^ 2) = 1
  alice0 : Marginal (fun j i => x i j) a₀
  bob0 : Marginal x b₀
  alice1 : Marginal (fun j i => y i j) a₁
  bob1 : Marginal y b₁

/-- Weighted upper bound with the state table fixed. -/
theorem fixedState {t c p q : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hc : 0 < c) (he : 0 ≤ endpointTest t c)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (htc : t*(4*c+1+t) = 2) (hw : p*central c = q*(4*g t c)*c)
    {l : Address × Symbol → L} {r : Address × Symbol → R}
    {x : Leg Symbol → Leg Symbol → X} {y : Leg Symbol → Leg Symbol → Y}
    {a₀ : Leg Symbol → A₀} {a₁ : Leg Symbol → A₁}
    {b₀ : Leg Symbol → B₀} {b₁ : Leg Symbol → B₁}
    (h : Valid l r x y a₀ a₁ b₀ b₁) :
    score t c p q l r x y ≤ q*g t c := by
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add (endpointBound t hc he l h.left) (endpointBound t hc he r h.right)) hp
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add
    (pairedBound ht ht' hc.le x a₀ b₀ h.alice0 h.bob0)
    (otherBound ht ht' hc.le y a₁ b₁ h.alice1 h.bob1)) hq
  have hm : 0 < totalMass t c := mass_pos hc.le
  unfold score
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₁, h₂, balance htc hw]

/-- The explicit endpoint permutations and mixed vectors are admissible. -/
theorem validDecoder :
    Valid endpointVec endpointVec jointVec (fun p q => jointVec (act p) (act q))
      localVec (fun q => localVec (act q)) localVec (fun q => localVec (act q)) := by
  have h (b : Symbol) : (∑ i, ‖endpointVec (i, b)‖ ^ 2) = 1 := by
    have hx := endpointTrace b b
    rw [if_pos rfl] at hx
    simp_rw [real_inner_self_eq_norm_sq] at hx
    exact hx
  exact ⟨h, h, jointMarginals.2, jointMarginals.1,
    shift_marginal jointMarginals.2, shift_marginal jointMarginals.1⟩

/-- Exact weighted score of those vectors. -/
theorem attained {t c p q : ℝ} (hc : 0 ≤ c)
    (htc : t*(4*c+1+t) = 2) (hw : p*central c = q*(4*g t c)*c) :
    score t c p q endpointVec endpointVec jointVec
      (fun i j => jointVec (act i) (act j)) = q*g t c := by
  have hm : 0 < totalMass t c := mass_pos hc
  unfold score
  rw [endpointAttains, jointAttains, otherAttains, div_eq_iff (by positivity)]
  linarith only [balance htc hw]

/-- The cubic parameter gives the exact uniform optimum for the fixed
state in this file. The bound ranges over joint output arrays satisfying
the coherent marginal identities. It does not optimize over states. -/
theorem uniform {s : ℝ} (hs : 5 < s) (hz : s^3 - 2*s^2 - 17*s + 2 = 0)
    {l : Address × Symbol → L} {r : Address × Symbol → R}
    {x : Leg Symbol → Leg Symbol → X} {y : Leg Symbol → Leg Symbol → Y}
    {a₀ : Leg Symbol → A₀} {a₁ : Leg Symbol → A₁}
    {b₀ : Leg Symbol → B₀} {b₁ : Leg Symbol → B₁}
    (h : Valid l r x y a₀ a₁ b₀ b₁) :
    let t := 2/s
    let c := (s-1-t)/4
    score t c (1/4) (1/4) l r x y ≤ (4+s)/16 ∧
    score t c (1/4) (1/4) endpointVec endpointVec jointVec
      (fun i j => jointVec (act i) (act j)) = (4+s)/16 := by
  let t := 2/s
  let c := (s-1-t)/4
  have hs₀ : 0 < s := by linarith
  have ht : 0 < t := div_pos (by norm_num) hs₀
  have ht' : t < 1/2 := by
    unfold t
    rw [div_lt_iff₀ hs₀]
    linarith
  have hc : 0 < c := by unfold c; linarith
  have he : 0 ≤ endpointTest t c := by
    unfold endpointTest
    nlinarith [mul_pos ht (sub_pos.mpr ht'), sq_nonneg c]
  have st : s*t = 2 := by
    unfold t
    field_simp
  have htc : t * (4*c+1+t) = 2 := by
    unfold c
    linarith only [st]
  have hw : (1/4)*central c = (1/4)*(4*g t c)*c := by
    apply mul_left_cancel₀ hs₀.ne'
    unfold central g c
    have hst := congrArg (fun u : ℝ => s*u) st
    dsimp only at hst
    linarith only [hz, st, hst]
  have val : (1/4)*g t c = (4+s)/16 := by
    unfold g c
    ring
  change score t c (1/4) (1/4) l r x y ≤ (4+s)/16 ∧
    score t c (1/4) (1/4) endpointVec endpointVec jointVec
      (fun i j => jointVec (act i) (act j)) = (4+s)/16
  rw [← val]
  exact ⟨fixedState ht (by linarith) hc he (by norm_num) (by norm_num) htc hw h,
    attained hc.le htc hw⟩

end Scores

end Paired

end

end Cloning.ResponseSplit
