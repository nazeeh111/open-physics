import Cloning.PrivateLabel
import Cloning.Clifford

/-!
# Orthogonal records supported on address subspaces

The scalar inequality below is applied to one diagonal position, three
off-diagonal positions and one pair of private coordinates at a time.
The reduction to these entries is in the paper.
-/

noncomputable section
namespace Cloning.Address

def den (s : ℝ) := 4*s^2+4*s-6
def aux (s : ℝ) := 7*s^2+8*s-8
def price (s : ℝ) := s*(s^2-4)/den s
def weak (s : ℝ) := (s^2-4)/(2*s*(s+1))
def diag (s : ℝ) := (s+4)/(2*(s+1))
def weight (s : ℝ) := (s+2)*weak s
def boundary (s : ℝ) :=
  13*s^6+8*s^5-224*s^4-464*s^3-16*s^2+448*s+192

def headCoeff (s : ℝ) := s*aux s/(2*den s)
def plusCoeff (s : ℝ) := s*(s+1)^2/(3*aux s)
def minusCoeff (s : ℝ) := s^2*(5*s+8)/(24*den s)
def lastCoeff (s : ℝ) := boundary s/(12*s^2*(s+1)^2*(5*s+8))
def ratio (s : ℝ) := (s^2-4)/(2*aux s)

theorem den_pos {s : ℝ} (hs : 4 ≤ s) : 0 < den s := by
  unfold den
  nlinarith
theorem aux_pos {s : ℝ} (hs : 4 ≤ s) : 0 < aux s := by
  unfold aux
  nlinarith

theorem contact {s : ℝ} (hs : 4 ≤ s) :
    s*weak s = price s/2*(diag s+3*weak s+2) ∧
    s*diag s = 2+s*weak s ∧
    s = 2*diag s+2*s*weak s := by
  have hs' : 0 < s := by linarith
  have hd := den_pos hs
  have hp : 0 < s+1 := by positivity
  unfold price weak diag
  constructor
  · field_simp
    unfold den
    ring
  constructor <;> field_simp <;> ring

theorem coeffs {s : ℝ} (hs : 4 ≤ s) :
    headCoeff s = s-price s/2 ∧
    headCoeff s * ratio s = price s/4 ∧
    headCoeff s * ratio s ^ 2 + plusCoeff s = s/12 - price s/8 ∧
    minusCoeff s = s/12-price s/8 := by
  have hd := den_pos hs
  have he := aux_pos hs
  unfold headCoeff ratio plusCoeff minusCoeff price
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals field_simp
  all_goals simp only [den, aux]
  all_goals ring

theorem coeff_sum {s : ℝ} (hs : 4 ≤ s) :
    lastCoeff s + (s+2)^2/(36*plusCoeff s) + (s+2)^2/(36*minusCoeff s)
      = (3*s+8+2*weight s)/3 := by
  have hs' : 0 < s := by linarith
  have hd := den_pos hs
  have he := aux_pos hs
  have h5 : 0 < 5*s+8 := by positivity
  have hp : 0 < s+1 := by positivity
  unfold lastCoeff plusCoeff minusCoeff weight weak
  field_simp
  unfold boundary den aux
  ring

theorem difference_pos {s : ℝ} (hs : 4 ≤ s) : 0 < s-weight s-8/s := by
  have hs' : 0 < s := by linarith
  have hu : 0 ≤ s-4 := by linarith
  have e : s-weight s-8/s = ((s-4)^3+12*(s-4)^2+36*(s-4)+8)/(2*s*(s+1)) := by
    unfold weight weak
    field_simp
    ring
  rw [e]
  positivity

theorem uniform_price {s : ℝ} (hs : 4 ≤ s) (hr : Cloning.Clifford.quartic (s+4) = 0) :
    price s = 4/(s-1) := by
  have hd := den_pos hs
  have hx : 0 < s-1 := by linarith
  unfold price
  field_simp
  unfold Cloning.Clifford.quartic at hr
  unfold den
  linear_combination hr

theorem uniform_boundary {s : ℝ} (hs : 5 ≤ s) : 0 < boundary s := by
  have ht : 0 ≤ s-5 := by linarith
  have eq : boundary s =
    (((((13*(s-5)+398)*(s-5)+4851)*(s-5)+29556)*(s-5)+91299)*(s-5)+122238)*(s-5)+32157 := by
    unfold boundary
    ring
  rw [eq]
  positivity

/-- The part involving the common diagonal, three off-diagonal sums and
the distinguished component of the third column. -/
def meanForm (s h x y z a : ℝ) :=
  s*h^2 + s/6*(x^2+y^2) + s*a^2 + (s+2*weight s)/3*z^2 + 2*weight s*a*z
    - 4*(h*a+x*z/3) - price s/4*((h+x+2*z+2*a)^2+(h+y+2*a)^2)

set_option maxHeartbeats 800000 in
theorem translate {s : ℝ} (hs : 4 ≤ s) (h x y z a : ℝ) :
    meanForm s (h+diag s*a) (x+3*weak s*a) (y+3*weak s*a) z a =
      meanForm s h x y z 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := contact hs
  unfold meanForm weight
  linear_combination
    a*(2*h+x+y+2*z+(diag s+3*weak s+2)*a)*h₁ + a*(2*h+diag s*a)*h₂ + a^2*h₃

theorem split_head {s : ℝ} (hs : 4 ≤ s) (h p q : ℝ) :
    s*h^2 + s/12*(p^2+q^2) - price s/8*((2*h+p)^2+q^2) =
      headCoeff s*(h-ratio s*p)^2+plusCoeff s*p^2+minusCoeff s*q^2 := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := coeffs hs
  linear_combination -h^2*e₁ + 2*h*p*e₂ - p^2*e₃ - q^2*e₄

theorem single_square (s p z K : ℝ) (hk : 0 < K) :
    0 ≤ K*p^2 - (s+2)/3*p*z + (s+2)^2/(36*K)*z^2 := by
  have eq : K*p^2 - (s+2)/3*p*z + (s+2)^2/(36*K)*z^2 =
      K * (p-(s+2)/(6*K)*z)^2 := by
    field_simp
    ring
  rw [eq]
  positivity

theorem reduced_nonneg {s : ℝ} (hs : 4 ≤ s) (hr : 0 ≤ boundary s) (h p q z : ℝ) :
    0 ≤ s*h^2 + s/12*(p^2+q^2) - price s/8*((2*h+p)^2+q^2) -
      (s+2)/3*(p+q)*z + (3*s+8+2*weight s)/3*z^2 := by
  have hs' : 0 < s := by linarith
  have hd := den_pos hs
  have he := aux_pos hs
  have hm : 0 < headCoeff s := by unfold headCoeff; positivity
  have hp : 0 < plusCoeff s := by unfold plusCoeff; positivity
  have hq : 0 < minusCoeff s := by unfold minusCoeff; positivity
  have hl : 0 ≤ lastCoeff s := by unfold lastCoeff; positivity
  rw [split_head hs, ← coeff_sum hs]
  have hh := mul_nonneg hm.le (sq_nonneg (h-ratio s*p))
  have hlast := mul_nonneg hl (sq_nonneg z)
  linarith only [hh, hlast, single_square s p z _ hp, single_square s q z _ hq]

theorem mean_nonneg {s : ℝ} (hs : 4 ≤ s) (hr : 0 ≤ boundary s) (h x y z a : ℝ) :
    0 ≤ meanForm s h x y z a := by
  have red := translate hs (h-diag s*a) (x-3*weak s*a) (y-3*weak s*a) z a
  simp only [sub_add_cancel] at red
  rw [red]
  generalize h - diag s * a = b
  generalize x - 3*weak s*a = u
  generalize y - 3*weak s*a = v
  unfold meanForm
  convert reduced_nonneg hs hr b (u+v+2*z) (u-v+2*z) z using 1
  ring

theorem equality_mean {s : ℝ} (hs : 4 ≤ s) (a : ℝ) :
    meanForm s (diag s*a) (3*weak s*a) (3*weak s*a) 0 a = 0 := by
  have h := translate hs 0 0 0 0 a
  simp only [zero_add] at h
  rw [h]
  unfold meanForm
  ring

def off (s x y z : ℝ) := s/2*(x^2+y^2)+(s-weight s)*z^2-4*x*z

theorem off_nonneg {s : ℝ} (hs : 4 ≤ s) (x y z : ℝ) : 0 ≤ off s x y z := by
  have hs' : 0 < s := by linarith
  have h := difference_pos hs
  have eq : off s x y z = s/2*((x-4*z/s)^2+y^2)+(s-weight s-8/s)*z^2 := by
    unfold off
    field_simp
    ring
  rw [eq]
  exact add_nonneg (by positivity) (mul_nonneg h.le (sq_nonneg z))

def localForm (s h x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ a : ℝ) :=
  s/2*(2*h^2+x₁^2+x₂^2+x₃^2+y₁^2+y₂^2+y₃^2)
    + (s-weight s)*(a^2+z₁^2+z₂^2+z₃^2)+weight s*(a+z₁+z₂+z₃)^2
    - 4*(h*a+x₁*z₁+x₂*z₂+x₃*z₃)
    - price s*(((h+x₁+x₂+x₃)/2+a+z₁+z₂+z₃)^2+((h+y₁+y₂+y₃)/2+a)^2)

set_option maxHeartbeats 1000000 in
theorem local_split (s h x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ a : ℝ) :
    localForm s h x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ a =
      meanForm s h (x₁+x₂+x₃) (y₁+y₂+y₃) (z₁+z₂+z₃) a +
      (off s (x₁-x₂) (y₁-y₂) (z₁-z₂) + off s (x₁-x₃) (y₁-y₃) (z₁-z₃) +
        off s (x₂-x₃) (y₂-y₃) (z₂-z₃))/3 := by
  unfold meanForm off localForm
  ring

theorem local_nonneg {s : ℝ} (hs : 4 ≤ s) (hr : 0 ≤ boundary s)
    (h x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ a : ℝ) :
    0 ≤ localForm s h x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ a := by
  rw [local_split]
  exact add_nonneg (mean_nonneg hs hr _ _ _ _ _)
    (div_nonneg (add_nonneg (add_nonneg (off_nonneg hs _ _ _)
      (off_nonneg hs _ _ _)) (off_nonneg hs _ _ _)) (by norm_num))

theorem local_attain {s : ℝ} (hs : 4 ≤ s) (a : ℝ) :
    localForm s (diag s*a) (weak s*a) (weak s*a) (weak s*a)
      (weak s*a) (weak s*a) (weak s*a) 0 0 0 a = 0 := by
  rw [local_split, show weak s*a+weak s*a+weak s*a = 3*weak s*a by ring]
  simp [off, equality_mean hs]

open Cloning.PrivateLabel
open scoped RealInnerProductSpace
variable {I J K E : Type*} [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a projection block, an appended record can be replaced by an
unprojected copy if its own projection fixes it. -/
theorem supported_pair (P : Partition J E) (j : J) (x y : E)
    (hy : P.op j y = y) : ⟪P.op j x,y⟫ = ⟪x,y⟫ := by
  rw [P.self, hy]

/-- The additional matrix may act on every left address and private
coordinate. Its entries disappear only after summing over them all. -/
theorem shared_term (Z : K → I → E) (T : I → I → ℝ)
    (hd : ∀ i, T i i = 0)
    (h : ∀ i l, i ≠ l → ∑ k, ⟪Z k i,Z k l⟫ = 0) :
    ∑ k, pairForm T (Z k) (Z k) = 0 := by
  unfold pairForm
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.mul_sum]
  by_cases hil : i = l
  · subst l
    rw [hd, zero_mul]
  · rw [h i l hil, mul_zero]

/-- Positivity after adding rank-one terms implies a lower bound on
any representative orthogonal to the specified kernel directions. -/
theorem after_addback (f : E → ℝ) (m : ℝ) (z : I → E)
    (test : ∀ x, m * ‖x‖ ^ 2 ≤ f x + ∑ i, ⟪z i,x⟫^2)
    (x y : E) (h : f x = f y) (hy : ∀ i, ⟪z i,y⟫ = 0) :
    m * ‖y‖ ^ 2 ≤ f x := by
  rw [h]
  simpa [hy] using test y


abbrev Four := Fin 4

def column (s : ℝ) (j : Four) (x v z : Four → ℝ) : ℝ :=
  s/2 * ((∑ i, x i^2)+(∑ i, v i^2)) + (s-weight s)*(∑ i, z i^2) +
  weight s * (∑ i, z i)^2 - 4*(∑ i, x i * z i) -
  price s * ((((∑ i, x i)/2)+(∑ i, z i))^2+(((∑ i, v i)/2)+z j)^2)

lemma ordered_sum (j : Four) (f : Four → ℝ) :
    (∑ i, f i) = f j + f (Equiv.swap 0 j 1) + f (Equiv.swap 0 j 2) +
      f (Equiv.swap 0 j 3) := by
  rw [← Equiv.sum_comp (Equiv.swap 0 j) f, Fin.sum_univ_four, Equiv.swap_apply_left]

theorem column_nonneg {s : ℝ} (hs : 4 ≤ s) (hr : 0 ≤ boundary s)
    (j : Four) (x v z : Four → ℝ) (hv : x j = v j) :
    0 ≤ column s j x v z := by
  unfold column
  simp only [ordered_sum j, ← hv]
  let p := Equiv.swap 0 j
  convert local_nonneg hs hr (x j) (x (p 1)) (x (p 2)) (x (p 3))
    (v (p 1)) (v (p 2)) (v (p 3)) (z (p 1)) (z (p 2)) (z (p 3)) (z j) using 1
  unfold localForm
  dsimp [p]
  ring

def attaining (s : ℝ) (j i : Four) := if i=j then diag s else weak s
def unitColumn (j i : Four) : ℝ := if i=j then 1 else 0

set_option maxHeartbeats 800000 in
theorem column_attain {s : ℝ} (hs : 4 ≤ s) (j : Four) :
    column s j (attaining s j) (attaining s j) (unitColumn j) = 0 := by
  have e := local_attain hs 1
  unfold localForm at e
  simp only [mul_one] at e
  convert e using 1
  unfold column
  have hj (i : Four) (hi : i ≠ 0) : Equiv.swap 0 j i ≠ j := by
    intro h
    apply hi
    apply (Equiv.swap 0 j).injective
    rw [h, Equiv.swap_apply_left]
  simp only [ordered_sum j, attaining, unitColumn, if_true,
    if_neg (hj 1 (by decide)), if_neg (hj 2 (by decide)), if_neg (hj 3 (by decide))]
  ring

/-- Finite Parseval calculation with pairwise orthogonality. -/
theorem sign_norm {L : Type*} [Fintype L] (χ : I → ℝ) (X : I → L → ℝ)
    (hsign : ∀ i, χ i ^ 2 = 1)
    (h : ∀ i j, i ≠ j → ∑ k, X i k * X j k = 0) :
    ∑ k, (∑ i, χ i * X i k)^2 = ∑ i, ∑ k, X i k ^ 2 := by
  classical
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ => ?_
    calc
      _ = (χ i)^2 * (X i k * X i k) := by ring
      _ = _ := by rw [hsign i, one_mul]
  · intro j _ hne
    simp_rw [show ∀ k, χ i * X i k * (χ j * X j k) =
        χ i * χ j * (X i k * X j k) from fun _ => by ring]
    rw [← Finset.mul_sum, h i j (Ne.symm hne), mul_zero]
  · exact fun he => (he (Finset.mem_univ i)).elim

/-- Columns may vary with both private coordinates. The three sum identities
come from the two within-list orthogonalities and the support assumption. -/
theorem address_nonneg {s : ℝ} (hs : 4 ≤ s) (hr : 0 ≤ boundary s)
    (atRow : I → Four) (X V Z : I → Four → ℝ) (a b : ℝ)
    (diag_eq : ∀ k, X k (atRow k) = V k (atRow k))
    (hx : (∑ k, ∑ i, X k i^2) = a)
    (hv : (∑ k, ∑ i, V k i^2) = a)
    (hz : (∑ k, ∑ i, Z k i^2) = b)
    (hon : (∑ k, (∑ i, Z k i)^2) = b) :
    0 ≤ s*(a+b) - 4*(∑ k, ∑ i, X k i * Z k i) -
      price s * ∑ k, ((((∑ i, X k i)/2)+(∑ i, Z k i))^2+
         (((∑ i, V k i)/2)+Z k (atRow k))^2) := by
  have he : 0 ≤ ∑ k, column s (atRow k) (X k) (V k) (Z k) :=
    Finset.sum_nonneg fun k _ => column_nonneg hs hr _ _ _ _ (diag_eq k)
  unfold column at he
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hx, hv,
    ← Finset.mul_sum, hz, ← Finset.mul_sum, hon, ← Finset.mul_sum,
    ← Finset.mul_sum] at he
  linarith only [he]


/-- A record entry is indexed by its label, its two address coordinates
and a pair of private indices. -/
abbrev RecordArray (I : Type*) := Four → Four → Four → I → ℝ

def signs (χ : Four → Four → ℝ) (X : RecordArray I)
    (q : Four × I) (r : Four) : ℝ :=
  ∑ i, χ i r * X i r q.1 q.2

def exchange (X : RecordArray I) : RecordArray I := fun i a b => X i b a

def rowOrth (X : RecordArray I) :=
  ∀ r i j, i ≠ j → ∑ q : Four × I, X i r q.1 q.2 * X j r q.1 q.2 = 0

def mass (X : RecordArray I) :=
  ∑ i, ∑ r, ∑ q : Four × I, X i r q.1 q.2 ^ 2

theorem exchange_mass (X : RecordArray I) : mass (exchange X) = mass X := by
  simp only [mass, exchange, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem signed_mass (χ : Four → Four → ℝ) (X : RecordArray I)
    (hχ : ∀ i r, χ i r ^ 2 = 1) (ho : rowOrth X) :
    ∑ q, ∑ r, signs χ X q r ^ 2 = mass X := by
  unfold signs mass
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact sign_norm (fun i => χ i r) (fun i (q : Four × I) => X i r q.1 q.2)
    (fun i => hχ i r) (ho r)

theorem four_address_bound {s : ℝ} (hs : 4 ≤ s) (hr : 0 ≤ boundary s)
    (χ : Four → Four → ℝ) (X : RecordArray I) (Z : Four × I → Four → ℝ)
    (hχ : ∀ i r, χ i r ^ 2 = 1)
    (ho : rowOrth X) (ho' : rowOrth (exchange X))
    (hZ : ∀ i j, i ≠ j → ∑ q, Z q i * Z q j = 0) :
    0 ≤ s*(mass X + ∑ q, ∑ i, Z q i^2) -
      4*(∑ q, ∑ i, signs χ X q i * Z q i) -
      price s * ∑ q, ((((∑ i, signs χ X q i)/2)+(∑ i, Z q i))^2+
        (((∑ i, signs χ (exchange X) q i)/2)+Z q q.1)^2) := by
  apply address_nonneg hs hr Prod.fst (signs χ X) (signs χ (exchange X)) Z
  · intro q
    rfl
  · exact signed_mass χ X hχ ho
  · exact (signed_mass χ (exchange X) hχ ho').trans (exchange_mass X)
  · rfl
  · have hz := sign_norm (fun _ : Four => (1:ℝ)) (fun i q => Z q i)
      (by intro i; norm_num) hZ
    simp only [one_mul] at hz
    exact hz.trans Finset.sum_comm

/-- The uniform price is obtained at the largest real quartic root. -/
theorem uniform_parameters :
    ∃ s : ℝ, 5 < s ∧ 0 < boundary s ∧ price s = 4/(s-1) ∧
      Cloning.Clifford.quartic (s+4) = 0 ∧
      ∀ u : ℝ, Cloning.Clifford.quartic u = 0 → u ≤ s+4 := by
  obtain ⟨t,ht,hl,_,hm⟩ := Cloning.Clifford.topRoot
  have hs : 5 < t-4 := by linarith
  have he : Cloning.Clifford.quartic (t-4+4) = 0 := by rwa [sub_add_cancel]
  refine ⟨t-4,hs,uniform_boundary hs.le,uniform_price (by linarith) he,he,?_⟩
  rwa [sub_add_cancel]


/-- The matrix of extra coefficients may depend on the projection
but is shared over the summed index. -/
theorem projection_sum (P : Partition J E) (W : K → I → E)
    (B : K → I → I → ℝ) (T : J → I → I → ℝ)
    (h : ∀ j a b, T j a b ≠ 0 →
      ∑ k, ⟪P.op j (W k a), P.op j (W k b)⟫ = 0)
    (hp : ∀ k j, 0 ≤
      pairForm (B k) (P.op j ∘ W k) (P.op j ∘ W k) +
      pairForm (T j) (P.op j ∘ W k) (P.op j ∘ W k)) :
    0 ≤ ∑ k, pairForm (B k) (W k) (W k) := by
  have z (j : J) :
      ∑ k, pairForm (T j) (P.op j ∘ W k) (P.op j ∘ W k) = 0 := by
    unfold pairForm
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.mul_sum]
    by_cases hab : T j a b = 0
    · rw [hab, zero_mul]
    · exact mul_eq_zero_of_right _ (h j a b hab)
  have hh := Finset.sum_nonneg (s := Finset.univ) (fun k _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ => hp k j))
  simp only [Finset.sum_add_distrib, partition_form] at hh
  have he : ∑ k, ∑ j, pairForm (T j) (P.op j ∘ W k) (P.op j ∘ W k) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => z j
  rwa [he, add_zero] at hh

/-- Homogeneous controls after the midpoint subdivision. -/
theorem cubic_controls {a b c d u : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h₁ : 0 ≤ -5*a+18*b-9*c+2*d) (h₂ : 0 ≤ -5*d+18*c-9*b+2*a)
    (hu : 0 ≤ u) (hv : u ≤ 1) :
    0 ≤ -(3*u-1)*(3*u-2)*(3*u-3)*a/6 +
      3*u*(3*u-2)*(3*u-3)*b/2 - 3*u*(3*u-1)*(3*u-3)*c/2 +
      3*u*(3*u-1)*(3*u-2)*d/6 := by
  have he : 0 ≤ 1-u := sub_nonneg.mpr hv
  have hp : 0 ≤ (1-u)^3*a + u*(1-u)^2*(-5*a+18*b-9*c+2*d)/2 +
      u^2*(1-u)*(-5*d+18*c-9*b+2*a)/2 + u^3*d :=
    add_nonneg (add_nonneg (add_nonneg (by positivity)
      (div_nonneg (mul_nonneg (by positivity) h₁) (by norm_num)))
      (div_nonneg (mul_nonneg (by positivity) h₂) (by norm_num))) (by positivity)
  convert hp using 1
  ring

theorem quadratic_controls {a b c u : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : 0 ≤ 4*b-a-c) (hu : 0 ≤ u) (hv : u ≤ 1) :
    0 ≤ (2*u-1)*(u-1)*a - 4*u*(u-1)*b + u*(2*u-1)*c := by
  have he : 0 ≤ 1-u := sub_nonneg.mpr hv
  have hp : 0 ≤ (1-u)^2*a + u*(1-u)*(4*b-a-c) + u^2*c :=
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) h)) (by positivity)
  convert hp using 1
  ring

end Cloning.Address
end
