import Cloning.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Matching in the four-setting array problem

Soundness of a row certificate for arbitrary finite-dimensional real
vector lists. The two scalar matrices and the construction from gates
are supplied separately. The proof keeps the simultaneous transpose
of the two lists, including the entries on distinct columns.
-/

namespace Cloning.Matching
noncomputable section
open scoped RealInnerProductSpace

abbrev I := Fin 4
abbrev Cell := I × I
abbrev Coeff := Cell → Cell → ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Positive (M : Coeff) : Prop :=
  ∀ x : Cell → ℝ, 0 ≤ ∑ i, ∑ j, M i j * (x i * x j)

def form (M : Coeff) (R S : Cell → E) : ℝ :=
  ∑ i, ∑ j, M i j * ⟪R i, S j⟫

theorem onVectors [FiniteDimensional ℝ E] {M : Coeff} (h : Positive M) (R : Cell → E) :
    0 ≤ form M R R := by
  let b := stdOrthonormalBasis ℝ E
  have hp := Finset.sum_nonneg (s := Finset.univ)
    (fun k _ => h (fun i => ⟪b k, R i⟫))
  rw [Finset.sum_comm] at hp
  unfold form
  apply le_trans hp
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [← b.sum_inner_mul_inner (R i) (R j)]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (b k) (R i)]

theorem bilinear (M N : Coeff) (R S : Cell → E) :
    form (fun a b => M a b + N a b) R S = form M R S + form N R S := by
  simp only [form, add_mul, Finset.sum_add_distrib]

theorem symmetric (M : Coeff) (R S : Cell → E) (h : ∀ i j, M i j = M j i) :
    form M R S = form M S R := by
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h b a, real_inner_comm]

/-- The two simultaneous transposes cancel even for a nonsymmetric correction. -/
theorem flip (N : Coeff) (R S : Cell → E)
    (h : ∀ i j, ⟪R i, S j⟫ = ⟪R i.swap, S j.swap⟫) :
    form (fun i j => N i j - N i.swap j.swap) R S = 0 := by
  simp only [form, sub_mul, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  refine Fintype.sum_equiv (Equiv.prodComm I I) _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.prodComm I I) _ _ fun j => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_swap]
  rw [h i j]

/-- Adding the positive forms on the sum and difference gives the comparison. -/
theorem twoSigns [FiniteDimensional ℝ E] (L V : Coeff)
    (hp : Positive (fun i j => L i j - V i j))
    (hn : Positive (fun i j => L i j + V i j))
    (sym : ∀ i j, V i j = V j i) (R S : Cell → E) :
    2 * form V R S ≤ form L R R + form L S S := by
  have a := onVectors hp (fun i => R i + S i)
  have b := onVectors hn (fun i => R i - S i)
  have h : form (fun i j => L i j - V i j) (fun i => R i + S i) (fun i => R i + S i) +
      form (fun i j => L i j + V i j) (fun i => R i - S i) (fun i => R i - S i) =
      2 * (form L R R + form L S S - form V R S - form V S R) := by
    simp only [form, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  linarith only [h, a, b, symmetric V R S sym]

def row (D : I → I → I → ℝ) : Coeff :=
  fun i j => if i.1 = j.1 then D i.1 i.2 j.2 else 0

def SameRows (R : Cell → E) : Prop :=
  ∀ i j k : I, ⟪R (i,j), R (i,k)⟫ = ⟪R (0,j), R (0,k)⟫

def average (R : Cell → E) : ℝ :=
  (∑ i : I, ∑ j : I, ⟪R (0,i), R (0,j)⟫) / 16

theorem rowMass (D : I → I → I → ℝ) (q : ℝ) (a : I → ℝ)
    (weights : ∑ j, a j = 1)
    (block : ∀ j k, ∑ i, D i j k = (if j = k then a j else 0) - q/16)
    (R : Cell → E) (same : SameRows R) (unit : ∀ i, ⟪R i, R i⟫ = 1) :
    form (row D) R R = 1 - q * average R := by
  have h : form (row D) R R =
      ∑ i : I, ∑ j : I, ∑ k : I, D i j k * ⟪R (0,j), R (0,k)⟫ := by
    simp only [form, Fintype.sum_prod_type, row]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [ite_mul, same i j k]
  rw [h, Finset.sum_comm]
  have aux (j : I) : (∑ i : I, ∑ k : I, D i j k * ⟪R (0,j), R (0,k)⟫) =
      a j - q/16 * ∑ k : I, ⟪R (0,j), R (0,k)⟫ := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, block, sub_mul, Finset.sum_sub_distrib]
    simp [ite_mul, unit, Finset.mul_sum]
  simp_rw [aux]
  rw [Finset.sum_sub_distrib, weights, ← Finset.mul_sum]
  unfold average
  ring

def corr (H : I → I → ℝ) (R S : Cell → E) : ℝ :=
  (∑ i, ∑ j, H i j * ⟪R (i,i), S (j,j)⟫) / 8

def g (R S : Cell → E) : ℝ :=
  (average R + average S) / 2

def u (R S : Cell → E) : ℝ :=
  g R S / 2 + ((∑ i, ⟪R i, S (0,0)⟫) + (∑ j, ⟪R (0,0), S j⟫)) / 64

def cross (H : I → I → ℝ) (t p μ : ℝ) : Coeff :=
  fun i j =>
    (if i.1 = i.2 then if j.1 = j.2 then t/8 * H i.1 j.1 else 0 else 0) +
    ((if i = (0,0) then p*μ/64 else 0) + (if j = (0,0) then p*μ/64 else 0))

theorem crossMass (H : I → I → ℝ) (t p μ : ℝ) (R S : Cell → E) :
    form (cross H t p μ) R S = t * corr H R S + p*μ*(u R S - g R S/2) := by
  unfold cross
  rw [bilinear, bilinear]
  have diag : form (fun i j => if i.1 = i.2 then
      if j.1 = j.2 then t/8 * H i.1 j.1 else 0 else 0) R S = t * corr H R S := by
    have h : (∑ i : I, ∑ m : I, ∑ j : I, ∑ n : I,
        (if i = m then if j = n then t/8 * H i j else 0 else 0) * ⟪R (i,m), S (j,n)⟫) =
        ∑ i : I, ∑ j : I, t/8 * H i j * ⟪R (i,i), S (j,j)⟫ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [ite_mul]
      · intro m _ ne
        simp [Ne.symm ne]
      · simp
    simp only [form, Fintype.sum_prod_type, corr]
    rw [h]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [diag]
  simp only [form, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, u]
  rw [Finset.sum_comm (f := fun i j => if i = ((0,0) : Cell)
    then p * μ / 64 * ⟪R i, S j⟫ else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum]
  ring

def adjusted (H : I → I → ℝ) (t p μ : ℝ) (N : Coeff) : Coeff :=
  fun i j => cross H t p μ i j + (N i j - N i.swap j.swap)

/-- The scalar matrix tests imply the vector-list inequality in every finite
real dimension. N denotes the symmetrized correction before subtracting its
simultaneous transpose. Inputs D, N and the scalar positivity checks are
external to this theorem. -/
theorem score [FiniteDimensional ℝ E]
    (H : I → I → ℝ) (t p μ : ℝ) (D : I → I → I → ℝ) (N : Coeff) (a : I → ℝ)
    (weights : ∑ j, a j = 1)
    (block : ∀ j k, ∑ i, D i j k = (if j = k then a j else 0) - p*(1-μ/2)/16)
    (sym : ∀ i j, adjusted H t p μ N i j = adjusted H t p μ N j i)
    (hp : Positive (fun i j => row D i j - adjusted H t p μ N i j))
    (hn : Positive (fun i j => row D i j + adjusted H t p μ N i j))
    (R S : Cell → E) (r : SameRows R) (s : SameRows S)
    (ur : ∀ i, ⟪R i, R i⟫ = 1) (us : ∀ i, ⟪S i, S i⟫ = 1)
    (swap : ∀ i j, ⟪R i, S j⟫ = ⟪R i.swap, S j.swap⟫) :
    t * corr H R S + p * (g R S - μ*(g R S-u R S)) ≤ 1 := by
  have h := twoSigns _ _ hp hn sym R S
  rw [rowMass D _ a weights block R r ur, rowMass D _ a weights block S s us] at h
  unfold adjusted at h
  rw [bilinear, flip N R S swap, crossMass] at h
  unfold g at h ⊢
  linarith only [h]

/-- The last three orbit residuals vanish exactly. The value and its
two derivatives are the hypotheses obtained on the plane example. -/
theorem residuals (a b d c₁ b₁ c₂ b₂ : ℝ) (hc : 0 < c₁) (unit : c₂^2+b₂^2 = 1)
    (value : 6*(c₂*a+b₂*d)+3*b₁*b = 0)
    (alpha : 6*(b₂*a-c₂*d)-3*c₁*b = 0)
    (theta : -12*(b₂*a-c₂*d)+3*c₁*b = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  have h : c₁*b = 0 := by linarith only [alpha,theta]
  have hb := (mul_eq_zero.mp h).resolve_left hc.ne'
  subst b
  have k : c₂*a + b₂*d = 0 := by linarith only [value]
  have l : b₂*a - c₂*d = 0 := by linarith only [alpha]
  refine ⟨?_,rfl,?_⟩
  · linear_combination c₂*k + b₂*l - a*unit
  · linear_combination b₂*k - c₂*l - d*unit

/-- Algebraic elimination of the optimizing phase, with the squared modulus
of the two harmonics and their real pairing supplied in scalar form. -/
theorem phase (t p μ h k m : ℝ) :
    t^2*k + t*p*μ*m + (p*μ*h/2)^2 - (1-p*(1-μ/2)*h)^2 =
    t^2*k - (1-p*h)^2 - μ*p*(h*(1-p*h) - t*m) := by ring

theorem harmonics (c v : ℝ) (circle : c^2+v^2 = 1) :
    let x := 2*c^2-1
    let y := 2*c*v
    let a := (1+6*x-3*(x*x-y*y))/8
    let b := (6*y-6*x*y)/8
    a*a + b*b = 1-3*c^4/4 ∧
    a*((1+3*c)^2-(3*v)^2)/16 + b*(2*(1+3*c)*(3*v))/16 =
      (8+12*c-9*c^3-3*c^4)/16 := by
  dsimp only
  constructor
  · ring_nf
    simp only [show v^4 = (1-c^2)^2 by rw [← show v^2 = 1-c^2 by linarith]; ring,
      show v^2 = 1-c^2 by linarith]
    ring
  · ring_nf
    rw [show v^4 = (1-c^2)^2 by rw [← show v^2 = 1-c^2 by linarith]; ring]
    rw [show v^2 = 1-c^2 by linarith]
    ring

def polyF (c s : ℝ) : ℝ :=
  -s^3+s^2+14*s+12+6*(s+4)*c-18*c^3-3*(s+1)*c^4

theorem contact (c s : ℝ) :
    (4-3*c^4)*(s-1)-s^2*(s-1)+2*s*(5+3*c)+2*(8+12*c-9*c^3-3*c^4) =
    polyF c s := by
  unfold polyF
  ring

theorem stationary (c s : ℝ) (h : s*(1-2*c^3) = 9*c^2+2*c^3-4) :
    6*(s+4)-54*c^2-12*(s+1)*c^3 = 0 := by
  linear_combination 6*h

/-- Interpolation and both replacement errors in the normalization of the
unscaled test. The second input is the norm bound for the correlation. -/
theorem variation (s f R A U B ε : ℝ) (hs : 1 < s) (hf : f ≤ s)
    (fixed : (f-1)*A+16*B ≤ f*(f-1)) (ha : A ≤ 2)
    (corrError : R-A ≤ 4*ε) (readError : 2*(U-B) ≤ 6*ε) :
    (s-1)*(R-s)+16*U ≤ -(s-f)*(s+f-3) + (4*(s-1)+48)*ε := by
  have hk := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hf)
  have hr := mul_le_mul_of_nonneg_left corrError (sub_nonneg.mpr hs.le)
  linarith only [fixed, hk, hr, readError]

theorem necessary (s f ε : ℝ) (hs : 519704/100000 ≤ s) (hs' : s ≤ 519705/100000)
    (hf : 518603/100000 ≤ f) (hf' : f ≤ 518604/100000)
    (h : (s-f)*(s+f-3) ≤ (4*(s-1)+48)*ε) : 1/800 < ε := by
  by_contra! hε
  have a : 11/1000 ≤ s-f := by linarith
  have b : 738/100 ≤ s+f-3 := by linarith
  have l := mul_le_mul a b (by norm_num) (by linarith)
  have k := mul_le_mul_of_nonneg_left hε (by linarith : 0 ≤ 4*(s-1)+48)
  linarith only [h, hs', l, k]

/-- The majorant applied to the correlation on the interval [-1,1]. -/
theorem hermite (t x : ℝ) (ht : 0 ≤ t) (hx : x ≤ 1) :
    (1-t)*(1+t/2)^2 ≤ (1-3*t^2/4+t*(x+t*x^2))*(1-t*x) := by
  have h : 0 ≤ t^3 * (1-x) * (x+1/2)^2 :=
    mul_nonneg (mul_nonneg (pow_nonneg ht _) (sub_nonneg.mpr hx)) (sq_nonneg _)
  linarith only [h]

theorem extra (t z : ℝ) (ht : 0 ≤ t)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z - (1-t)*(1/2-z)^2 ≤ 1 - (1-t)/4 := by
  have h : 0 ≤ (1-z) * (1-z+t*z) := by
    have h₁ : 0 ≤ 1-z := by linarith
    exact mul_nonneg h₁ (add_nonneg h₁ (mul_nonneg ht hz))
  linarith only [h]

theorem margin (t : ℝ) (ht : 0 < t) (hu : t ≤ 2/5) :
    1/15 ≤ 1/t-1-t/4-2*t/(1-t) := by
  have hi : (5:ℝ)/2 ≤ 1/t := (le_div_iff₀ ht).mpr (by linarith)
  have hq : 2*t/(1-t) ≤ 4/3 :=
    (div_le_iff₀ (by linarith : 0 < 1-t)).mpr (by linarith)
  linarith only [hu, hi, hq]

theorem sharp (t : ℝ) : t*(1+2*t) + (2-t-t^2) = 2+t^2 := by ring

/-- Scalar bilinear form of a certificate matrix. -/
def eval₂ (M : Coeff) (x y : Cell → ℝ) := ∑ i, ∑ j, M i j * (x i * y j)

theorem shift (M : Coeff) (q x : Cell → ℝ) (a : ℝ)
    (ker : ∀ i, ∑ j, M i j * q j = 0) (sym : ∀ i j, M i j = M j i) :
    eval₂ M (fun i => x i - a*q i) (fun i => x i - a*q i) = eval₂ M x x := by
  have hk (v : Cell → ℝ) : eval₂ M v q = 0 := by
    unfold eval₂
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [show ∀ j, M i j * (v i * q j) = v i * (M i j * q j) by intro j; ring]
    rw [← Finset.mul_sum, ker, mul_zero]
  have hf : eval₂ M q x = eval₂ M x q := by
    unfold eval₂
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sym j i, mul_comm (q j)]
  have expand : eval₂ M (fun i => x i - a*q i) (fun i => x i - a*q i) =
      eval₂ M x x - a*eval₂ M x q - a*eval₂ M q x + a^2*eval₂ M q q := by
    simp only [eval₂, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [expand, hf, hk x, hk q]
  ring

/-- A positive rank-one update and an exact kernel suffice. -/
theorem fromUpdate (M : Coeff) (q : Cell → ℝ)
    (norm : 0 < ∑ i, q i * q i)
    (ker : ∀ i, ∑ j, M i j * q j = 0) (sym : ∀ i j, M i j = M j i)
    (update : ∀ x : Cell → ℝ, (∑ i, (x i)^2)/2000 ≤
      eval₂ M x x + (∑ i, q i * x i)^2/64) : Positive M := by
  intro x
  let a := (∑ i, q i*x i)/(∑ i, q i*q i)
  let v : Cell → ℝ := fun i => x i - a*q i
  have h : (∑ i, q i * v i) = 0 := by
    simp only [v, mul_sub, Finset.sum_sub_distrib]
    simp_rw [show ∀ i, q i * (a * q i) = a * (q i * q i) by intro i; ring]
    rw [← Finset.mul_sum, show a * (∑ i, q i * q i) = ∑ i, q i*x i from
      div_mul_cancel₀ _ norm.ne', sub_self]
  have bound := update v
  rw [h, show eval₂ M v v = eval₂ M x x from shift M q x a ker sym] at bound
  have hn : 0 ≤ ∑ i, (v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change 0 ≤ eval₂ M x x
  linarith only [hn,bound]

/-- Intertwining on a common state, with a self-adjoint involution on
the other side, controls the square of the first operator. -/
theorem transfer (T S : E →ₗ[ℝ] E) (x : E)
    (comm : ∀ y, T (S y) = S (T y)) (sq : ∀ y, S (S y) = y)
    (ct : ∀ y, ‖T y‖ ≤ (7/5)*‖y‖) (cs : ∀ y, ‖S y‖ ≤ ‖y‖) :
    ‖T (T x) - x‖ ≤ (12/5)*‖T x - S x‖ := by
  have h : T (T x) - x = T (T x - S x) + S (T x - S x) := by
    rw [map_sub, map_sub, comm, sq]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (by linarith only [ct (T x-S x), cs (T x-S x)])

theorem weightedCross (t dₓ dᵤ hₓ hᵤ g : ℝ)
    (ht : t < 1)
    (first : 2*g ≤ (hₓ-dₓ)/2+2*(hᵤ-dᵤ)+(1-t)*dₓ/2+2*dᵤ/(1-t)) :
    2*g ≤ (hₓ-t*dₓ)/2+2*(hᵤ+t/(1-t)*dᵤ) := by
  have h : (1-t) ≠ 0 := by linarith
  have e := div_mul_cancel₀ t h
  have r := div_mul_cancel₀ (2*dᵤ) h
  have eq : 2*dᵤ/(1-t) = 2*dᵤ + 2*(t/(1-t))*dᵤ := by
    apply mul_right_cancel₀ h
    rw [r]
    linear_combination -2*dᵤ*e
  rw [eq] at first
  linarith only [first]

/-- Combining the three orthogonal components in the compression proof. -/
theorem combine (t A B c D M u v x : ℝ)
    (center : A ≤ (1/2+3*t/4)*x - D)
    (cross : B ≤ D + 2*M)
    (singles : c ≤ 2*((1/2+t+t/(1-t))*(u+v)-M)+(1-t)*(u+v)) :
    A+B+c ≤ (1/2+3*t/4)*x+(2+t+2*t/(1-t))*(u+v) := by
  have eq : 2*t/(1-t) = 2*(t/(1-t)) := by rw [mul_div_assoc]
  rw [eq]
  linarith only [center,cross,singles]

end
end Cloning.Matching
