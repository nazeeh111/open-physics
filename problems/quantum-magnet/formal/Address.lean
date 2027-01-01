import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite address decoding in `paper/sideinfo.tex`.

The input to the quantum part is a real inner product model of normalized
Hilbert–Schmidt trace, together with the Gram matrix of the Pauli signals.
We use two necessary moment constraints on each decoder effect. The
realization by quantum channels and the replacement dynamics are external.
The classical part uses explicit transition weights. The finite bracket
holds for every Boolean group statistic, without assuming that the current
address maximizes the posterior. We derive the Fourier expansion, its
normalization and the cancellation of even levels for odd-sized majority.
The closed binomial formula for the remaining weights and the scaling
limit lie outside this file.
-/

open Finset
open scoped RealInnerProductSpace

noncomputable section
namespace Address

variable {ι X E : Type*}

section Effects

variable [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In the trace model, `unit` represents the identity and `V i` is the
traceless contribution from a Bell pair at address `i`. -/
structure Geometry (ι E : Type*) [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  unit : E
  V : ι → E
  norm_unit : ⟪unit, unit⟫ = 1
  centered : ∀ i, ⟪V i, unit⟫ = 0
  gram : ∀ i j, ⟪V i, V j⟫ = if i = j then 3 else 0

namespace Geometry

variable (G : Geometry ι E)

/-- Trace one quarter and the moment inequality implied by 0 ≤ T ≤ I. -/
def Moments (T : E) : Prop :=
  ⟪G.unit, T⟫ = 1/4 ∧ ⟪T, T⟫ ≤ ⟪G.unit, T⟫

/-- The Bell test on a single chosen data site. -/
def readSite (i : ι) : E := (1/4 : ℝ) • (G.unit + G.V i)

theorem readSite_moments (i : ι) : G.Moments (G.readSite i) := by
  have hc : ⟪G.unit, G.V i⟫ = 0 := by
    rw [real_inner_comm, G.centered]
  unfold Moments readSite
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    inner_add_right, real_inner_add_add_self, G.norm_unit, hc, G.gram, if_pos rfl]
  constructor <;> norm_num

/-- Centering the effect at its trace yields the sharp variance constant. -/
theorem effect_variance (T : E) (hT : G.Moments T) :
    ⟪T - (1/4 : ℝ) • G.unit, T - (1/4 : ℝ) • G.unit⟫ ≤ 3/16 := by
  rw [real_inner_sub_sub_self, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, G.norm_unit, real_inner_comm G.unit T]
  linarith [hT.1, hT.2]

variable [Fintype ι]

def signal (w : ι → ℝ) : E := ∑ i, w i • G.V i

theorem signal_centered (w : ι → ℝ) : ⟪G.signal w, G.unit⟫ = 0 := by
  simp [signal, sum_inner, real_inner_smul_left, G.centered]

theorem signal_site (w : ι → ℝ) (i : ι) :
    ⟪G.signal w, G.V i⟫ = w i * 3 := by
  simp [signal, sum_inner, real_inner_smul_left, G.gram, mul_ite]

theorem signal_sq (w : ι → ℝ) :
    ⟪G.signal w, G.signal w⟫ = 3 * ∑ i, w i ^ 2 := by
  change ⟪G.signal w, ∑ i, w i • G.V i⟫ = _
  rw [inner_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_right, G.signal_site]
  ring

/-- Conditional Bell overlap for survival probability q and address law w. -/
def overlap (q : ℝ) (w : ι → ℝ) (T : E) : ℝ := ⟪G.unit + q • G.signal w, T⟫

theorem readSite_exact (q : ℝ) (w : ι → ℝ) (i : ι) :
    (4 * G.overlap q w (G.readSite i) - 1)/3 = q * w i := by
  unfold overlap
  rw [inner_add_left, (G.readSite_moments i).1, real_inner_smul_left]
  unfold readSite
  rw [real_inner_smul_right, inner_add_right, G.signal_centered, G.signal_site]
  ring

/-- Cauchy–Schwarz gives the Euclidean bound for every effect. The
squared form controls either sign of the excess over the baseline. -/
theorem effect_sq (q : ℝ) (w : ι → ℝ) (T : E) (hT : G.Moments T) :
    ((4 * G.overlap q w T - 1)/3)^2 ≤ q^2 * ∑ i, w i ^ 2 := by
  have cs := (real_inner_mul_inner_self_le (G.signal w) (T - (1/4 : ℝ) • G.unit)).trans
    (mul_le_mul_of_nonneg_left (G.effect_variance T hT) real_inner_self_nonneg)
  rw [inner_sub_right, real_inner_smul_right, G.signal_centered, G.signal_sq] at cs
  rw [overlap, inner_add_left, hT.1, real_inner_smul_left]
  linarith [mul_le_mul_of_nonneg_left cs (sq_nonneg q)]

end Geometry
end Effects

section Averages

variable [Fintype X]

/-- Finite uniform average. -/
def avg (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

theorem avg_constant [Nonempty X] (r : ℝ) : avg (fun _ : X => r) = r := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := by positivity
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hc]

theorem avg_scale (c : ℝ) (f : X → ℝ) : avg (fun x => c * f x) = c * avg f := by
  rw [avg, avg, ← mul_sum]
  ring

theorem avg_sub (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  rw [avg, avg, avg, sum_sub_distrib, sub_div]

theorem avg_normalize [Nonempty X] (f : X → ℝ) :
    avg (fun x => (4 * f x - 1)/3) = (4 * avg f - 1)/3 := by
  simp_rw [div_eq_inv_mul]
  rw [avg_scale, avg_sub, avg_scale, avg_constant]

theorem avg_mono (f g : X → ℝ) (bound : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => bound i) (by positivity)

/-- Jensen's inequality for squaring, from the nonnegative variance. -/
theorem avg_sq [Nonempty X] (f g : X → ℝ) (bound : ∀ x, (f x)^2 ≤ g x) :
    (avg f)^2 ≤ avg g := by
  have h := avg_mono (fun x => 2 * avg f * f x - (avg f)^2) g
    (fun x => by dsimp; nlinarith [sq_nonneg (f x - avg f), bound x])
  rw [avg_sub, avg_scale, avg_constant] at h
  linarith

end Averages

section Kernels

variable {I Z : Type*}

/-- An independent copy of K in each coordinate. -/
def tensor [Fintype I] (K : X → Z → ℝ) (x : I → X) (z : I → Z) : ℝ :=
  ∏ i, K (x i) (z i)

variable [Fintype I] [DecidableEq I] [Fintype X]

theorem avg_product (f : X → ℝ) :
    avg (fun x : I → X => ∏ i, f (x i)) = (avg f) ^ Fintype.card I := by
  have heq := Fintype.prod_sum (κ := fun _ : I => X) (fun _ x => f x)
  rw [avg, avg, ← heq, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, div_pow]

theorem tensor_rows (K : X → X → ℝ) (rows : ∀ x, ∑ y, K x y = 1) (x : I → X) :
    ∑ y, tensor K x y = 1 := by
  unfold tensor
  rw [← Fintype.prod_sum (κ := fun _ : I => X) (fun i y => K (x i) y)]
  simp [rows]

theorem tensor_comp (K L M : X → X → ℝ)
    (comp : ∀ x z, ∑ y, K x y * L y z = M x z) (x z : I → X) :
    ∑ y, tensor K x y * tensor L y z = tensor M x z := by
  simp only [tensor, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : I => X) (fun i y => K (x i) y * L y (z i))]
  simp only [comp]

/-- Push the backward transition row at y through the address map d. -/
def posterior [DecidableEq ι] (K : X → X → ℝ) (d : X → ι) (y : X) (i : ι) : ℝ :=
  ∑ x, if d x = i then K y x else 0

variable [DecidableEq ι]

theorem tensor_posterior (K : X → X → ℝ) (d : X → ι) (y : I → X) (j : I → ι) :
    posterior (tensor K) (fun x => d ∘ x) y j = tensor (posterior K d) y j := by
  unfold tensor posterior
  rw [Fintype.prod_sum (κ := fun _ : I => X)
    (fun i x => if d x = j i then K (y i) x else 0)]
  apply sum_congr rfl
  intro x _
  by_cases h : d ∘ x = j
  · rw [if_pos h]
    exact (prod_ite_of_true (fun i _ => congrFun h i) _ _).symm
  · rw [if_neg h]
    have hne : ∃ i, d (x i) ≠ j i := by
      by_contra! heq
      exact h (funext heq)
    obtain ⟨i, hi⟩ := hne
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

/-- Probability that a uniform word and its noisy version give the same address. -/
def agreement (K : X → X → ℝ) (d : X → ι) : ℝ :=
  avg (fun y => posterior K d y (d y))

theorem tensor_agreement (K : X → X → ℝ) (d : X → ι) :
    agreement (tensor K) (fun x : I → X => d ∘ x) =
      (agreement K d) ^ Fintype.card I := by
  unfold agreement
  simp only [tensor_posterior]
  exact avg_product (I := I) (fun y => posterior K d y (d y))

variable [Fintype ι]

theorem posterior_test (K : X → X → ℝ) (d : X → ι) (y : X) (f : ι → ℝ) :
    ∑ i, posterior K d y i * f i = ∑ x, K y x * f (d x) := by
  simp only [posterior, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem posterior_rows (K : X → X → ℝ) (d : X → ι)
    (rows : ∀ y, ∑ x, K y x = 1) (y : X) : ∑ i, posterior K d y i = 1 := by
  simpa [rows] using posterior_test K d y (fun _ => 1)

/-- Two draws from the same posterior. Symmetry of K makes the
collision probability an agreement probability for the two-step chain. -/
theorem posterior_collision (K L : X → X → ℝ) (d : X → ι)
    (symm : ∀ x y, K x y = K y x)
    (comp : ∀ x z, ∑ y, K x y * K y z = L x z) :
    avg (fun y => ∑ i, (posterior K d y i)^2) = agreement L d := by
  simp only [agreement, avg, sq, posterior_test K d]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  unfold posterior
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_ite_irrel, sum_const_zero]
  have heq : ∑ y, K y x * K y z = L x z := by
    simp_rw [fun y => symm y x]
    exact comp x z
  rw [heq]

end Kernels

section Decoding

variable [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Geometry

variable (G : Geometry ι E)

/-- Average Bell overlap when the readout effect depends on the final word. -/
def recovery (q : ℝ) (K : X → X → ℝ) (d : X → ι) (T : X → E) : ℝ :=
  avg (fun y => G.overlap q (posterior K d y) (T y))

/-- Using the current address attains the lower bound. This calculation
does not require that the current address maximize the posterior. -/
theorem current_exact (q : ℝ) (K : X → X → ℝ) (d : X → ι) :
    (4 * G.recovery q K d (G.readSite ∘ d) - 1)/3 = q * agreement K d := by
  rw [recovery, ← avg_normalize]
  simp only [Function.comp_apply, G.readSite_exact, avg_scale, agreement]

theorem recovery_upper (q : ℝ) (hq : 0 ≤ q) (K L : X → X → ℝ) (d : X → ι)
    (symm : ∀ x y, K x y = K y x)
    (comp : ∀ x z, ∑ y, K x y * K y z = L x z)
    (T : X → E) (mom : ∀ y, G.Moments (T y)) :
    (4 * G.recovery q K d T - 1)/3 ≤ q * Real.sqrt (agreement L d) := by
  have h := avg_sq
    (fun y => (4 * G.overlap q (posterior K d y) (T y) - 1)/3)
    (fun y => q^2 * ∑ i, (posterior K d y i)^2)
    (fun y => G.effect_sq q _ _ (mom y))
  rw [avg_normalize, avg_scale, posterior_collision K L d symm comp] at h
  have h' := Real.le_sqrt_of_sq_le h
  rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq] at h'
  exact h'

/-- The decoder class can be a strict subset of the effects satisfying the
two moments. There is no assumption that an optimal readout exists. -/
def optimal (q : ℝ) (K : X → X → ℝ) (d : X → ι) (D : Set (X → E)) : ℝ :=
  sSup (G.recovery q K d '' D)

theorem optimal_bounds (q : ℝ) (hq : 0 ≤ q) (K L : X → X → ℝ) (d : X → ι)
    (symm : ∀ x y, K x y = K y x)
    (comp : ∀ x z, ∑ y, K x y * K y z = L x z)
    (D : Set (X → E)) (read : G.readSite ∘ d ∈ D)
    (mom : ∀ T ∈ D, ∀ y, G.Moments (T y)) :
    q * agreement K d ≤ (4 * G.optimal q K d D - 1)/3 ∧
      (4 * G.optimal q K d D - 1)/3 ≤ q * Real.sqrt (agreement L d) := by
  have mem := Set.mem_image_of_mem (G.recovery q K d) read
  have ub : ∀ s ∈ G.recovery q K d '' D, s ≤ (1 + 3*q*Real.sqrt (agreement L d))/4 := by
    rintro _ ⟨T, hT, rfl⟩
    linarith [G.recovery_upper q hq K L d symm comp T (mom T hT)]
  unfold optimal
  constructor
  · linarith [le_csSup ⟨_, ub⟩ mem, G.current_exact q K d]
  · linarith [csSup_le ⟨_, mem⟩ ub]

end Geometry
end Decoding

namespace Geometry

variable [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : Geometry ι E)

/-- The signal of a normalized mixture is linear in the address law. -/
theorem mixture (q : ℝ) (w : ι → ℝ) (hw : ∑ i, w i = 1) (T : E) :
    G.overlap q w T = ∑ i, w i * ⟪G.unit + q • G.V i, T⟫ := by
  simp only [overlap, signal, inner_add_left, sum_inner, real_inner_smul_left,
    mul_add, sum_add_distrib, ← sum_mul, hw, one_mul]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- Start with the true address d(x), expose a noisy word y and apply the
effect T(y). Reversibility under the uniform law converts this forward
overlap to its posterior expression. -/
theorem posterior_reduction [Fintype X] (q : ℝ) (K : X → X → ℝ) (d : X → ι)
    (rows : ∀ x, ∑ y, K x y = 1) (symm : ∀ x y, K x y = K y x) (T : X → E) :
    avg (fun x => ∑ y, K x y * ⟪G.unit + q • G.V (d x), T y⟫) =
      G.recovery q K d T := by
  unfold recovery avg
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  dsimp only
  rw [G.mixture q _ (posterior_rows K d rows y), posterior_test]
  apply sum_congr rfl
  intro x _
  rw [symm x y]

end Geometry

section Controls

abbrev Word (m : ℕ) := Fin m → Bool
abbrev Controls (b m : ℕ) := Fin b → Word m

/-- One unbiased bit through a symmetric channel of correlation q. -/
def bit (q : ℝ) (x y : Bool) : ℝ := if x = y then (1 + q)/2 else (1 - q)/2

variable {b m : ℕ}

def group (q : ℝ) : Word m → Word m → ℝ := tensor (bit q)
def channel (q : ℝ) : Controls b m → Controls b m → ℝ := tensor (group q)
def address (d : Word m → Bool) (y : Controls b m) : Word b := d ∘ y

/-- `p q d` specializes to the paper's majority agreement probability. -/
def p (q : ℝ) (d : Word m → Bool) : ℝ := agreement (group q) d

theorem bit_rows (q : ℝ) (x : Bool) : ∑ y, bit q x y = 1 := by
  cases x <;> simp [Fintype.sum_bool, bit] <;> ring

theorem bit_comp (q r : ℝ) (x z : Bool) :
    ∑ y, bit q x y * bit r y z = bit (q*r) x z := by
  cases x <;> cases z <;> simp [Fintype.sum_bool, bit] <;> ring

theorem channel_rows (q : ℝ) (x : Controls b m) : ∑ y, channel q x y = 1 :=
  tensor_rows (group q) (tensor_rows (bit q) (bit_rows q)) x

theorem channel_nonneg (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (x y : Controls b m) :
    0 ≤ channel q x y := by
  unfold channel group tensor
  apply prod_nonneg
  intro i _
  apply prod_nonneg
  intro j _
  unfold bit
  split <;> linarith

theorem channel_symm (q : ℝ) (x y : Controls b m) : channel q x y = channel q y x := by
  unfold channel group tensor bit
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  cases x i j <;> cases y i j <;> rfl

theorem channel_comp (q r : ℝ) (x z : Controls b m) :
    ∑ y, channel q x y * channel r y z = channel (q*r) x z :=
  tensor_comp (group q) (group r) (group (q*r))
    (tensor_comp (bit q) (bit r) (bit (q*r)) (bit_comp q r)) x z

theorem channel_agreement (q : ℝ) (d : Word m → Bool) :
    agreement (channel q) (address (b := b) d) = (p q d)^b := by
  simpa only [Fintype.card_fin] using tensor_agreement (I := Fin b) (group q) d

/-- Two posterior draws on all b groups agree with mean probability
p(q²)^b. Both the squared correlation and the b-fold power are derived. -/
theorem channel_collision (q : ℝ) (d : Word m → Bool) :
    avg (fun y : Controls b m => ∑ i, (posterior (channel q) (address d) y i)^2) =
      (p (q^2) d)^b := by
  rw [posterior_collision (channel q) (channel (q*q)) (address d)
    (channel_symm q) (channel_comp q q), channel_agreement, sq]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem read_current (G : Geometry (Word b) E) (q : ℝ) (d : Word m → Bool) :
    (4 * G.recovery q (channel q) (address d) (G.readSite ∘ address d) - 1)/3 =
      q * (p q d)^b := by
  rw [G.current_exact, channel_agreement]

/-- The finite bracket for arbitrary group statistic d, in particular
ordinary majority on odd groups. The upper factor is √(p(q²)^b), so the
exponent is b/2 even for odd b. For q in [0,1] this is a stochastic model.
The algebraic inequalities only need q ≥ 0. -/
theorem bracket (G : Geometry (Word b) E) (q : ℝ) (hq : 0 ≤ q) (d : Word m → Bool)
    (D : Set (Controls b m → E)) (read : G.readSite ∘ address d ∈ D)
    (mom : ∀ T ∈ D, ∀ y, G.Moments (T y)) :
    q * (p q d)^b ≤ (4 * G.optimal q (channel q) (address d) D - 1)/3 ∧
      (4 * G.optimal q (channel q) (address d) D - 1)/3 ≤ q * Real.sqrt ((p (q^2) d)^b) := by
  have h := G.optimal_bounds q hq (channel q) (channel (q*q)) (address d)
    (channel_symm q) (channel_comp q q) D read mom
  rw [channel_agreement, channel_agreement, ← sq] at h
  exact h

end Controls

section Spectrum

variable {m : ℕ}

/-- Sign and parity character of a Boolean word. -/
def sign (x : Bool) : ℝ := if x then 1 else -1

def walsh (s : Finset (Fin m)) (x : Word m) : ℝ := ∏ i ∈ s, sign (x i)

def coefficient (d : Word m → Bool) (s : Finset (Fin m)) : ℝ :=
  avg (fun x => walsh s x * sign (d x))

theorem bit_expansion (q : ℝ) (x y : Bool) :
    bit q x y = (1 + q * sign x * sign y)/2 := by
  cases x <;> cases y <;> simp [bit, sign] <;> ring

/-- The group kernel is diagonal in the parity characters. -/
theorem group_expansion (q : ℝ) (x y : Word m) :
    group q x y =
      (∑ s : Finset (Fin m), q ^ s.card * walsh s x * walsh s y) /
        (Fintype.card (Word m) : ℝ) := by
  simp only [group, tensor, bit_expansion, prod_div_distrib, prod_one_add,
    powerset_univ, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    walsh, Word, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

theorem group_test (q : ℝ) (d : Word m → Bool) (y : Word m) :
    ∑ x, group q y x * sign (d x) =
      ∑ s : Finset (Fin m), q ^ s.card * walsh s y * coefficient d s := by
  simp only [group_expansion, div_mul_eq_mul_div, sum_mul, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [coefficient, avg, ← mul_div_assoc, mul_sum, sum_div]
  apply sum_congr rfl
  intro x _
  ring

theorem group_correlation (q : ℝ) (d : Word m → Bool) (y : Word m) :
    2 * posterior (group q) d y (d y) - 1 =
      (∑ x, group q y x * sign (d x)) * sign (d y) := by
  have rows : ∑ x, group q y x = 1 := tensor_rows (bit q) (bit_rows q) y
  rw [← rows, posterior, mul_sum, ← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro x _
  cases d x <;> cases d y <;> simp [sign] <;> ring

theorem avg_sum {J : Type*} [Fintype X] [Fintype J] (f : X → J → ℝ) :
    avg (fun x => ∑ j, f x j) = ∑ j, avg (fun x => f x j) := by
  unfold avg
  rw [sum_comm, sum_div]

/-- Exact noise stability polynomial for every Boolean statistic. The
Fourier weights are squared coefficients and the exponents are subset sizes. -/
theorem stability (q : ℝ) (d : Word m → Bool) :
    2 * p q d - 1 = ∑ s : Finset (Fin m), q ^ s.card * (coefficient d s)^2 := by
  calc
    _ = avg (fun y => 2 * posterior (group q) d y (d y) - 1) := by
      rw [avg_sub, avg_scale, avg_constant]
      rfl
    _ = _ := by
      simp only [group_correlation, group_test, sum_mul]
      rw [avg_sum]
      apply sum_congr rfl
      intro s _
      have eq : ∀ y, q ^ s.card * walsh s y * coefficient d s * sign (d y) =
          (q ^ s.card * coefficient d s) * (walsh s y * sign (d y)) := by
        intro y
        ring
      simp only [eq, avg_scale]
      change q ^ s.card * coefficient d s * coefficient d s = _
      ring

theorem group_one (x y : Word m) : group 1 x y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    norm_num [group, tensor, bit]
  · rw [if_neg h]
    have hne : ∃ i, x i ≠ y i := by
      by_contra! heq
      exact h (funext heq)
    obtain ⟨i, hi⟩ := hne
    unfold group tensor
    apply prod_eq_zero (mem_univ i)
    simp [bit, hi]

theorem agreement_one (d : Word m → Bool) : p 1 d = 1 := by
  have hrow : ∀ y, posterior (group 1) d y (d y) = 1 := by
    intro y
    rw [posterior, sum_eq_single y]
    · simp [group_one]
    · intro x _ hne
      simp [group_one, Ne.symm hne]
    · simp
  simp only [p, agreement, hrow, avg_constant]

theorem parseval (d : Word m → Bool) :
    ∑ s : Finset (Fin m), (coefficient d s)^2 = 1 := by
  have h := stability 1 d
  rw [agreement_one] at h
  simpa only [one_pow, one_mul, mul_one, show (2:ℝ) - 1 = 1 by norm_num] using h.symm

theorem agreement_mono (d : Word m → Bool) (q r : ℝ) (hq : 0 ≤ q) (hqr : q ≤ r) :
    p q d ≤ p r d := by
  have h : 2 * p q d - 1 ≤ 2 * p r d - 1 := by
    rw [stability, stability]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hq hqr s.card) (sq_nonneg _)
  linarith

/-- Reversing every bit is a permutation of the uniform words. -/
def reverseBits : Word m ≃ Word m where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def votes (x : Word m) : ℕ := ∑ i, if x i then 1 else 0

/-- A majority bit set by strictly more than half of the votes. -/
def majority (x : Word m) : Bool := decide (m < 2 * votes x)

theorem votes_reverse (x : Word m) : votes x + votes (reverseBits x) = m := by
  rw [votes, votes, ← sum_add_distrib]
  calc
    _ = ∑ _ : Fin m, (1:ℕ) := by
      apply sum_congr rfl
      intro i _
      change (if x i then 1 else 0) + (if !(x i) then 1 else 0) = 1
      cases x i <;> rfl
    _ = _ := by simp

theorem majority_reverse (hm : Odd m) (x : Word m) :
    majority (reverseBits x) = !(majority x) := by
  have h := votes_reverse x
  obtain ⟨k, hk⟩ := hm
  unfold majority
  by_cases he : m < 2 * votes x
  · rw [decide_eq_true he, decide_eq_false (by omega : ¬ m < 2 * votes (reverseBits x))]
    rfl
  · rw [decide_eq_false he, decide_eq_true (by omega : m < 2 * votes (reverseBits x))]
    rfl

theorem sign_not (x : Bool) : sign (!x) = - sign x := by
  cases x <;> simp [sign]

theorem walsh_reverse (s : Finset (Fin m)) (x : Word m) :
    walsh s (reverseBits x) = (-1)^s.card * walsh s x := by
  change (∏ i ∈ s, sign (!(x i))) = _
  simp only [sign_not, prod_neg, walsh]

/-- Reversal cancels all even Fourier levels of odd-sized majority. -/
theorem majority_even (hm : Odd m) (s : Finset (Fin m)) (hs : Even s.card) :
    coefficient majority s = 0 := by
  let f : Word m → ℝ := fun x => walsh s x * sign (majority x)
  have h : ∑ x, f x = ∑ x, -f x := by
    apply Fintype.sum_equiv reverseBits
    intro x
    dsimp only [f]
    rw [walsh_reverse, majority_reverse hm, sign_not, hs.neg_one_pow]
    ring
  rw [sum_neg_distrib] at h
  have hz : ∑ x, f x = 0 := by linarith
  change (∑ x, f x) / (Fintype.card (Word m) : ℝ) = 0
  rw [hz, zero_div]

/-- For odd group sizes every nonzero level lies between 1 and m. -/
theorem majority_bounds (hm : Odd m) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q^m ≤ 2 * p q (majority (m := m)) - 1 ∧
      2 * p q (majority (m := m)) - 1 ≤ q := by
  have mass (c : ℝ) :
      ∑ s : Finset (Fin m), c * (coefficient majority s)^2 = c := by
    rw [← mul_sum, parseval, mul_one]
  rw [stability]
  constructor
  · calc
      _ = _ := (mass (q^m)).symm
      _ ≤ _ := by
        apply sum_le_sum
        intro s _
        have hcard : s.card ≤ m := by
          simpa only [Fintype.card_fin] using card_le_univ s
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hq hq' hcard) (sq_nonneg _)
  · calc
      _ ≤ ∑ s : Finset (Fin m), q * (coefficient majority s)^2 := by
        apply sum_le_sum
        intro s _
        by_cases he : s.card = 0
        · have hz := majority_even hm s (by rw [he]; exact Even.zero)
          simp [hz]
        have hle : q^s.card ≤ q := by
          simpa using pow_le_pow_of_le_one hq hq' (show 1 ≤ s.card by omega)
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = _ := mass q

end Spectrum

-- Proof dependencies
#print axioms Geometry.readSite_moments
#print axioms Geometry.effect_variance
#print axioms Geometry.signal_centered
#print axioms Geometry.signal_site
#print axioms Geometry.signal_sq
#print axioms Geometry.readSite_exact
#print axioms Geometry.effect_sq
#print axioms avg_constant
#print axioms avg_scale
#print axioms avg_sub
#print axioms avg_normalize
#print axioms avg_mono
#print axioms avg_sq
#print axioms avg_product
#print axioms tensor_rows
#print axioms tensor_comp
#print axioms tensor_posterior
#print axioms tensor_agreement
#print axioms posterior_test
#print axioms posterior_rows
#print axioms posterior_collision
#print axioms Geometry.current_exact
#print axioms Geometry.recovery_upper
#print axioms Geometry.optimal_bounds
#print axioms Geometry.mixture
#print axioms Geometry.posterior_reduction
#print axioms bit_rows
#print axioms bit_comp
#print axioms channel_rows
#print axioms channel_nonneg
#print axioms channel_symm
#print axioms channel_comp
#print axioms channel_agreement
#print axioms channel_collision
#print axioms read_current
#print axioms bracket
#print axioms bit_expansion
#print axioms group_expansion
#print axioms group_test
#print axioms group_correlation
#print axioms avg_sum
#print axioms stability
#print axioms group_one
#print axioms agreement_one
#print axioms parseval
#print axioms agreement_mono
#print axioms votes_reverse
#print axioms majority_reverse
#print axioms sign_not
#print axioms walsh_reverse
#print axioms majority_even
#print axioms majority_bounds

end Address
