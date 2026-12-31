import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A dual-rail quadratic witness

All amplitudes and all the matrix entries used in this test are real.  We order
the three bits as the depolarizing input followed by the two damping inputs.
A kernel lists the output on each input matrix unit, with the input indices
first.  The parameter `q` is the total probability of a nonidentity Pauli.
-/

noncomputable section
open Matrix
open scoped Matrix

namespace QubitCapacity.Rail

abbrev Bits := Bool × Bool × Bool
abbrev M := Matrix Bits Bits ℝ
abbrev Kernel (ι κ : Type) := ι → ι → κ → κ → ℝ

/-- Linear extension of the action on matrix units. -/
def applyMap {ι κ : Type} [Fintype ι] (T : Kernel ι κ) (X : Matrix ι ι ℝ) :
    Matrix κ κ ℝ :=
  Matrix.of fun i j => ∑ a, ∑ b, X a b * T a b i j

def t (q : ℝ) := 1 - 4 * q / 3
def p (q : ℝ) := 1 - 2 * q / 3
def r (q : ℝ) := 2 * q / 3
def s : ℝ := √(1 / 2 : ℝ)

theorem s_sq : s * s = 1 / 2 := Real.mul_self_sqrt (by norm_num)

/-- The depolarizing channel in the form `t X + r Tr(X) I`. -/
def dep (q : ℝ) : Kernel Bool Bool := fun a b i j =>
  (if i = a ∧ j = b then t q else 0) + (if a = b ∧ i = j then r q else 0)

/-- Half-amplitude damping. True denotes the excited state. -/
def damp : Kernel Bool Bool := fun a b i j =>
  if a = b then
    if a then (if i = j then 1 / 2 else 0)
    else (if i = false ∧ j = false then 1 else 0)
  else if i = a ∧ j = b then s else 0

def K₀ (i a : Bool) : ℝ := if i = a then (if a then s else 1) else 0
def K₁ (i a : Bool) : ℝ := if i = false ∧ a = true then s else 0

theorem damp_kraus (a b i j : Bool) :
    damp a b i j = K₀ i a * K₀ j b + K₁ i a * K₁ j b := by
  cases a <;> cases b <;> cases i <;> cases j <;> simp [damp, K₀, K₁, s_sq]

/-- X flips both indices, Z contributes the relative sign, and Y does both. -/
theorem dep_pauli (q : ℝ) (a b i j : Bool) :
    dep q a b i j =
      (1 - q) * (if i = a ∧ j = b then 1 else 0) +
      (q / 3) * ((if i = !a ∧ j = !b then 1 else 0) +
        (if i = !a ∧ j = !b then (if a = b then 1 else -1) else 0) +
        (if i = a ∧ j = b then (if a = b then 1 else -1) else 0)) := by
  cases a <;> cases b <;> cases i <;> cases j <;> simp [dep, t, r] <;> ring

def channel (q : ℝ) : Kernel Bits Bits := fun a b i j =>
  dep q a.1 b.1 i.1 j.1 *
    (damp a.2.1 b.2.1 i.2.1 j.2.1 * damp a.2.2 b.2.2 i.2.2 j.2.2)

def u : Bits → ℝ
  | (false, false, true) | (true, true, false) => s
  | _ => 0

def v : Bits → ℝ
  | (false, false, true) => s
  | (true, true, false) => -s
  | _ => 0

theorem orthonormal : u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 := by
  norm_num [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, u, v, s_sq]

/-- Entries on 001, 110, 101, 010, 000, 100, then the two coherences
between 001 and 110. The unused rows and columns vanish. -/
def slots (a b c d e f x y : ℝ) : M := Matrix.of fun i j =>
  match i, j with
  | (false,false,true), (false,false,true) => a
  | (true,true,false), (true,true,false) => b
  | (true,false,true), (true,false,true) => c
  | (false,true,false), (false,true,false) => d
  | (false,false,false), (false,false,false) => e
  | (true,false,false), (true,false,false) => f
  | (false,false,true), (true,true,false) => x
  | (true,true,false), (false,false,true) => y
  | _, _ => 0

def rho (q : ℝ) : M :=
  slots (p q / 4) (p q / 4) (r q / 4) (r q / 4) (1/4) (1/4) (t q / 4) (t q / 4)

def transition (q : ℝ) : M :=
  slots (p q / 4) (-p q / 4) (r q / 4) (-r q / 4)
    (t q / 4) (-t q / 4) (t q / 4) (-t q / 4)

def witness (q : ℝ) : M :=
  slots (1/2) (-1/2) (1/2) (-1/2)
    (t q / 2) (-t q / 2) (t q / (2 * p q)) (-t q / (2 * p q))

private theorem u_expand (T : Kernel Bits Bits) (i j : Bits) :
    applyMap T (vecMulVec u u) i j =
      (1/2 : ℝ) * T (true,true,false) (true,true,false) i j +
      1/2 * T (true,true,false) (false,false,true) i j +
      (1/2 * T (false,false,true) (true,true,false) i j +
      1/2 * T (false,false,true) (false,false,true) i j) := by
  simp [applyMap, vecMulVec_apply, Fintype.sum_prod_type, Fintype.sum_bool, u, s_sq]

private theorem v_expand (T : Kernel Bits Bits) (i j : Bits) :
    applyMap T (vecMulVec v u) i j =
      (- (1/2 : ℝ)) * T (true,true,false) (true,true,false) i j +
      (-(1/2)) * T (true,true,false) (false,false,true) i j +
      (1/2 * T (false,false,true) (true,true,false) i j +
      1/2 * T (false,false,true) (false,false,true) i j) := by
  simp [applyMap, vecMulVec_apply, Fintype.sum_prod_type, Fintype.sum_bool, u, v, s_sq]

theorem reference_output (q : ℝ) : applyMap (channel q) (vecMulVec u u) = rho q := by
  apply Matrix.ext
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  rw [u_expand]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [channel, damp, dep, rho, slots, s_sq, t, r, p] <;> ring

theorem transition_output (q : ℝ) :
    applyMap (channel q) (vecMulVec v u) = transition q := by
  apply Matrix.ext
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  rw [v_expand]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [channel, damp, dep, transition, slots, s_sq, t, r, p] <;> ring

theorem rho_symmetric (q : ℝ) : (rho q)ᵀ = rho q := by
  apply Matrix.ext
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem rho_trace (q : ℝ) : (rho q).trace = 1 := by
  simp [trace, diag, Fintype.sum_prod_type, Fintype.sum_bool, rho, slots, p, r]
  ring

theorem p_pos {q : ℝ} (hq : q ≤ 1) : 0 < p q := by
  unfold p
  linarith

/- The only nonscalar block uses the two occupied inputs. -/
set_option maxHeartbeats 500000 in
private theorem slots_mul (a b c d e f x y i j k l m n h g : ℝ) :
    slots a b c d e f x y * slots i j k l m n h g =
      slots (x*g + a*i) (b*j + y*h) (c*k) (d*l) (e*m) (f*n)
        (x*j + a*h) (b*g + y*i) := by
  apply Matrix.ext
  rintro ⟨a₁,b₁,c₁⟩ ⟨d₁,e₁,f₁⟩
  cases a₁ <;> cases b₁ <;> cases c₁ <;> cases d₁ <;> cases e₁ <;> cases f₁ <;>
    simp only [mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, slots, of_apply,
      mul_zero, zero_mul, zero_add, add_zero]

private theorem slots_add (a b c d e f x y i j k l m n h g : ℝ) :
    slots a b c d e f x y + slots i j k l m n h g =
      slots (a+i) (b+j) (c+k) (d+l) (e+m) (f+n) (x+h) (y+g) := by
  apply Matrix.ext
  rintro ⟨a₁,b₁,c₁⟩ ⟨d₁,e₁,f₁⟩
  cases a₁ <;> cases b₁ <;> cases c₁ <;> cases d₁ <;> cases e₁ <;> cases f₁ <;>
    simp only [add_apply, slots, of_apply, zero_add]

private theorem slots_congr {a b c d e f x y i j k l m n h g : ℝ}
    (ha : a = i) (hb : b = j) (hc : c = k) (hd : d = l) (he : e = m) (hf : f = n)
    (hx : x = h) (hy : y = g) :
    slots a b c d e f x y = slots i j k l m n h g := by
  rw [ha, hb, hc, hd, he, hf, hx, hy]

theorem sylvester (q : ℝ) (hq : q ≤ 1) :
    rho q * witness q + witness q * rho q = transition q := by
  have hp := (p_pos hq).ne'
  unfold rho witness transition
  rw [slots_mul, slots_mul, slots_add]
  apply slots_congr
  all_goals field_simp [hp]
  all_goals ring

/-- Frobenius pairing of the transition with a Sylvester solution. -/
def ratio (q : ℝ) : ℝ := ((transition q)ᵀ * witness q).trace

theorem ratio_formula (q : ℝ) :
    ratio q = (1 + t q ^ 2 + t q ^ 2 / p q) / 4 := by
  have h : r q = 1 - p q := by unfold r p; ring
  simp [ratio, trace, diag, mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    transition, witness, slots, h]
  ring

theorem excess (q : ℝ) (hq : q ≤ 1) :
    2 * ratio q - 1 =
      (32 * q ^ 3 - 144 * q ^ 2 + 144 * q - 27) / (18 * (2 * q - 3)) := by
  rw [ratio_formula]
  have hp := (p_pos hq).ne'
  have hq' : 2 * q - 3 ≠ 0 := by linarith
  field_simp
  unfold p t
  ring

def q₀ : ℝ := 4873 / 20000

theorem excess_exact : 2 * ratio q₀ - 1 = 36723383 / 11307150000000 := by
  rw [excess q₀ (by norm_num [q₀])]
  norm_num [q₀]

theorem strict : 1 / 2 < ratio q₀ := by
  linarith [excess_exact]

/-- The sign check also characterizes the entire range of this witness. -/
theorem strict_iff {q : ℝ} (hq : q ≤ 1) :
    1/2 < ratio q ↔ 32 * q ^ 3 - 144 * q ^ 2 + 144 * q - 27 < 0 := by
  have hd : 18 * (2 * q - 3) < 0 := by linarith
  rw [← (eq_div_iff hd.ne).mp (excess q hq)]
  constructor
  · intro h
    exact mul_neg_of_pos_of_neg (by linarith) hd
  · intro h
    by_contra hz
    exact (not_le.mpr h) (mul_nonneg_of_nonpos_of_nonpos (by linarith) hd.le)

theorem strict_of_le {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ q₀) : 1/2 < ratio q := by
  have hr : q₀ ≤ 1/4 := by norm_num [q₀]
  apply (strict_iff (by linarith : q ≤ 1)).mpr
  have h1 : 0 ≤ q₀ := h0.trans hq
  have h2 : 0 ≤ 32*(q^2 + q*q₀ + q₀^2) - 144*(q+q₀) + 144 := by
    nlinarith [sq_nonneg q, sq_nonneg q₀, mul_nonneg h0 h1]
  have h3 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) h2
  have h4 := (strict_iff (by linarith : q₀ ≤ 1)).mp strict
  linarith

section General

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The real transpose adjoint with respect to the Frobenius pairing. -/
def pull (T : Kernel ι κ) (Z : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => ∑ i, ∑ j, T a b i j * Z i j

theorem pairing (A B : Matrix κ κ ℝ) :
    (Aᵀ * B).trace = ∑ i, ∑ j, A i j * B i j := by
  simp only [trace, diag, mul_apply, transpose_apply]
  exact Finset.sum_comm

private theorem swap_sums (f : κ → κ → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  have h : (∑ x : κ × κ, ∑ y : ι × ι, f x.1 x.2 y.1 y.2) =
      ∑ y : ι × ι, ∑ x : κ × κ, f x.1 x.2 y.1 y.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

theorem pair_pull (T : Kernel ι κ) (v u : ι → ℝ) (Z : Matrix κ κ ℝ) :
    ((applyMap T (vecMulVec v u))ᵀ * Z).trace = v ⬝ᵥ (pull T Z *ᵥ u) := by
  rw [pairing]
  simp only [applyMap, pull, of_apply, vecMulVec_apply, mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [swap_sums]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- No inverse or full-rank convention is needed. The Sylvester operator is
self-adjoint, so every choice of solution gives the same numerator. -/
theorem same_ratio {R C Z W : Matrix κ κ ℝ} (hR : Rᵀ = R)
    (hZ : R * Z + Z * R = C) (hW : R * W + W * R = C) :
    (Cᵀ * Z).trace = (Cᵀ * W).trace := by
  calc
    _ = ((R * W + W * R)ᵀ * Z).trace := by rw [hW]
    _ = (Wᵀ * (R * Z + Z * R)).trace := by
      rw [transpose_add, transpose_mul, transpose_mul, hR, add_mul, mul_add, trace_add, trace_add]
      rw [Matrix.mul_assoc Wᵀ R Z, trace_mul_cycle R Wᵀ Z, trace_mul_comm (Z * R) Wᵀ]
    _ = _ := by rw [hZ, ← trace_transpose (Wᵀ * C), transpose_mul, transpose_transpose]

theorem sylvester_energy {R C Z : Matrix κ κ ℝ} (hR : Rᵀ = R)
    (hZ : R * Z + Z * R = C) :
    (Rᵀ * (Z * Zᵀ + Zᵀ * Z)).trace = (Cᵀ * Z).trace := by
  rw [← hZ, transpose_add, transpose_mul, transpose_mul, hR, add_mul, mul_add,
      trace_add, trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_cycle R Z Zᵀ]

theorem unit_bound (B : Matrix ι ι ℝ) (u v : ι → ℝ) (hv : v ⬝ᵥ v = 1) :
    (v ⬝ᵥ (B *ᵥ u)) ^ 2 ≤ u ⬝ᵥ ((Bᵀ * B) *ᵥ u) := by
  rw [← mulVec_mulVec, dotProduct_mulVec u Bᵀ, vecMul_transpose]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (B *ᵥ u)
  simp only [pow_two] at h
  unfold dotProduct at hv
  rw [hv, one_mul] at h
  rw [pow_two]
  exact h

theorem quadratic_of_ratio (T : Kernel ι κ) (v u : ι → ℝ) (Z : Matrix κ κ ℝ)
    (hv : v ⬝ᵥ v = 1)
    (hR : (applyMap T (vecMulVec u u))ᵀ = applyMap T (vecMulVec u u))
    (hZ : applyMap T (vecMulVec u u) * Z + Z * applyMap T (vecMulVec u u) =
        applyMap T (vecMulVec v u))
    (hs : 1/2 < ((applyMap T (vecMulVec v u))ᵀ * Z).trace) :
    u ⬝ᵥ (pull T (Z * Zᵀ + Zᵀ * Z) *ᵥ u) <
      2 * (u ⬝ᵥ (((pull T Z)ᵀ * pull T Z) *ᵥ u)) := by
  rw [← pair_pull, sylvester_energy hR hZ, pair_pull]
  rw [pair_pull] at hs
  have h := unit_bound (pull T Z) u v hv
  nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < v ⬝ᵥ (pull T Z *ᵥ u) by linarith)]

end General

/-- The output-only form of the quadratic test at the requested rational noise. -/
theorem quadratic_test :
    u ⬝ᵥ (pull (channel q₀) (witness q₀ * (witness q₀)ᵀ +
      (witness q₀)ᵀ * witness q₀) *ᵥ u) <
      2 * (u ⬝ᵥ (((pull (channel q₀) (witness q₀))ᵀ *
      pull (channel q₀) (witness q₀)) *ᵥ u)) := by
  apply quadratic_of_ratio (channel q₀) v u (witness q₀) orthonormal.2.1
  · rw [reference_output, rho_symmetric]
  · rw [reference_output, transition_output, sylvester q₀ (by norm_num [q₀])]
  · rw [transition_output]
    exact strict

section Spectator

variable {ι κ : Type}

/-- Add one depolarizing factor. -/
def extra (T : Kernel ι κ) (q : ℝ) : Kernel (ι × Bool) (κ × Bool) :=
  fun a b i j => T a.1 b.1 i.1 j.1 * dep q a.2 b.2 i.2 j.2

/-- Fix the new input bit at zero. -/
def pad (x : ι → ℝ) : ι × Bool → ℝ := fun i => if i.2 then 0 else x i.1

def diagonalTensor (A : Matrix κ κ ℝ) (w : Bool → ℝ) :
    Matrix (κ × Bool) (κ × Bool) ℝ :=
  Matrix.of fun i j => if i.2 = j.2 then A i.1 j.1 * w i.2 else 0

def spectator (q : ℝ) (i : Bool) : ℝ := if i then r q else p q

theorem pad_dot [Fintype ι] (x y : ι → ℝ) : pad x ⬝ᵥ pad y = x ⬝ᵥ y := by
  simp [dotProduct, pad, Fintype.sum_prod_type, Fintype.sum_bool]

theorem extra_output [Fintype ι] (T : Kernel ι κ) (q : ℝ) (x y : ι → ℝ) :
    applyMap (extra T q) (vecMulVec (pad x) (pad y)) =
      diagonalTensor (applyMap T (vecMulVec x y)) (spectator q) := by
  have h : t q + r q = p q := by unfold t r p; ring
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;>
    simp [applyMap, vecMulVec_apply, extra, pad, diagonalTensor, dep, spectator, h,
      Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_mul, mul_assoc]

theorem diagonalTensor_transpose (A : Matrix κ κ ℝ) (w : Bool → ℝ) :
    (diagonalTensor A w)ᵀ = diagonalTensor Aᵀ w := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp [diagonalTensor]

theorem diagonalTensor_add (A B : Matrix κ κ ℝ) (w : Bool → ℝ) :
    diagonalTensor A w + diagonalTensor B w = diagonalTensor (A + B) w := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp [diagonalTensor, add_mul]

theorem diagonalTensor_mul [Fintype κ] (A B : Matrix κ κ ℝ) (w z : Bool → ℝ) :
    diagonalTensor A w * diagonalTensor B z =
      diagonalTensor (A * B) (w * z) := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;>
    simp [mul_apply, diagonalTensor, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_mul]
  all_goals exact Finset.sum_congr rfl fun k _ => mul_mul_mul_comm _ _ _ _

theorem spectator_trace [Fintype κ] (A : Matrix κ κ ℝ) (q : ℝ) :
    (diagonalTensor A (spectator q)).trace = A.trace := by
  simp only [trace, diag, Fintype.sum_prod_type, Fintype.sum_bool, diagonalTensor,
    of_apply, if_true, spectator]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [r,p]
  ring

end Spectator

/-- In the four-bit indexing, `order` groups the wires into pairs. -/
def order : (Bits × Bool) ≃ (Bool × Bool) × (Bool × Bool) where
  toFun a := ((a.1.1, a.1.2.1), (a.2, a.1.2.2))
  invFun a := ((a.1.1, a.1.2, a.2.2), a.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def pair (q : ℝ) : Kernel (Bool × Bool) (Bool × Bool) := fun a b i j =>
  dep q a.1 b.1 i.1 j.1 * damp a.2 b.2 i.2 j.2

theorem two_pairs (q : ℝ) (a b i j : Bits × Bool) :
    extra (channel q) q a b i j =
      pair q (order a).1 (order b).1 (order i).1 (order j).1 *
      pair q (order a).2 (order b).2 (order i).2 (order j).2 := by
  simp [extra, channel, pair, order]
  ring

def twoChannel (q : ℝ) := extra (channel q) q
def twoWitness (q : ℝ) := diagonalTensor (witness q) 1

theorem two_sylvester (q : ℝ) (hq : q ≤ 1) :
    applyMap (twoChannel q) (vecMulVec (pad u) (pad u)) * twoWitness q +
      twoWitness q * applyMap (twoChannel q) (vecMulVec (pad u) (pad u)) =
      applyMap (twoChannel q) (vecMulVec (pad v) (pad u)) := by
  unfold twoChannel twoWitness
  rw [extra_output, extra_output, reference_output, transition_output,
    diagonalTensor_mul, diagonalTensor_mul, mul_one, one_mul, diagonalTensor_add, sylvester q hq]

theorem two_ratio (q : ℝ) :
    ((applyMap (twoChannel q) (vecMulVec (pad v) (pad u)))ᵀ * twoWitness q).trace =
      ratio q := by
  unfold twoChannel twoWitness ratio
  rw [extra_output, transition_output, diagonalTensor_transpose,
    diagonalTensor_mul, mul_one, spectator_trace]

theorem two_quadratic_test :
    pad u ⬝ᵥ (pull (twoChannel q₀) (twoWitness q₀ * (twoWitness q₀)ᵀ +
      (twoWitness q₀)ᵀ * twoWitness q₀) *ᵥ pad u) <
      2 * (pad u ⬝ᵥ (((pull (twoChannel q₀) (twoWitness q₀))ᵀ *
      pull (twoChannel q₀) (twoWitness q₀)) *ᵥ pad u)) := by
  apply quadratic_of_ratio (twoChannel q₀) (pad v) (pad u) (twoWitness q₀)
  · rw [pad_dot, orthonormal.2.1]
  · unfold twoChannel
    rw [extra_output, reference_output, diagonalTensor_transpose, rho_symmetric]
  · exact two_sylvester q₀ (by norm_num [q₀])
  · rw [two_ratio]
    exact strict

end QubitCapacity.Rail
