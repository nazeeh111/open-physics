import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two independent half erasures with a depolarizing qubit

A single-excitation block of two (respectively four) damping inputs has
two (respectively four) surviving labels and a vacuum. `none` denotes the
vacuum. The two blocks give 2 × 3 × 5 output coordinates. There is no
projection or renormalization on the surviving labels.

Use the unnormalized pole U = √8 u. The matrices below are the reference
output on U Uᵀ and the transition on v Uᵀ. We clear the common denominator
6(2+t) from the seven entries of the Sylvester solution before multiplying.
-/

noncomputable section
open Matrix
open scoped Matrix
namespace QubitCapacity.Six

abbrev Label := Bool × Option Bool × Option (Bool × Bool)
abbrev Vector := Label → ℝ
abbrev M := Matrix Label Label ℝ

def p (t : ℝ) := (1+t)/2
def r (t : ℝ) := (1-t)/2
def s : ℝ := √3

theorem s_sq : s^2 = 3 := Real.sq_sqrt (by norm_num)
theorem s_cube : s^3 = 3*s := by rw [pow_succ, s_sq]

def ket (i j : Label) : ℝ := if i = j then 1 else 0

/-- Full excitation labels, followed by the two possibilities for a survivor. -/
def fg (b f g h : Bool) : Label := (b, some f, some (g,h))
def fOnly (b f : Bool) : Label := (b, some f, none)
def gOnly (b g h : Bool) : Label := (b, none, some (g,h))
def vacuum (b : Bool) : Label := (b, none, none)

/-- The two physical-bit slices with neither excitation lost. The argument
b is the output bit, which may flip independently of the two rail blocks. -/
def a₀ (x : Vector) (b : Bool) :=
  s*x (fg b false false false) + x (fg b true false true)
def a₁ (x : Vector) (b : Bool) :=
  x (fg b false true false) + s*x (fg b true true true)

/-- The slices when the common lost excitation is the first F rail. -/
def b₀ (x : Vector) (b : Bool) := s*x (gOnly b false false)
def b₁ (x : Vector) (b : Bool) := x (gOnly b true false)

/-- The slices when the common lost excitation is the second F rail. -/
def c₀ (x : Vector) (b : Bool) := x (gOnly b false true)
def c₁ (x : Vector) (b : Bool) := s*x (gOnly b true true)

def U (x : Vector) := a₀ x false + a₁ x true
def v (x : Vector) := x (fg false false true true)
def poleVector (i : Label) := U (ket i)
def tangentVector (i : Label) := v (ket i)

theorem input_norms : U poleVector = 8 ∧ v tangentVector = 1 ∧ U tangentVector = 0 := by
  simp [U, v, a₀, a₁, fg, poleVector, tangentVector, ket]
  nlinarith [s_sq]

/-- Contribution of a common loss pattern with two input-bit slices.
The terms weighted by p, r and t respectively preserve populations,
interchange populations and preserve off-diagonal entries. -/
def mix (t : ℝ) (a b : Vector → Bool → ℝ) (x y : Vector) : ℝ :=
  p t * (a x false * a y false + b x true * b y true) +
  r t * (a x true * a y true + b x false * b y false) +
  t * (a x false * b y true + b x true * a y false)

/-- The four common loss sectors in xᵀ ρ y. When G is lost its label
distinguishes all four pole terms. Losing both blocks leaves the vacuum. -/
def pole (t : ℝ) (x y : Vector) : ℝ :=
  (mix t a₀ a₁ x y + mix t b₀ b₁ x y + mix t c₀ c₁ x y +
    (3*p t + r t) * (x (fOnly false false)*y (fOnly false false) +
                       x (fOnly true true)*y (fOnly true true)) +
    (p t + 3*r t) * (x (fOnly false true)*y (fOnly false true) +
                       x (fOnly true false)*y (fOnly true false)) +
    4 * (x (vacuum false)*y (vacuum false) + x (vacuum true)*y (vacuum true))) / 4

/-- The three nonzero loss sectors in xᵀ C y, where C is the image of v Uᵀ. -/
def tangent (t : ℝ) (x y : Vector) : ℝ :=
  (v x * (p t * a₀ y false + t * a₁ y true) +
   x (fg true false true true) * (r t * a₀ y true) +
   x (gOnly false true true) * (p t * b₀ y false + t * b₁ y true) +
   x (gOnly true true true) * (r t * b₀ y true) +
   s*t*x (fOnly false false)*y (fOnly true true)) / 4

def rho (t : ℝ) : M := Matrix.of fun i j => pole t (ket i) (ket j)
def transition (t : ℝ) : M := Matrix.of fun i j => tangent t (ket i) (ket j)

/-! ## The common-loss rule on the physical labels -/

abbrev Word := Bool × Bool × Bool × Bool

def anchor (a f : Bool) : Word := (a,f,a,f)
def direction : Word := (false,false,true,true)

def onAnchor (f : Word → ℝ) : ℝ :=
  s*f (anchor false false) + f (anchor false true) +
    (f (anchor true false) + s*f (anchor true true))

def surviving (a : Word) (loseF loseG b : Bool) : Label :=
  (b, if loseF then none else some a.2.1, if loseG then none else some a.2.2)

def lost (a : Word) (loseF loseG : Bool) : Option Bool × Option (Bool × Bool) :=
  (if loseF then some a.2.1 else none, if loseG then some a.2.2 else none)

theorem input_labels (x : Vector) :
    onAnchor (fun a => x (surviving a false false a.1)) = U x ∧
      x (surviving direction false false direction.1) = v x := by
  exact ⟨rfl,rfl⟩

/-- Matrix unit response at fixed loss choices. -/
def branch (t : ℝ) (a b : Word) (i j : Bool) (x y : Vector) :=
  if a.1 = b.1 then
    p t * x (surviving a i j a.1) * y (surviving b i j b.1) +
    r t * x (surviving a i j (!a.1)) * y (surviving b i j (!b.1))
  else t * x (surviving a i j a.1) * y (surviving b i j b.1)

/-- Equal environment labels are the only terms surviving the partial trace.
Each excitation has two routes, so the common weight for two is 1/4. -/
def onUnit (t : ℝ) (a b : Word) (x y : Vector) : ℝ :=
  (∑ i : Bool, ∑ j : Bool,
    if lost a i j = lost b i j then branch t a b i j x y else 0) / 4

theorem matching_routes (a b : Word) (i j k l : Bool)
    (h : lost a i j = lost b k l) : i = k ∧ j = l := by
  cases i <;> cases j <;> cases k <;> cases l <;> simp_all [lost]

set_option maxHeartbeats 800000 in
theorem pole_on_units (t : ℝ) (x y : Vector) :
    onAnchor (fun a => onAnchor (fun b => onUnit t a b x y)) = pole t x y := by
  simp [onAnchor, anchor, onUnit, Fintype.sum_bool, lost, branch, surviving,
    pole, mix, a₀, a₁, b₀, b₁, c₀, c₁, fg, fOnly, gOnly, vacuum, p, r]
  ring_nf
  simp only [s_sq]
  ring

theorem tangent_on_units (t : ℝ) (x y : Vector) :
    onAnchor (fun b => onUnit t direction b x y) = tangent t x y := by
  simp [onAnchor, anchor, direction, onUnit, Fintype.sum_bool, lost, branch, surviving,
    tangent, a₀, a₁, b₀, b₁, v, fg, fOnly, gOnly]
  ring

theorem anchor_dot (x : Vector) : poleVector ⬝ᵥ x = U x := by
  simp [dotProduct, poleVector, U, a₀, a₁, ket, add_mul, Finset.sum_add_distrib,
    mul_ite, ite_mul]

theorem tangent_dot (x : Vector) : tangentVector ⬝ᵥ x = v x := by
  simp [dotProduct, tangentVector, v, ket, ite_mul]

theorem orthogonal :
    poleVector ⬝ᵥ poleVector = 8 ∧ tangentVector ⬝ᵥ tangentVector = 1 ∧
    poleVector ⬝ᵥ tangentVector = 0 := by
  rw [anchor_dot, tangent_dot, anchor_dot]
  exact input_norms

theorem rho_symmetric (t : ℝ) : (rho t)ᵀ = rho t := by
  apply Matrix.ext
  intro i j
  simp only [rho, transpose_apply, of_apply, pole, mix]
  ring

def den (t : ℝ) := 6 * (2+t)

/-- The seven nonzero positions of the witness after clearing denominators.
F uses masks 1,2. G uses masks 4,8,16,32 in lexicographic order. -/
def slots (t : ℝ) (x y : Vector) : ℝ :=
  (3*t*s) * x (fOnly false false) * y (fOnly true true) +
  (-3*t) * x (gOnly false false true) * y (gOnly true false false) +
  ((2-t)*s) * x (gOnly true true true) * y (gOnly true false false) +
  ((2+3*t)*s) * x (gOnly false true true) * y (gOnly false false false) +
  (3*t) * x (gOnly false true true) * y (gOnly true true false) +
  (2*(2+t)*s) * x (fg false false true true) * y (fg false false false false) +
  (2*(2+t)*s) * x (fg true false true true) * y (fg true false false false)

def raw (t : ℝ) : M := Matrix.of fun i j => slots t (ket i) (ket j)
def witness (t : ℝ) : M := (den t)⁻¹ • raw t

private theorem right_mul (t : ℝ) (A : M) (i j : Label) :
    (A * raw t) i j = slots t (fun k => A i k) (ket j) := by
  have h (a b : ℝ) (l : Label) :
      (∑ k, A i k * (a * ket k l * b)) = a * A i l * b := by
    simp [ket, mul_ite, ite_mul]
    ring
  simp only [mul_apply, raw, of_apply, slots, mul_add, Finset.sum_add_distrib, h]

private theorem left_mul (t : ℝ) (A : M) (i j : Label) :
    (raw t * A) i j = slots t (ket i) (fun k => A k j) := by
  have h (a : ℝ) (l : Label) :
      (∑ k, a * ket k l * A k j) = a * A l j := by
    simp [ket, mul_ite, ite_mul]
  simp only [mul_apply, raw, of_apply, slots, add_mul, Finset.sum_add_distrib, h]

private theorem raw_trace (t : ℝ) (A : M) :
    (Aᵀ * raw t).trace =
      (3*t*s) * A (fOnly false false) (fOnly true true) +
      (-3*t) * A (gOnly false false true) (gOnly true false false) +
      ((2-t)*s) * A (gOnly true true true) (gOnly true false false) +
      ((2+3*t)*s) * A (gOnly false true true) (gOnly false false false) +
      (3*t) * A (gOnly false true true) (gOnly true true false) +
      (2*(2+t)*s) * A (fg false false true true) (fg false false false false) +
      (2*(2+t)*s) * A (fg true false true true) (fg true false false false) := by
  have h (a : ℝ) (k j : Label) :
      (∑ i, a * A k i * ket i j) = a * A k j := by
    simp [ket, mul_ite]
  simp only [trace, diag, right_mul, transpose_apply, slots, Finset.sum_add_distrib, h]

set_option maxHeartbeats 700000 in
theorem reduced (t : ℝ) (x y : Vector) :
    slots t (fun k => pole t x (ket k)) y + slots t x (fun k => pole t (ket k) y) =
      den t * tangent t x y := by
  simp [slots, pole, tangent, mix, a₀, a₁, b₀, b₁, c₀, c₁, v,
    fOnly, gOnly, fg, vacuum, ket, den, p, r]
  ring_nf
  simp only [s_sq, s_cube]
  ring

theorem raw_sylvester (t : ℝ) :
    rho t * raw t + raw t * rho t = den t • transition t := by
  apply Matrix.ext
  intro i j
  rw [add_apply, right_mul, left_mul, smul_apply]
  exact reduced t (ket i) (ket j)

theorem den_pos {t : ℝ} (ht : 2/3 ≤ t) : 0 < den t := by
  unfold den
  linarith

theorem sylvester {t : ℝ} (ht : 2/3 ≤ t) :
    rho t * witness t + witness t * rho t = transition t := by
  unfold witness
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, raw_sylvester, smul_smul,
    inv_mul_cancel₀ (den_pos ht).ne', one_smul]

def ratio (t : ℝ) : ℝ := ((transition t)ᵀ * witness t).trace


/-- Changing the scale of the pole rescales the Sylvester solution in the
opposite direction. In particular the trace is unchanged on normalizing U. -/
theorem scaled {t a : ℝ} (ht : 2/3 ≤ t) (ha : a ≠ 0) :
    ((a^2 • rho t) * (a⁻¹ • witness t) + (a⁻¹ • witness t) * (a^2 • rho t) =
      a • transition t) ∧
    (((a • transition t)ᵀ * (a⁻¹ • witness t)).trace = ratio t) := by
  constructor
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, ← smul_add, sylvester ht]
    rw [show a⁻¹ * a^2 = a by field_simp; ring]
  · unfold ratio
    rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ ha, one_smul]

theorem raw_score (t : ℝ) :
    ((transition t)ᵀ * raw t).trace = (18*t^2 + 9*t + 18)/4 := by
  rw [raw_trace]
  simp [transition, tangent, a₀, a₁, b₀, b₁, v, fOnly, gOnly, fg, ket, p, r]
  ring_nf
  simp only [s_sq]
  ring

theorem excess {t : ℝ} (ht : 2/3 ≤ t) :
    2 * ratio t - 1 = (3*t-2)*(2*t+1) / (4*(2+t)) := by
  unfold ratio witness
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, raw_score]
  have h : 0 < 2+t := by linarith
  unfold den
  field_simp
  ring

theorem strict {t : ℝ} (ht : 2/3 < t) : 1/2 < ratio t := by
  have hp : 0 < (3*t-2)*(2*t+1) / (4*(2+t)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith [excess ht.le]

theorem excess_q {q : ℝ} (hq : q ≤ 1/4) :
    2 * ratio (1-4*q/3) - 1 = (1-4*q)*(9-8*q)/(4*(9-4*q)) := by
  rw [excess (by linarith : (2:ℝ)/3 ≤ 1-4*q/3)]
  have h : 4*(2+(1-4*q/3)) ≠ 0 := by linarith
  have h' : 4*(9-4*q) ≠ 0 := by linarith
  rw [div_eq_div_iff h h']
  ring

theorem strict_q {q : ℝ} (hq : q < 1/4) : 1/2 < ratio (1-4*q/3) :=
  strict (by linarith)

theorem exact_q :
    2 * ratio (1-4*(4873/20000)/3) - 1 = 2238629 / 401270000 := by
  rw [excess_q (by norm_num : (4873:ℝ)/20000 ≤ 1/4)]
  norm_num

end QubitCapacity.Six
