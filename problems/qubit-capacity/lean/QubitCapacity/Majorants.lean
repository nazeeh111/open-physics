import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three majorants for the marked transition test

This file checks the tensor estimates and the resolvent argument in
Section 5 of transition/main.tex.
We work in the eigenbases of the two marginal costs D. All other matrices
are arbitrary complex matrices in those bases. In particular neither the
joint cost R nor the majorant A has to commute with D.

* `three_majorants` starts at the marked trace inequality (strip-weight).
  It constructs the two compressions, inserts the rectangular test, and
  removes the polynomial loss. `AllMarks.isometries` allows independent
  changes of row and column space and preserves the receiver overlap.
* `three_lines_of_sum` starts at the finite sum tests on all repetitions.
  `three_lines` derives those tests from the marked inequality. Both allow
  singular costs. The shifted Fourier estimates and inversion formula
  are explicit inputs in `LineTransforms`. The energy bound, resolvent
  comparison, logarithmic tail estimates, and regularization are proved here.
* `Majorizes.boundaries` and `exponential_identity` check the exponential
  family. `sum_of_overlap` proves all the sum tests for trivial extra
  registers from a single overlap comparison on the positive supports.
* `all_marks_of_groups` derives the marked inequality from a successful
  scalar mark and the finite-group trace estimates and Gram limits in
  `GroupEstimates`.

Deriving the group estimates from the channel, and deriving the Fourier
identities from holomorphy, remain separate arguments in the paper.
-/
noncomputable section
open Matrix Real Filter Topology
open scoped ComplexOrder Kronecker Matrix
namespace QubitCapacity.Majorants

/-! ## The length chosen for one eigenvalue -/

/-- Natural-number ceiling clips negative logarithms to zero.
The convention `log 0 = 0` chooses length zero on the kernel. -/
def lengthAt (δ w y : ℝ) := ⌈log (y / w) / δ⌉₊

def middle (s w y : ℝ) := w ^ (1 - s) * y ^ s

variable {δ w y s : ℝ}

theorem length_zero (hδ : 0 < δ) (hw : 0 < w) (hy : 0 ≤ y) (hle : y ≤ w) :
    lengthAt δ w y = 0 := by
  have h := log_nonpos (div_nonneg hy hw.le) ((div_le_one hw).mpr hle)
  apply Nat.eq_zero_of_le_zero
  rw [lengthAt, Nat.ceil_le, Nat.cast_zero]
  exact div_nonpos_of_nonpos_of_nonneg h hδ.le

theorem length_covers (hδ : 0 < δ) (hw : 0 < w) (y : ℝ) :
    y ≤ w * exp (δ * lengthAt δ w y) := by
  by_cases hy : 0 < y
  · rw [← log_le_log_iff hy (by positivity), log_mul hw.ne' (by positivity), log_exp]
    have h := (div_le_iff₀ hδ).mp (Nat.le_ceil (log (y / w) / δ))
    rw [log_div hy.ne' hw.ne'] at h
    rw [lengthAt, log_div hy.ne' hw.ne']
    linarith only [h]
  · exact (le_of_not_gt hy).trans (by positivity)

theorem length_le (hδ : 0 < δ) (hw : 0 < w) (hy : 0 ≤ y) {k : ℕ}
    (hk : y ≤ w * exp (δ * k)) : lengthAt δ w y ≤ k := by
  rcases hy.eq_or_lt with h|h
  · rw [← h, length_zero hδ hw le_rfl hw.le]
    exact Nat.zero_le _
  · have hl := log_le_log h hk
    rw [log_mul hw.ne' (by positivity), log_exp] at hl
    unfold lengthAt
    rw [Nat.ceil_le, div_le_iff₀ hδ, log_div h.ne' hw.ne']
    linarith only [hl]

/-- Squared norm of a selected column of Y. -/
theorem length_norm (hδ : 0 < δ) (hw : 0 < w) (hy : 0 ≤ y) (hs : 0 < s) :
    w * exp (s * δ * lengthAt δ w y) ≤ exp (s * δ) * (w + middle s w y) := by
  have hmid : 0 ≤ middle s w y := by unfold middle; positivity
  by_cases h : y ≤ w
  · rw [length_zero hδ hw hy h, Nat.cast_zero, mul_zero, exp_zero, mul_one]
    exact (le_add_of_nonneg_right hmid).trans
      (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr (mul_pos hs hδ).le))
  · have hwy := lt_of_not_ge h
    have hy0 := hw.trans hwy
    have hlog := log_pos ((one_lt_div hw).mpr hwy)
    have hl := Nat.ceil_lt_add_one (div_pos hlog hδ).le
    have h1 : δ * lengthAt δ w y ≤ log y - log w + δ := by
      rw [lengthAt, log_div hy0.ne' hw.ne']
      have h' := mul_le_mul_of_nonneg_left hl.le hδ.le
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one, log_div hy0.ne' hw.ne'] at h'
      exact h'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hw.le) (exp_pos (s * δ)).le)
    unfold middle
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul hw.ne' (by positivity), log_exp, log_mul (by positivity) (by positivity),
      log_exp, log_mul (by positivity) (by positivity), log_rpow hw, log_rpow hy0]
    linarith only [mul_le_mul_of_nonneg_left h1 hs.le]

/-- Contribution of the diagonal term of J after compression. -/
theorem length_cost (hδ : 0 < δ) (hw : 0 < w) (hy : 0 ≤ y) (hs : 0 < s) (hs1 : s < 1) :
    y * exp (-(1 - s) * δ * lengthAt δ w y) ≤ middle s w y := by
  rcases hy.eq_or_lt with h|h
  · rw [← h, zero_mul, middle, Real.zero_rpow hs.ne', mul_zero]
  · have h1 := log_le_log h (length_covers hδ hw y)
    rw [log_mul hw.ne' (by positivity), log_exp] at h1
    unfold middle
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul h.ne' (by positivity), log_exp, log_mul (by positivity) (by positivity),
      log_rpow hw, log_rpow h]
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs1.le)]

theorem middle_mul (s : ℝ) {w' y' : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    middle s (w * w') (y * y') = middle s w y * middle s w' y' := by
  unfold middle
  rw [Real.mul_rpow hw hw', Real.mul_rpow hy hy']
  ring

/-- Polynomial losses disappear for positive integer repetitions, also
when the comparison value on the right is zero. -/
theorem remove_overhead {E H C : ℝ} (hH : 0 ≤ H)
    (h : ∀ m : ℕ, 0 < m → E^m ≤ C * (m:ℝ)^2 * H^m) : E ≤ H := by
  by_contra! hE
  have h0 := hH.trans_lt hE
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (div_nonneg hH h0.le) ((div_lt_one h0).mpr hE)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨m, hm, hsmall⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  have hbig := (div_le_div_of_nonneg_right (h m hm) (pow_pos h0 m).le)
  rw [div_self (pow_pos h0 m).ne', mul_div_assoc, ← div_pow, mul_assoc] at hbig
  exact (not_lt_of_ge hbig) hsmall

/-! ## Matrix order, Hilbert--Schmidt weight, and traces -/

variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- Loewner order is distinct from entrywise order. -/
def Below (A B : Matrix ι ι ℂ) : Prop := (B - A).PosSemidef
local infix:50 " ⪯ " => Below

variable {A B C D : Matrix ι ι ℂ}

theorem Below.trans (h : A ⪯ B) (k : B ⪯ C) : A ⪯ C := by
  unfold Below at *
  simpa only [sub_add_sub_cancel] using k.add h

theorem Below.add (h : A ⪯ B) (k : C ⪯ D) : A + C ⪯ B + D := by
  unfold Below at *
  rw [add_sub_add_comm]
  exact h.add k

theorem Below.compress (h : A ⪯ B) (W : Matrix ι κ ℂ) :
    Wᴴ * A * W ⪯ Wᴴ * B * W := by
  unfold Below at *
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.conjTranspose_mul_mul_same W

theorem psd_scale (h : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) : (r • A).PosSemidef := by
  obtain ⟨X, rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp h
  refine posSemidef_iff_eq_transpose_mul_self.mpr ⟨√r • X, ?_⟩
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt hr]

theorem Below.scale (h : A ⪯ B) {r : ℝ} (hr : 0 ≤ r) : r • A ⪯ r • B := by
  unfold Below at *
  rw [← smul_sub]
  exact psd_scale h hr

/-- A real diagonal in a complex matrix algebra. -/
def rd [DecidableEq ι] (x : ι → ℝ) : Matrix ι ι ℂ := diagonal (fun i => (x i : ℂ))

theorem rd_nonneg [DecidableEq ι] {x : ι → ℝ} (h : ∀ i, 0 ≤ x i) : (rd x).PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  exact fun i => Complex.nonneg_iff.mpr ⟨h i, rfl⟩

theorem rd_mono [DecidableEq ι] {x z : ι → ℝ} (h : ∀ i, x i ≤ z i) : rd x ⪯ rd z := by
  unfold Below rd
  rw [diagonal_sub]
  apply posSemidef_diagonal_iff.mpr
  intro i
  rw [← Complex.ofReal_sub]
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (h i), rfl⟩

omit [Fintype ι] in
theorem rd_scale [DecidableEq ι] (r : ℝ) (x : ι → ℝ) :
    rd (fun i => r * x i) = r • rd x := by
  unfold rd
  rw [← diagonal_smul]
  apply congrArg Matrix.diagonal
  funext i
  simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]

omit [Fintype ι] in
theorem rd_add [DecidableEq ι] (x z : ι → ℝ) :
    rd (fun i => x i + z i) = rd x + rd z := by
  unfold rd
  simp only [diagonal_add, Complex.ofReal_add]

omit [Fintype ι] in
theorem rd_const [DecidableEq ι] (r : ℝ) :
    rd (fun _ : ι => r) = r • (1 : Matrix ι ι ℂ) := by
  simpa only [rd, mul_one, Complex.ofReal_one, diagonal_one] using
    rd_scale r (fun _ : ι => (1 : ℝ))

theorem psd_trace (h : A.PosSemidef) : 0 ≤ trace A := by
  obtain ⟨X, rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp h
  unfold Matrix.trace
  apply Finset.sum_nonneg
  intro i _
  rw [diag_apply, Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => star_mul_self_nonneg (X j i)

theorem trace_product_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (trace (A * B)).re := by
  obtain ⟨X, rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp hB
  have h := psd_trace (hA.mul_mul_conjTranspose_same X)
  rw [Matrix.mul_assoc, trace_mul_comm X, Matrix.mul_assoc] at h
  exact (Complex.nonneg_iff.mp h).1

theorem trace_product_mono (h : A ⪯ B) (hC : C.PosSemidef) :
    (trace (A * C)).re ≤ (trace (B * C)).re := by
  have hp := trace_product_nonneg (A := B - A) h hC
  rwa [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg] at hp

/-- Squared Hilbert--Schmidt norm. -/
def hs (X : Matrix ι κ ℂ) : ℝ := (trace (Xᴴ * X)).re

theorem hs_nonneg (X : Matrix ι κ ℂ) : 0 ≤ hs X :=
  (Complex.nonneg_iff.mp (psd_trace (posSemidef_conjTranspose_mul_self X))).1

theorem hs_trace (X : Matrix ι κ ℂ) : trace (Xᴴ * X) = (hs X : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (psd_trace (posSemidef_conjTranspose_mul_self X))).2.symm

theorem hs_adjoint (X : Matrix ι κ ℂ) : hs Xᴴ = hs X := by
  unfold hs
  rw [conjTranspose_conjTranspose, trace_mul_comm]

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem adjoint_kronecker (X : Matrix ι κ ℂ) (Y : Matrix μ ν ℂ) :
    (X ⊗ₖ Y)ᴴ = Xᴴ ⊗ₖ Yᴴ := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [conjTranspose_apply, kronecker_apply, StarMul.star_mul, mul_comm]

theorem hs_kronecker (X : Matrix ι κ ℂ) (Y : Matrix μ ν ℂ) :
    hs (X ⊗ₖ Y) = hs X * hs Y := by
  unfold hs
  rw [adjoint_kronecker, ← mul_kronecker_mul, trace_kronecker, hs_trace X, hs_trace Y,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]

theorem psd_kronecker (ha : A.PosSemidef) {Q : Matrix κ κ ℂ} (hq : Q.PosSemidef) :
    (A ⊗ₖ Q).PosSemidef := by
  obtain ⟨X, rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp ha
  obtain ⟨Y, rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp hq
  rw [mul_kronecker_mul, ← adjoint_kronecker]
  exact posSemidef_conjTranspose_mul_self _

theorem Below.kronecker {P Q : Matrix κ κ ℂ} (hab : A ⪯ B) (hpq : P ⪯ Q)
    (ha : A.PosSemidef) (hq : Q.PosSemidef) : A ⊗ₖ P ⪯ B ⊗ₖ Q := by
  have he : B ⊗ₖ Q - A ⊗ₖ P = (B - A) ⊗ₖ Q + A ⊗ₖ (Q - P) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [sub_apply, add_apply, kronecker_apply]
    ring
  unfold Below
  rw [he]
  exact (psd_kronecker hab hq).add (psd_kronecker ha hpq)

/-- The canonical whitening factor is the positive square root of A⁻¹. -/
def whiten [DecidableEq ι] (ha : A.PosDef) := ha.inv.posSemidef.sqrt

theorem whiten_hermitian [DecidableEq ι] (ha : A.PosDef) :
    (whiten ha)ᴴ = whiten ha := ha.inv.posSemidef.posSemidef_sqrt.isHermitian.eq

theorem whiten_identity [DecidableEq ι] (ha : A.PosDef) :
    (whiten ha)ᴴ * A * whiten ha = 1 := by
  have hid : whiten ha * whiten ha = A⁻¹ := ha.inv.posSemidef.sqrt_mul_self
  rw [whiten_hermitian, Matrix.mul_eq_one_comm, ← Matrix.mul_assoc, hid,
    nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit)]

/-! ## The two actual compression matrices -/

abbrev Marked (ι : Type) (L : ℕ) := ι × Fin (L + 1)

def half (s δ : ℝ) (n : ℕ) := s * δ * (n : ℝ) / 2

variable {L : ℕ}

section
variable [DecidableEq ι]

/-- The map U sends a basis column e to e tensored with the mark weights. -/
def attach (ι : Type) [DecidableEq ι] (s δ : ℝ) (L : ℕ) : Matrix (Marked ι L) ι ℂ :=
  Matrix.of fun p j => if p.1 = j then (exp (-half s δ p.2.val) : ℂ) else 0

/-- Column i is placed only in the selected length register h(i).
The coefficient there is the reciprocal of its mark weight. -/
def selector (s δ : ℝ) (h : ι → Fin (L + 1)) : Matrix (Marked ι L) ι ℂ :=
  Matrix.of fun p i => if p = (i, h i) then (exp (half s δ (h i).val) : ℂ) else 0

def markedCost (R : Matrix ι ι ℂ) (d : ι → ℝ) (s δ : ℝ) (L : ℕ) :
    Matrix (Marked ι L) (Marked ι L) ℂ :=
  attach ι s δ L * R * (attach ι s δ L)ᴴ +
    rd (fun p => d p.1 * exp (-δ * (p.2.val : ℝ)))

theorem markedCost_psd (hr : A.PosSemidef) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (s δ : ℝ) (L : ℕ) : (markedCost A d s δ L).PosSemidef :=
  (hr.mul_mul_conjTranspose_same _).add
    (rd_nonneg fun i => mul_nonneg (hd i.1) (exp_pos _).le)

omit [Fintype κ] in
theorem selector_row (s δ : ℝ) (h : ι → Fin (L + 1)) (Z : Matrix (Marked ι L) κ ℂ)
    (i : ι) (j : κ) :
    ((selector s δ h)ᴴ * Z) i j = (exp (half s δ (h i).val) : ℂ) * Z (i, h i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i, h i)]
  · simp only [selector, of_apply, if_true, conjTranspose_apply, Complex.star_def, Complex.conj_ofReal]
  · intro p _ hp
    simp [selector, hp]
  · simp

theorem selector_left (s δ : ℝ) (h : ι → Fin (L + 1)) :
    (selector s δ h)ᴴ * attach ι s δ L = 1 := by
  ext i j
  rw [selector_row, Matrix.one_apply]
  by_cases he : i = j
  · simp only [attach, of_apply, he, if_true, ← Complex.ofReal_mul,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  · simp [attach, he]

theorem selector_right (s δ : ℝ) (h : ι → Fin (L + 1)) :
    (attach ι s δ L)ᴴ * selector s δ h = 1 := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] using
    congrArg Matrix.conjTranspose (selector_left s δ h)

theorem selector_norm (s δ : ℝ) (h : ι → Fin (L + 1)) :
    (selector s δ h)ᴴ * selector s δ h =
      rd (fun i => exp (s * δ * ((h i).val : ℝ))) := by
  ext i j
  rw [selector_row, rd, diagonal_apply]
  by_cases he : i = j
  · subst j
    simp only [selector, of_apply, if_true, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [half, add_halves]
  · simp [selector, he]

theorem selector_diagonal (s δ : ℝ) (h : ι → Fin (L + 1)) (d : ι → ℝ) :
    (selector s δ h)ᴴ * rd (fun p : Marked ι L => d p.1 * exp (-δ * (p.2.val : ℝ))) *
      selector s δ h = rd (fun i => d i * exp (-(1 - s) * δ * ((h i).val : ℝ))) := by
  ext i j
  rw [Matrix.mul_assoc, selector_row, rd, diagonal_mul, rd, diagonal_apply]
  by_cases he : i = j
  · subst j
    simp only [selector, of_apply, if_true, ← Complex.ofReal_mul]
    rw [show ∀ a b x : ℝ, a * (x * b * a) = x * (a * b * a) by intros; ring,
      ← exp_add, ← exp_add]
    unfold half
    ring_nf
  · simp [selector, he]

theorem selector_cost (s δ : ℝ) (h : ι → Fin (L + 1)) (R : Matrix ι ι ℂ) (d : ι → ℝ) :
    (selector s δ h)ᴴ * markedCost R d s δ L * selector s δ h =
      R + rd (fun i => d i * exp (-(1 - s) * δ * ((h i).val : ℝ))) := by
  unfold markedCost
  rw [Matrix.mul_add, Matrix.add_mul, selector_diagonal,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, selector_left, Matrix.one_mul,
    Matrix.mul_assoc, selector_right, Matrix.mul_one]

/-- P bounds the joint cost, the fractional marginal cost and the scalar floor.
W is any exact whitening factor, so the same hypotheses tensor directly. -/
structure Majorizes (s w : ℝ) (d : ι → ℝ) (R P W : Matrix ι ι ℂ) : Prop where
  pos : 0 < w
  marginal : ∀ i, 0 ≤ d i
  joint : R.PosSemidef
  joint_le : R ⪯ P
  middle_le : rd (fun i => middle s w (d i)) ⪯ P
  floor_le : w • (1 : Matrix ι ι ℂ) ⪯ P
  white : Wᴴ * P * W = 1

namespace Majorizes
variable {d : ι → ℝ} {R P W : Matrix ι ι ℂ}

theorem psd (H : Majorizes s w d R P W) : P.PosSemidef := by
  have h : (P - R).PosSemidef := H.joint_le
  simpa only [sub_add_cancel] using h.add H.joint

theorem norm_bound (H : Majorizes s w d R P W) (hδ : 0 < δ) (hs : 0 < s)
    {h : ι → Fin (L + 1)} (hh : ∀ i, (h i).val = lengthAt δ w (d i)) :
    (selector s δ h)ᴴ * selector s δ h ⪯ (2 * exp (s * δ) / w) • P := by
  have hw := H.pos
  rw [selector_norm]
  have hdiag : ∀ i, exp (s * δ * ((h i).val : ℝ)) ≤
      exp (s * δ) / w * (w + middle s w (d i)) := by
    intro i
    rw [hh, div_mul_eq_mul_div, le_div_iff₀ hw, mul_comm]
    exact length_norm hδ hw (H.marginal i) hs
  refine (rd_mono hdiag).trans ?_
  rw [rd_scale, rd_add (fun _ => w) (fun i => middle s w (d i)), rd_const]
  have hz := (H.floor_le.add H.middle_le).scale (div_pos (exp_pos (s * δ)) hw).le
  rw [← two_smul ℝ P, smul_smul, show exp (s * δ) / w * 2 = 2 * exp (s * δ) / w by ring] at hz
  exact hz

theorem cost_bound (H : Majorizes s w d R P W) (hδ : 0 < δ) (hs : 0 < s) (hs1 : s < 1)
    {h : ι → Fin (L + 1)} (hh : ∀ i, (h i).val = lengthAt δ w (d i)) :
    (selector s δ h)ᴴ * markedCost R d s δ L * selector s δ h ⪯ (2:ℝ) • P := by
  rw [selector_cost, two_smul]
  apply H.joint_le.add
  refine Below.trans ?_ H.middle_le
  apply rd_mono
  intro i
  rw [hh]
  exact length_cost hδ H.pos (H.marginal i) hs hs1

theorem compress (H : Majorizes s w d R P W) (hδ : 0 < δ) (hs : 0 < s) (hs1 : s < 1)
    (hL : ∀ i, lengthAt δ w (d i) ≤ L) :
    ∃ X : Matrix (Marked ι L) ι ℂ,
      (attach ι s δ L)ᴴ * X = W ∧
      Xᴴ * X ⪯ (2 * exp (s * δ) / w) • (1 : Matrix ι ι ℂ) ∧
      Xᴴ * markedCost R d s δ L * X ⪯ (2:ℝ) • (1 : Matrix ι ι ℂ) := by
  let h := fun i => (⟨lengthAt δ w (d i), Nat.lt_succ_of_le (hL i)⟩ : Fin (L + 1))
  have hh : ∀ i, (h i).val = lengthAt δ w (d i) := fun _ => rfl
  refine ⟨selector s δ h * W, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, selector_right, Matrix.one_mul]
  · have ht := (H.norm_bound hδ hs hh).compress W
    rw [Matrix.mul_smul, Matrix.smul_mul, H.white] at ht
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using ht
  · have ht := (H.cost_bound hδ hs hs1 hh).compress W
    rw [Matrix.mul_smul, Matrix.smul_mul, H.white] at ht
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using ht

end Majorizes
end

/-! ## Iterated Kronecker products

A word is built by appending one letter. This gives literal Kronecker
products on the tensor spaces, with no implicit changes of basis. -/

def Word (ι : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => Word ι n × ι

instance wordFintype (ι : Type) [Fintype ι] : ∀ n, Fintype (Word ι n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := wordFintype ι n
    inferInstanceAs (Fintype (Word ι n × ι))

instance wordDecidableEq (ι : Type) [DecidableEq ι] : ∀ n, DecidableEq (Word ι n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    letI := wordDecidableEq ι n
    inferInstanceAs (DecidableEq (Word ι n × ι))

def tensor (X : Matrix ι κ ℂ) : ∀ m : ℕ, Matrix (Word ι m) (Word κ m) ℂ
  | 0 => (1 : Matrix Unit Unit ℂ)
  | n+1 => tensor X n ⊗ₖ X

def eigen (d : ι → ℝ) : ∀ m : ℕ, Word ι m → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => eigen d n x.1 * d x.2

omit [Fintype ι] in
theorem eigen_nonneg {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (m : ℕ) (x : Word ι m) :
    0 ≤ eigen d m x := by
  induction m with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (ih x.1) (hd x.2)

omit [Fintype ι] in
theorem eigen_le_pow {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, d i ≤ b) (m : ℕ) (x : Word ι m) : eigen d m x ≤ b^m := by
  induction m with
  | zero => simp [eigen]
  | succ n ih =>
    rw [pow_succ]
    exact mul_le_mul (ih x.1) (h x.2) (hd x.2) (pow_nonneg hb n)

omit [Fintype ι] [Fintype κ] in
theorem tensor_adjoint (X : Matrix ι κ ℂ) (m : ℕ) :
    (tensor X m)ᴴ = tensor Xᴴ m := by
  induction m with
  | zero => exact conjTranspose_one (n := Unit) (α := ℂ)
  | succ n ih =>
    rw [tensor, adjoint_kronecker, ih]
    rfl

omit [Fintype ι] [Fintype μ] in
theorem tensor_mul (X : Matrix ι κ ℂ) (Y : Matrix κ μ ℂ) (m : ℕ) :
    tensor X m * tensor Y m = tensor (X * Y) m := by
  induction m with
  | zero => exact Matrix.one_mul (1 : Matrix Unit Unit ℂ)
  | succ n ih =>
    change (tensor X n ⊗ₖ X) * (tensor Y n ⊗ₖ Y) = _
    rw [← mul_kronecker_mul, ih]
    rfl

omit [Fintype ι] in
theorem tensor_one [DecidableEq ι] (m : ℕ) : tensor (1 : Matrix ι ι ℂ) m = 1 := by
  induction m with
  | zero => rfl
  | succ n ih =>
    change (tensor (1 : Matrix ι ι ℂ) n ⊗ₖ (1 : Matrix ι ι ℂ)) = _
    rw [ih, one_kronecker_one]

theorem tensor_hs (X : Matrix ι κ ℂ) (m : ℕ) :
    hs (tensor X m) = hs X ^ m := by
  induction m with
  | zero =>
    change hs (1 : Matrix Unit Unit ℂ) = _
    simp [hs]
  | succ n ih =>
    change hs (tensor X n ⊗ₖ X) = _
    rw [hs_kronecker, ih, pow_succ]

theorem tensor_psd (hA : A.PosSemidef) (m : ℕ) : (tensor A m).PosSemidef := by
  induction m with
  | zero => exact PosSemidef.one (n := Unit)
  | succ n ih => exact psd_kronecker ih hA

theorem Below.tensor_mono (h : A ⪯ B) (ha : A.PosSemidef) (hb : B.PosSemidef) (m : ℕ) :
    tensor A m ⪯ tensor B m := by
  induction m with
  | zero =>
    change ((1 : Matrix Unit Unit ℂ) - 1).PosSemidef
    rw [sub_self]
    exact PosSemidef.zero
  | succ n ih => exact ih.kronecker h (tensor_psd ha n) hb

omit [Fintype ι] in
theorem tensor_middle [DecidableEq ι] {d : ι → ℝ} (s : ℝ) (hw : 0 < w)
    (hd : ∀ i, 0 ≤ d i) (m : ℕ) :
    tensor (rd (fun i => middle s w (d i))) m =
      rd (fun x => middle s (w^m) (eigen d m x)) := by
  induction m with
  | zero =>
    change (1 : Matrix Unit Unit ℂ) = rd (fun _ : Unit => middle s (w^0) 1)
    simp [middle, rd]
  | succ n ih =>
    change (tensor (rd (fun i => middle s w (d i))) n ⊗ₖ
      rd (fun i => middle s w (d i))) =
      rd (fun x : Word ι n × ι => middle s (w^(n+1)) (eigen d n x.1 * d x.2))
    rw [ih, rd, rd, rd, diagonal_kronecker_diagonal]
    apply congrArg Matrix.diagonal
    funext x
    rw [pow_succ, middle_mul s (pow_pos hw n).le hw.le (eigen_nonneg hd n _) (hd _),
      Complex.ofReal_mul]

omit [Fintype ι] in
theorem tensor_floor [DecidableEq ι] (w : ℝ) (m : ℕ) :
    tensor (w • (1 : Matrix ι ι ℂ)) m = (w^m) • (1 : Matrix (Word ι m) (Word ι m) ℂ) := by
  induction m with
  | zero =>
    rw [pow_zero, one_smul]
    rfl
  | succ n ih =>
    change tensor (w • (1 : Matrix ι ι ℂ)) n ⊗ₖ (w • (1 : Matrix ι ι ℂ)) = _
    rw [ih, smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul, pow_succ]

section
variable [DecidableEq ι] {d : ι → ℝ} {R P W : Matrix ι ι ℂ}

theorem Majorizes.tensor_power (H : Majorizes s w d R P W) (m : ℕ) :
    Majorizes s (w^m) (eigen d m) (tensor R m) (tensor P m) (tensor W m) := by
  refine ⟨pow_pos H.pos _, eigen_nonneg H.marginal m, tensor_psd H.joint m,
    H.joint_le.tensor_mono H.joint H.psd m, ?_, ?_, ?_⟩
  · rw [← tensor_middle s H.pos H.marginal]
    apply H.middle_le.tensor_mono _ H.psd
    apply rd_nonneg
    intro i
    have h1 := H.pos
    have h2 := H.marginal i
    unfold middle
    positivity
  · rw [← tensor_floor w m]
    exact H.floor_le.tensor_mono (psd_scale PosSemidef.one H.pos.le) H.psd m
  · rw [tensor_adjoint, tensor_mul, tensor_mul, H.white, tensor_one]

end

def maxLength (δ w : ℝ) (d : ι → ℝ) :=
  Finset.univ.sup fun i => lengthAt δ w (d i)

/-- One constant k suffices to use lengths up to k*m on every tensor power. -/
theorem linear_lengths {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (hδ : 0 < δ) (hw : 0 < w)
    {k : ℕ} (hk : maxLength δ w d ≤ k) (m : ℕ) (x : Word ι m) :
    lengthAt δ (w^m) (eigen d m x) ≤ k * m := by
  apply length_le hδ (pow_pos hw m) (eigen_nonneg hd m x)
  have h : ∀ i, d i ≤ w * exp (δ * k) := by
    intro i
    have hi : lengthAt δ w (d i) ≤ k := (Finset.le_sup (f := fun i => lengthAt δ w (d i))
      (Finset.mem_univ i)).trans hk
    exact (length_covers hδ hw (d i)).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hδ.le)) hw.le)
  have ht := eigen_le_pow hd (by positivity) h m x
  rw [mul_pow, ← Real.exp_nat_mul] at ht
  rw [Nat.cast_mul, show δ * ((k:ℝ) * m) = m * (δ * k) by ring]
  exact ht

/-! ## A rectangular test, with different spaces on each side -/

def cost (J : Matrix μ μ ℂ) (Z : Matrix μ ν ℂ) := (trace (Zᴴ * J * Z)).re

theorem cost_nonneg {J : Matrix μ μ ℂ} (hJ : J.PosSemidef) (Z : Matrix μ ν ℂ) :
    0 ≤ cost J Z :=
  (Complex.nonneg_iff.mp (psd_trace (hJ.conjTranspose_mul_mul_same Z))).1

theorem cost_trace (J : Matrix μ μ ℂ) (Z : Matrix μ ν ℂ) :
    cost J Z = (trace (J * Z * Zᴴ)).re := by
  unfold cost
  rw [Matrix.mul_assoc, trace_mul_comm]

/-- A one-sided estimate, used once on Z and again on its adjoint. -/
theorem row_estimate [DecidableEq ι] [DecidableEq κ]
    {J : Matrix μ μ ℂ} {X : Matrix μ ι ℂ} {Y : Matrix ν κ ℂ}
    {a b : ℝ} (ha : 0 ≤ a) (hx : Xᴴ * J * X ⪯ a • (1 : Matrix ι ι ℂ))
    (hy : Yᴴ * Y ⪯ b • (1 : Matrix κ κ ℂ)) (T : Matrix ι κ ℂ) :
    cost J (X * T * Yᴴ) ≤ a * b * hs T := by
  let Q := T * (Yᴴ * Y) * Tᴴ
  have hQ : Q.PosSemidef := (posSemidef_conjTranspose_mul_self Y).mul_mul_conjTranspose_same T
  have ht := trace_product_mono hx hQ
  rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, Complex.smul_re, smul_eq_mul] at ht
  have hu := trace_product_mono hy (posSemidef_conjTranspose_mul_self T)
  rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, Complex.smul_re, smul_eq_mul] at hu
  have he : cost J (X * T * Yᴴ) = (trace ((Xᴴ * J * X) * Q)).re := by
    rw [cost_trace, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Q, ← Matrix.mul_assoc]
    rw [trace_mul_comm _ Xᴴ]
    simp only [Matrix.mul_assoc]
  have he' : trace Q = trace (Yᴴ * Y * (Tᴴ * T)) := by
    unfold Q
    rw [Matrix.mul_assoc, trace_mul_comm T, Matrix.mul_assoc]
  rw [he, mul_assoc]
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ ha)
  rw [he']
  exact hu

theorem pullback_trace (U : Matrix μ ι ℂ) (V : Matrix ν κ ℂ)
    (X : Matrix μ ι ℂ) (Y : Matrix ν κ ℂ) (K T : Matrix ι κ ℂ) :
    trace ((U * K * Vᴴ)ᴴ * (X * T * Yᴴ)) =
    trace (((Uᴴ * X)ᴴ * K * (Vᴴ * Y))ᴴ * T) := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc]
  rw [trace_mul_comm _ Yᴴ]
  simp only [Matrix.mul_assoc]

theorem exact_amplitude {U : Matrix μ ι ℂ} {V : Matrix ν κ ℂ}
    {X : Matrix μ ι ℂ} {Y : Matrix ν κ ℂ} {W : Matrix ι ι ℂ} {W' : Matrix κ κ ℂ}
    (hx : Uᴴ * X = W) (hy : Vᴴ * Y = W') (K : Matrix ι κ ℂ) :
    ‖trace ((U * K * Vᴴ)ᴴ * (X * (Wᴴ * K * W') * Yᴴ))‖ ^ 2 = hs (Wᴴ * K * W') ^ 2 := by
  rw [pullback_trace, hx, hy, hs_trace, Complex.norm_of_nonneg (hs_nonneg _)]

/-! ## Deriving the finite majorant bound -/

variable {a u v H : ℝ}

/-- Equation (strip-weight) at one length cutoff. The two nonnegative
costs are written as real traces. -/
def MarkedBound [DecidableEq ι] [DecidableEq κ] (s δ a H : ℝ) (L : ℕ)
    (d : ι → ℝ) (e : κ → ℝ) (R : Matrix ι ι ℂ) (S : Matrix κ κ ℂ) (K : Matrix ι κ ℂ) :=
  ∀ Z : Matrix (Marked ι L) (Marked κ L) ℂ,
    ‖trace ((attach ι s δ L * K * (attach κ s δ L)ᴴ)ᴴ * Z)‖ ^ 2 ≤
      ((L:ℝ) + 1)^2 * H * (cost (markedCost R d s δ L) Z) ^ (1 - a) *
        (cost (markedCost S e s δ L) Zᴴ) ^ a

/-- Cancel the common test energy after using the two trace estimates.
The zero-energy case requires no division. -/
theorem cancel_energy {E x y q C : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) (hC : 0 ≤ C) (he : 0 ≤ E)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : E^2 ≤ q * x ^ (1 - a) * y ^ a)
    (hx' : x ≤ C / v * E) (hy' : y ≤ C / u * E) :
    u ^ a * v ^ (1 - a) * E ≤ C * q := by
  rcases he.eq_or_lt with h|h
  · rw [← h, mul_zero]
    exact mul_nonneg hC hq
  have hx1 := Real.rpow_le_rpow hx hx' (sub_nonneg.mpr ha1.le)
  have hy1 := Real.rpow_le_rpow hy hy' ha.le
  have hw' := hw.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx1 hq)
    hy1 (Real.rpow_nonneg hy _) (mul_nonneg hq (Real.rpow_nonneg (hx.trans hx') _)))
  have hnum : (C / v * E) ^ (1 - a) * (C / u * E) ^ a =
      C * E / (u ^ a * v ^ (1 - a)) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, Real.div_rpow (mul_nonneg hC h.le) hv.le,
      Real.div_rpow (mul_nonneg hC h.le) hu.le, div_mul_div_comm,
      mul_comm (v ^ (1 - a)), ← Real.rpow_add_of_nonneg (mul_nonneg hC h.le)
        (sub_nonneg.mpr ha1.le) ha.le, sub_add_cancel, Real.rpow_one]
  rw [mul_assoc q, hnum, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hw'
  apply le_of_mul_le_mul_right _ h
  linarith only [hw']

section
variable [DecidableEq ι] [DecidableEq κ]
  {d : ι → ℝ} {e : κ → ℝ} {R P W : Matrix ι ι ℂ} {S Q V : Matrix κ κ ℂ}
  {K : Matrix ι κ ℂ}

/-- The finite-size estimate before taking tensor roots. The cutoff L only
has to fit the selected lengths. The costs of the two sides can differ. -/
theorem marked_estimate (ha : 0 < a) (ha1 : a < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hδ : 0 < δ) (hH : 0 ≤ H)
    (hl : Majorizes s u d R P W) (hr : Majorizes s v e S Q V)
    (hL : ∀ i, lengthAt δ u (d i) ≤ L) (hR : ∀ i, lengthAt δ v (e i) ≤ L)
    (hb : MarkedBound s δ a H L d e R S K) :
    u ^ a * v ^ (1 - a) * hs (Wᴴ * K * V) ≤
      4 * exp (s * δ) * (((L:ℝ) + 1)^2 * H) := by
  obtain ⟨X, hX, hX1, hX2⟩ := hl.compress hδ hs0 hs1 hL
  obtain ⟨Y, hY, hY1, hY2⟩ := hr.compress hδ hs0 hs1 hR
  let T := Wᴴ * K * V
  let Z := X * T * Yᴴ
  have hh := hb Z
  rw [show ‖trace ((attach ι s δ L * K * (attach κ s δ L)ᴴ)ᴴ * Z)‖ ^ 2 =
      hs T ^ 2 from exact_amplitude hX hY K] at hh
  have hu := hl.pos
  have hv := hr.pos
  refine cancel_energy ha ha1 hu hv (by positivity) (by positivity) (hs_nonneg T)
    (cost_nonneg (markedCost_psd hl.joint hl.marginal _ _ _) Z)
    (cost_nonneg (markedCost_psd hr.joint hr.marginal _ _ _) Zᴴ) hh ?_ ?_
  · refine (row_estimate (by norm_num : (0:ℝ) ≤ 2) hX2 hY1 T).trans_eq ?_
    ring
  · have hz : Zᴴ = Y * Tᴴ * Xᴴ := by
      unfold Z
      rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
    rw [hz]
    refine (row_estimate (by norm_num : (0:ℝ) ≤ 2) hY2 hX1 Tᴴ).trans_eq ?_
    rw [hs_adjoint]
    ring

/-- The channel and marking arguments supply a single positive spacing δ
and the weighted inequality for all repetitions and length cutoffs. -/
def AllMarks (s δ a H : ℝ) (d : ι → ℝ) (e : κ → ℝ)
    (R : Matrix ι ι ℂ) (S : Matrix κ κ ℂ) (K : Matrix ι κ ℂ) :=
  ∀ m : ℕ, 0 < m → ∀ L : ℕ, 0 < L →
    MarkedBound s δ a (H^m) L (eigen d m) (eigen e m) (tensor R m) (tensor S m) (tensor K m)

theorem powered_estimate (ha : 0 < a) (ha1 : a < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hδ : 0 < δ) (hH : 0 ≤ H)
    (hl : Majorizes s u d R P W) (hr : Majorizes s v e S Q V)
    (hb : AllMarks s δ a H d e R S K)
    {k : ℕ} (hk : 0 < k) (hk₀ : maxLength δ u d ≤ k) (hk₁ : maxLength δ v e ≤ k)
    (m : ℕ) (hm : 0 < m) :
    (u ^ a * v ^ (1 - a) * hs (Wᴴ * K * V)) ^ m ≤
      4 * exp (s * δ) * ((k:ℝ) + 1)^2 * (m:ℝ)^2 * H^m := by
  have ht := marked_estimate ha ha1 hs0 hs1 hδ (pow_nonneg hH m)
    (hl.tensor_power m) (hr.tensor_power m)
    (linear_lengths hl.marginal hδ hl.pos hk₀ m)
    (linear_lengths hr.marginal hδ hr.pos hk₁ m) (hb m hm _ (Nat.mul_pos hk hm))
  have hu := hl.pos
  have hv := hr.pos
  rw [tensor_adjoint, tensor_mul, tensor_mul, tensor_hs, ← Real.rpow_natCast_mul hu.le,
    ← Real.rpow_natCast_mul hv.le, mul_comm (m:ℝ) a, mul_comm (m:ℝ) (1 - a),
    Real.rpow_mul_natCast hu.le, Real.rpow_mul_natCast hv.le,
    ← mul_pow, ← mul_pow, Nat.cast_mul] at ht
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ht.trans ?_
  have hle : (k:ℝ) * m + 1 ≤ ((k:ℝ) + 1) * m := by linarith only [hm1]
  have he := pow_le_pow_left₀ (by positivity) hle 2
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (pow_nonneg hH m)) (by positivity : 0 ≤ 4 * exp (s * δ))).trans_eq ?_
  ring

/-- Constant-one finite inequality for arbitrary exact whitening factors. -/
theorem finite_whitened (ha : 0 < a) (ha1 : a < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hδ : 0 < δ) (hH : 0 ≤ H)
    (hl : Majorizes s u d R P W) (hr : Majorizes s v e S Q V)
    (hb : AllMarks s δ a H d e R S K) :
    u ^ a * v ^ (1 - a) * hs (Wᴴ * K * V) ≤ H := by
  let k := max (maxLength δ u d) (maxLength δ v e) + 1
  have hk₀ : maxLength δ u d ≤ k := (le_max_left _ _).trans (Nat.le_succ _)
  have hk₁ : maxLength δ v e ≤ k := (le_max_right _ _).trans (Nat.le_succ _)
  exact remove_overhead hH
    (powered_estimate ha ha1 hs0 hs1 hδ hH hl hr hb (Nat.succ_pos _) hk₀ hk₁)

/-- The finite-majorants proposition of Section 5, conditional on
equation (strip-weight). H is the uncompressed receiver overlap. -/
theorem three_majorants (ha : 0 < a) (ha1 : a < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hδ : 0 < δ) (hH : 0 ≤ H)
    (hu : 0 < u) (hv : 0 < v) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hR : R.PosSemidef) (hS : S.PosSemidef) (hP : P.PosDef) (hQ : Q.PosDef)
    (hp₁ : R ⪯ P) (hp₂ : rd (fun i => middle s u (d i)) ⪯ P)
    (hp₃ : u • (1 : Matrix ι ι ℂ) ⪯ P)
    (hq₁ : S ⪯ Q) (hq₂ : rd (fun i => middle s v (e i)) ⪯ Q)
    (hq₃ : v • (1 : Matrix κ κ ℂ) ⪯ Q)
    (hb : AllMarks s δ a H d e R S K) :
    u ^ a * v ^ (1 - a) * hs (whiten hP * K * whiten hQ) ≤ H := by
  have hl : Majorizes s u d R P (whiten hP) :=
    ⟨hu, hd, hR, hp₁, hp₂, hp₃, whiten_identity hP⟩
  have hr : Majorizes s v e S Q (whiten hQ) :=
    ⟨hv, he, hS, hq₁, hq₂, hq₃, whiten_identity hQ⟩
  simpa only [whiten_hermitian] using finite_whitened ha ha1 hs0 hs1 hδ hH hl hr hb

end

/-! ## The sum choice and the scalar mark -/

/-- Choosing the mark spacing from the ordered costs. Strict separation and
the Schwarz upper bound G ≤ P give a strictly positive spacing. -/
theorem mark_spacing {P R G s : ℝ} (hs : 0 < s) (hG : 0 < G)
    (hp : G ≤ P) (hr : 0 ≤ R) (h : P ^ (1 - s) * R ^ s < G) :
    ∃ δ : ℝ, 0 < δ ∧ P / G ≤ exp (s * δ) ∧ R / G ≤ exp (-(1 - s) * δ) := by
  have hP := hG.trans_le hp
  rcases hr.eq_or_lt with hz|hR
  · have hx := log_nonneg ((one_le_div hG).mpr hp)
    refine ⟨log (P / G) / s + 1, by positivity, ?_, ?_⟩
    · rw [← log_le_iff_le_exp (div_pos hP hG), mul_add, mul_div_cancel₀ _ hs.ne']
      linarith only [hs]
    · rw [← hz, zero_div]
      exact (exp_pos _).le
  · have hl := log_lt_log (by positivity) h
    rw [log_mul (by positivity) (by positivity), log_rpow hP, log_rpow hR] at hl
    have hPG := log_le_log hG hp
    have hPR : log R < log P := by
      by_contra! hn
      linarith only [hl, hPG, mul_le_mul_of_nonneg_left hn hs.le]
    refine ⟨log (P / R), ?_, ?_, ?_⟩
    · rw [log_div hP.ne' hR.ne']
      exact sub_pos.mpr hPR
    · rw [← log_le_iff_le_exp (div_pos hP hG), log_div hP.ne' hG.ne',
        log_div hP.ne' hR.ne']
      linarith only [hl]
    · rw [← log_le_iff_le_exp (div_pos hR hG), log_div hR.ne' hG.ne',
        log_div hP.ne' hR.ne']
      linarith only [hl]

section
variable [DecidableEq ι] {d : ι → ℝ} {R : Matrix ι ι ℂ}

def sumCost (s u : ℝ) (d : ι → ℝ) (R : Matrix ι ι ℂ) :=
  R + rd (fun i => middle s u (d i)) + u • (1 : Matrix ι ι ℂ)

theorem middle_psd (s : ℝ) (hu : 0 < u) (hd : ∀ i, 0 ≤ d i) :
    (rd (fun i => middle s u (d i))).PosSemidef := by
  apply rd_nonneg
  intro i
  have hi := hd i
  unfold middle
  positivity

theorem sumCost_pos (s : ℝ) (hu : 0 < u) (hd : ∀ i, 0 ≤ d i) (hr : R.PosSemidef) :
    (sumCost s u d R).PosDef := by
  unfold sumCost
  rw [← rd_const]
  apply PosDef.posSemidef_add (hr.add (middle_psd s hu hd))
  apply posDef_diagonal_iff.mpr
  intro i
  exact lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨hu.le, rfl⟩)
    (by exact ne_of_apply_ne Complex.re hu.ne)

theorem sumCost_majorizes (s : ℝ) (hu : 0 < u) (hd : ∀ i, 0 ≤ d i) (hr : R.PosSemidef) :
    Majorizes s u d R (sumCost s u d R) (whiten (sumCost_pos s hu hd hr)) := by
  have hm := middle_psd s hu hd
  have hi := psd_scale (PosSemidef.one (n := ι) (R := ℂ)) hu.le
  refine ⟨hu, hd, hr, ?_, ?_, ?_, whiten_identity _⟩ <;> unfold sumCost Below
  · rw [add_assoc, add_sub_cancel_left]
    exact hm.add hi
  · rw [add_comm R, add_assoc, add_sub_cancel_left]
    exact hr.add hi
  · rw [add_sub_cancel_right]
    exact hr.add hm

/-- The one-test scalar estimate for R = D on a positive eigenspace. -/
theorem trivial_register {r x : ℝ} (hr : 0 < r) (hr1 : r < 1) (hu : 0 < u)
    (hx : 0 < x) (s : ℝ) : u^r / (x + middle s u x + u) ≤ x ^ (r - 1) := by
  have hm : 0 ≤ middle s u x := by unfold middle; positivity
  rw [Real.rpow_sub hx, Real.rpow_one, div_le_div_iff₀ (by positivity) hx]
  by_cases h : u ≤ x
  · exact mul_le_mul (Real.rpow_le_rpow hu.le h hr.le)
      (by linarith only [hu, hm]) hx.le (by positivity)
  · have h' := (lt_of_not_ge h).le
    have ha := Real.rpow_le_rpow hx.le h' (sub_nonneg.mpr hr1.le)
    have he : x = x ^ r * x ^ (1 - r) := by
      rw [← Real.rpow_add hx, show r + (1 - r) = 1 by ring, Real.rpow_one]
    calc
      u ^ r * x = x ^ r * (u ^ r * x ^ (1 - r)) := by
        conv_lhs => rw [he]
        ring
      _ ≤ x ^ r * (u ^ r * u ^ (1 - r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
      _ = x ^ r * u := by rw [← Real.rpow_add hu, show r + (1 - r) = 1 by ring, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hx, hm]) (by positivity)

end

/-! ## Independent isometries on the row and column spaces -/

omit [Fintype ι] in
theorem tensor_rd [DecidableEq ι] (d : ι → ℝ) (m : ℕ) :
    tensor (rd d) m = rd (eigen d m) := by
  induction m with
  | zero =>
    change (1 : Matrix Unit Unit ℂ) = rd (fun _ : Unit => 1)
    simp [rd]
  | succ n ih =>
    change (tensor (rd d) n ⊗ₖ rd d) = rd (fun x : Word ι n × ι => eigen d n x.1 * d x.2)
    rw [ih, rd, rd, rd, diagonal_kronecker_diagonal]
    simp only [Complex.ofReal_mul]

def enlarge (L : ℕ) (E : Matrix μ ι ℂ) :
    Matrix (Marked μ L) (Marked ι L) ℂ := E ⊗ₖ (1 : Matrix (Fin (L+1)) (Fin (L+1)) ℂ)

omit [Fintype μ] [Fintype ι] in
theorem enlarge_adjoint (L : ℕ) (E : Matrix μ ι ℂ) : (enlarge L E)ᴴ = enlarge L Eᴴ := by
  rw [enlarge, adjoint_kronecker, conjTranspose_one]
  rfl

omit [Fintype ι] in
theorem enlarge_isometry [DecidableEq ι] {E : Matrix μ ι ℂ} (h : Eᴴ * E = 1) (L : ℕ) :
    (enlarge L E)ᴴ * enlarge L E = 1 := by
  rw [enlarge_adjoint, enlarge, enlarge, ← mul_kronecker_mul, h, Matrix.one_mul, one_kronecker_one]

theorem restrict_trace {Z : Matrix ι κ ℂ} (K : Matrix μ ν ℂ)
    (E : Matrix μ ι ℂ) (F : Matrix ν κ ℂ) :
    trace (Kᴴ * (E * Z * Fᴴ)) = trace ((Eᴴ * K * F)ᴴ * Z) := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc]
  rw [trace_mul_comm _ Fᴴ]
  simp only [Matrix.mul_assoc]

theorem restrict_cost [DecidableEq κ] {F : Matrix ν κ ℂ} (hf : Fᴴ * F = 1)
    (E : Matrix μ ι ℂ) (Z : Matrix ι κ ℂ) (J : Matrix μ μ ℂ) :
    cost J (E * Z * Fᴴ) = cost (Eᴴ * J * E) Z := by
  unfold cost
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc]
  rw [trace_mul_comm _ Fᴴ]
  simp only [← Matrix.mul_assoc, hf, Matrix.one_mul]

section
variable [DecidableEq ι] [DecidableEq μ]
  {d : ι → ℝ} {D : μ → ℝ} {E : Matrix μ ι ℂ}

theorem enlarge_attach (s δ : ℝ) (L : ℕ) (E : Matrix μ ι ℂ) :
    enlarge L E * attach ι s δ L = attach μ s δ L * E := by
  ext ⟨p,h⟩ i
  simp [Matrix.mul_apply, Fintype.sum_prod_type, attach, enlarge, Matrix.one_apply,
    ite_mul, mul_ite, mul_comm]

theorem compress_marked (s δ : ℝ) (L : ℕ) (R : Matrix μ μ ℂ)
    (hd : Eᴴ * rd D * E = rd d) :
    (enlarge L E)ᴴ * markedCost R D s δ L * enlarge L E =
      markedCost (Eᴴ * R * E) d s δ L := by
  let b := fun h : Fin (L + 1) => exp (-δ * (h.val:ℝ))
  have diag (τ : Type) [DecidableEq τ] (v : τ → ℝ) :
      rd (fun p : Marked τ L => v p.1 * exp (-δ * (p.2.val : ℝ))) = rd v ⊗ₖ rd b := by
    rw [rd, rd, rd, diagonal_kronecker_diagonal]
    simp only [b, Complex.ofReal_mul]
  have hl : (enlarge L E)ᴴ * attach μ s δ L = attach ι s δ L * Eᴴ := by
    rw [enlarge_adjoint, enlarge_attach]
  have hr : (attach μ s δ L)ᴴ * enlarge L E = E * (attach ι s δ L)ᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hl
  unfold markedCost
  rw [Matrix.mul_add, Matrix.add_mul, diag μ D, diag ι d]
  congr 1
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.mul_assoc _ (attach μ s δ L)ᴴ, hr]
    simp only [Matrix.mul_assoc]
  · rw [enlarge_adjoint, enlarge, enlarge, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hd, Matrix.one_mul, Matrix.mul_one]

variable [DecidableEq κ] [DecidableEq ν] {e : κ → ℝ} {B : ν → ℝ} {F : Matrix ν κ ℂ}
    {R : Matrix μ μ ℂ} {S : Matrix ν ν ℂ} {K : Matrix μ ν ℂ}

theorem compress_transition (s δ : ℝ) (L : ℕ) (E : Matrix μ ι ℂ) (F : Matrix ν κ ℂ)
    (K : Matrix μ ν ℂ) :
    (enlarge L E)ᴴ * (attach μ s δ L * K * (attach ν s δ L)ᴴ) * enlarge L F =
      attach ι s δ L * (Eᴴ * K * F) * (attach κ s δ L)ᴴ := by
  have hl : (enlarge L E)ᴴ * attach μ s δ L = attach ι s δ L * Eᴴ := by
    rw [enlarge_adjoint, enlarge_attach]
  have hr : (attach ν s δ L)ᴴ * enlarge L F = F * (attach κ s δ L)ᴴ := by
    have h : (enlarge L F)ᴴ * attach ν s δ L = attach κ s δ L * Fᴴ := by
      rw [enlarge_adjoint, enlarge_attach]
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.mul_assoc _ (attach ν s δ L)ᴴ, hr]
  simp only [Matrix.mul_assoc]

theorem MarkedBound.compress (h : MarkedBound s δ a H L D B R S K)
    (he : Eᴴ * E = 1) (hf : Fᴴ * F = 1) (hd : Eᴴ * rd D * E = rd d)
    (hb : Fᴴ * rd B * F = rd e) :
    MarkedBound s δ a H L d e (Eᴴ * R * E) (Fᴴ * S * F) (Eᴴ * K * F) := by
  intro Z
  have ht := h (enlarge L E * Z * (enlarge L F)ᴴ)
  have hz : (enlarge L E * Z * (enlarge L F)ᴴ)ᴴ =
      enlarge L F * Zᴴ * (enlarge L E)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
  rw [restrict_trace, compress_transition, hz, restrict_cost (enlarge_isometry hf L),
    restrict_cost (enlarge_isometry he L), compress_marked s δ L R hd,
    compress_marked s δ L S hb] at ht
  exact ht

/-- Compression preserves the original overlap H on every tensor power.
The smaller marginal operators are diagonalized in their own bases. -/
theorem AllMarks.compress (h : AllMarks s δ a H D B R S K)
    (he : Eᴴ * E = 1) (hf : Fᴴ * F = 1) (hd : Eᴴ * rd D * E = rd d)
    (hb : Fᴴ * rd B * F = rd e) :
    AllMarks s δ a H d e (Eᴴ * R * E) (Fᴴ * S * F) (Eᴴ * K * F) := by
  intro m hm L hL
  have he' : (tensor E m)ᴴ * tensor E m = 1 := by
    rw [tensor_adjoint, tensor_mul, he, tensor_one]
  have hf' : (tensor F m)ᴴ * tensor F m = 1 := by
    rw [tensor_adjoint, tensor_mul, hf, tensor_one]
  have hd' : (tensor E m)ᴴ * rd (eigen D m) * tensor E m = rd (eigen d m) := by
    rw [← tensor_rd, tensor_adjoint, tensor_mul, tensor_mul, hd, tensor_rd]
  have hb' : (tensor F m)ᴴ * rd (eigen B m) * tensor F m = rd (eigen e m) := by
    rw [← tensor_rd, tensor_adjoint, tensor_mul, tensor_mul, hb, tensor_rd]
  simpa only [tensor_adjoint, tensor_mul] using (h m hm L hL).compress he' hf' hd' hb'

end

/-- An arbitrary isometry can be followed by a basis change on its
domain so the compressed cost is again diagonal. No invariance of the
original subspace under D is needed. -/
theorem diagonalize_compression [DecidableEq ι] [DecidableEq μ] {d : μ → ℝ}
    {E : Matrix μ ι ℂ} (hd : ∀ i, 0 ≤ d i) (he : Eᴴ * E = 1) :
    ∃ U : Matrix ι ι ℂ, ∃ x : ι → ℝ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i, 0 ≤ x i) ∧
      (E * U)ᴴ * (E * U) = 1 ∧ (E * U)ᴴ * rd d * (E * U) = rd x := by
  have h := (rd_nonneg hd).conjTranspose_mul_mul_same E
  let U : Matrix ι ι ℂ := h.isHermitian.eigenvectorUnitary
  let x := h.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := h.isHermitian.eigenvectorUnitary.property.1
  have hu' : U * Uᴴ = 1 := h.isHermitian.eigenvectorUnitary.property.2
  have hspec : Eᴴ * rd d * E = U * rd x * Uᴴ := h.isHermitian.spectral_theorem
  refine ⟨U, x, hu, hu', h.eigenvalues_nonneg, ?_, ?_⟩
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ Eᴴ E, he, Matrix.mul_one, hu]
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ Eᴴ,
      Matrix.mul_assoc Uᴴ _ E, hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu,
      Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]

theorem AllMarks.isometries [DecidableEq ι] [DecidableEq μ] [DecidableEq κ] [DecidableEq ν]
    {d : μ → ℝ} {e : ν → ℝ} {R : Matrix μ μ ℂ} {S : Matrix ν ν ℂ}
    {K : Matrix μ ν ℂ} {E : Matrix μ ι ℂ} {F : Matrix ν κ ℂ}
    (h : AllMarks s δ a H d e R S K) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hE : Eᴴ * E = 1) (hF : Fᴴ * F = 1) :
    ∃ U : Matrix ι ι ℂ, ∃ V : Matrix κ κ ℂ, ∃ x : ι → ℝ, ∃ y : κ → ℝ,
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧
      (E * U)ᴴ * rd d * (E * U) = rd x ∧ (F * V)ᴴ * rd e * (F * V) = rd y ∧
      AllMarks s δ a H x y ((E * U)ᴴ * R * (E * U)) ((F * V)ᴴ * S * (F * V))
        ((E * U)ᴴ * K * (F * V)) := by
  obtain ⟨U, x, hu, _, hx, hE', hD⟩ := diagonalize_compression hd hE
  obtain ⟨V, y, hv, _, hy, hF', hB⟩ := diagonalize_compression he hF
  exact ⟨U, V, x, y, hu, hv, hx, hy, hD, hB, h.compress hE' hF' hD hB⟩

/-! ## Regrouping tensor powers -/

/-- Concatenation, keeping the last factor on the right. -/
def join (ι : Type) (n : ℕ) : ∀ m : ℕ, Word ι n × Word ι m → Word ι (n + m)
  | 0 => fun x => x.1
  | m+1 => fun x => (join ι n m (x.1, x.2.1), x.2.2)

omit [Fintype ι] in
theorem join_injective (ι : Type) (n m : ℕ) : Function.Injective (join ι n m) := by
  induction m with
  | zero =>
    rintro ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩ h
    exact Prod.ext h rfl
  | succ m ih =>
    rintro ⟨x, y, i⟩ ⟨x', y', i'⟩ h
    have hp := ih (show join ι n m (x,y) = join ι n m (x',y') from congrArg Prod.fst h)
    have hx : x = x' := congrArg Prod.fst hp
    have hy : y = y' := congrArg Prod.snd hp
    have hi : i = i' := congrArg Prod.snd h
    rw [hx, hy, hi]

def flatten (ι : Type) (m : ℕ) : ∀ n : ℕ, Word (Word ι m) n → Word ι (m * n)
  | 0 => fun _ => ()
  | n+1 => fun x => join ι (m * n) m (flatten ι m n x.1, x.2)

omit [Fintype ι] in
theorem flatten_injective (ι : Type) (m n : ℕ) : Function.Injective (flatten ι m n) := by
  induction n with
  | zero => rintro ⟨⟩ ⟨⟩ _; rfl
  | succ n ih =>
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    have hp : (flatten ι m n x, y) = (flatten ι m n x', y') :=
      join_injective ι (m*n) m h
    have hx : x = x' := ih (congrArg Prod.fst hp)
    have hy : y = y' := congrArg Prod.snd hp
    rw [hx, hy]

omit [Fintype ι] [Fintype κ] in
theorem tensor_join (K : Matrix ι κ ℂ) (n m : ℕ)
    (x : Word ι n × Word ι m) (y : Word κ n × Word κ m) :
    tensor K (n+m) (join ι n m x) (join κ n m y) =
      tensor K n x.1 y.1 * tensor K m x.2 y.2 := by
  induction m with
  | zero =>
    change tensor K n x.1 y.1 = tensor K n x.1 y.1 * (1 : Matrix Unit Unit ℂ) x.2 y.2
    simp [Matrix.one_apply, Subsingleton.elim (α := Unit) x.2 y.2]
  | succ m ih =>
    change tensor K (n+m) (join ι n m (x.1,x.2.1)) (join κ n m (y.1,y.2.1)) *
      K x.2.2 y.2.2 = tensor K n x.1 y.1 * (tensor K m x.2.1 y.2.1 * K x.2.2 y.2.2)
    rw [ih, mul_assoc]

omit [Fintype ι] [Fintype κ] in
theorem tensor_flatten (K : Matrix ι κ ℂ) (m n : ℕ)
    (x : Word (Word ι m) n) (y : Word (Word κ m) n) :
    tensor K (m*n) (flatten ι m n x) (flatten κ m n y) = tensor (tensor K m) n x y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    change tensor K (m*n + m) (join ι (m*n) m (flatten ι m n x.1,x.2))
      (join κ (m*n) m (flatten κ m n y.1,y.2)) =
      tensor (tensor K m) n x.1 y.1 * tensor K m x.2 y.2
    rw [tensor_join, ih]

def grouping (ι : Type) [DecidableEq ι] (m n : ℕ) :
    Matrix (Word ι (m*n)) (Word (Word ι m) n) ℂ :=
  Matrix.of fun p i => if p = flatten ι m n i then 1 else 0

section
variable [DecidableEq ι] [DecidableEq κ]

theorem grouping_isometry (m n : ℕ) : (grouping ι m n)ᴴ * grouping ι m n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (flatten ι m n i), Matrix.one_apply]
  · simp [grouping, (flatten_injective ι m n).eq_iff]
  · intro p _ hp
    simp [grouping, hp]
  · simp

theorem grouping_tensor (K : Matrix ι κ ℂ) (m n : ℕ) :
    (grouping ι m n)ᴴ * tensor K (m*n) * grouping κ m n = tensor (tensor K m) n := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (flatten κ m n j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (flatten ι m n i)]
    · simp [grouping, tensor_flatten]
    · intro p _ hp
      simp [grouping, hp]
    · simp
  · intro p _ hp
    simp [grouping, hp]
  · simp

theorem grouping_eigen (d : ι → ℝ) (m n : ℕ) :
    (grouping ι m n)ᴴ * rd (eigen d (m*n)) * grouping ι m n = rd (eigen (eigen d m) n) := by
  rw [← tensor_rd, grouping_tensor, tensor_rd, tensor_rd]

/-- The same weighted experiment works for repetitions of repetitions. -/
theorem AllMarks.regroup {d : ι → ℝ} {e : κ → ℝ} {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ}
    {K : Matrix ι κ ℂ} (h : AllMarks s δ a H d e R S K) (m : ℕ) (hm : 0 < m) :
    AllMarks s δ a (H^m) (eigen d m) (eigen e m) (tensor R m) (tensor S m) (tensor K m) := by
  intro n hn L hL
  have ht := (h (m*n) (Nat.mul_pos hm hn) L hL).compress (grouping_isometry (ι := ι) m n)
    (grouping_isometry (ι := κ) m n) (grouping_eigen d m n) (grouping_eigen e m n)
  rw [grouping_tensor, grouping_tensor, grouping_tensor, pow_mul] at ht
  exact ht
end

/-! ## From a logarithmic resolvent integral to the strip estimate

The variable t here is log u, so the measure is ordinary Lebesgue measure.
A transfer estimate compares a single evaluated column family with the
resolvents of its three costs. -/

open MeasureTheory

def resolvent [DecidableEq ι] (s r : ℝ) (d : ι → ℝ) (R : Matrix ι ι ℂ) (t : ℝ) :=
  exp (r * t) • (sumCost s (exp t) d R)⁻¹

theorem resolvent_psd [DecidableEq ι] {R : Matrix ι ι ℂ} {d : ι → ℝ}
    (hr : R.PosSemidef) (hd : ∀ i, 0 ≤ d i) (s r t : ℝ) :
    (resolvent s r d R t).PosSemidef :=
  psd_scale (sumCost_pos s (exp_pos t) hd hr).inv.posSemidef (exp_pos _).le

/-- The bilinear pairing of the row and column costs. -/
def pair (K : Matrix ι κ ℂ) (P : Matrix ι ι ℂ) (Q : Matrix κ κ ℂ) :=
  (trace (Kᴴ * P * K * Q)).re

theorem pair_left (K : Matrix ι κ ℂ) (P : Matrix ι ι ℂ) (Q : Matrix κ κ ℂ) :
    pair K P Q = (trace (P * (K * Q * Kᴴ))).re := by
  unfold pair
  rw [Matrix.mul_assoc Kᴴ P K, Matrix.mul_assoc Kᴴ,
    trace_mul_comm Kᴴ]
  simp only [Matrix.mul_assoc]

theorem pair_right (K : Matrix ι κ ℂ) (P : Matrix ι ι ℂ) (Q : Matrix κ κ ℂ) :
    pair K P Q = (trace (Q * (Kᴴ * P * K))).re := by
  unfold pair
  rw [trace_mul_comm _ Q]

theorem pair_positive {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ} (K : Matrix ι κ ℂ)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) : 0 ≤ pair K P Q :=
  trace_product_nonneg (hp.conjTranspose_mul_mul_same K) hq

theorem pair_grams (K : Matrix ι κ ℂ) (F : Matrix ι μ ℂ) (G : Matrix κ ν ℂ) :
    pair K (F * Fᴴ) (G * Gᴴ) = hs (Fᴴ * K * G) := by
  unfold pair hs
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Gᴴ]
  simp only [Matrix.mul_assoc]

theorem pair_scale (K : Matrix ι κ ℂ) (P : Matrix ι ι ℂ) (Q : Matrix κ κ ℂ) (u v : ℝ) :
    pair K (u • P) (v • Q) = u * v * pair K P Q := by
  unfold pair
  rw [Matrix.mul_smul Kᴴ u, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    trace_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  ring

theorem pair_inverse [DecidableEq ι] [DecidableEq κ] (K : Matrix ι κ ℂ)
    {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ} (hp : P.PosDef) (hq : Q.PosDef) :
    pair K P⁻¹ Q⁻¹ = hs (whiten hp * K * whiten hq) := by
  have ht := pair_grams K (whiten hp) (whiten hq)
  rw [whiten_hermitian, whiten_hermitian, show whiten hp * whiten hp = P⁻¹ from
    hp.inv.posSemidef.sqrt_mul_self, show whiten hq * whiten hq = Q⁻¹ from
    hq.inv.posSemidef.sqrt_mul_self] at ht
  exact ht

/-- Quantifying over the two real logarithmic parameters gives exactly the
sum-majorant finite tests on all repetitions. -/
def SumTests [DecidableEq ι] [DecidableEq κ] (s a H : ℝ) (d : ι → ℝ) (e : κ → ℝ)
    (R : Matrix ι ι ℂ) (S : Matrix κ κ ℂ) (K : Matrix ι κ ℂ) :=
  ∀ m : ℕ, 0 < m → ∀ t z : ℝ,
    pair (tensor K m) (resolvent s a (eigen d m) (tensor R m) t)
      (resolvent s (1 - a) (eigen e m) (tensor S m) z) ≤ H^m

/-- The comparison on a log interval of radius cm. This is the trace
form of the resolvent order inequality, with arbitrary positive tests. -/
def Transfer [DecidableEq ι] (s r C c : ℝ) (d : ι → ℝ) (R : Matrix ι ι ℂ)
    (F : Matrix ι μ ℂ) :=
  ∀ m : ℕ, 0 < m → ∀ B : Matrix (Word ι m) (Word ι m) ℂ, B.PosSemidef →
    (trace (tensor (F * Fᴴ) m * B)).re ≤ C *
      ∫ t in Set.Ioc (-(c * m)) (c * m),
        (trace (resolvent s r (eigen d m) (tensor R m) t * B)).re

/-- Outer integration requires no interchange of matrix-valued integrals.
Nonnegativity and a constant scalar bound suffice. -/
theorem interval_upper {f : ℝ → ℝ} {p b : ℝ} (hp : 0 ≤ p)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ b) :
    (∫ x in Set.Ioc (-p) p, f x) ≤ (2 * p) * b := by
  have hm : (∫ x in Set.Ioc (-p) p, f x) ≤ ∫ _x in Set.Ioc (-p) p, b := by
    apply integral_mono_of_nonneg (Eventually.of_forall (fun x => (h x).1))
      (integrable_const _)
    exact Eventually.of_forall fun x => (h x).2
  rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (by linarith : 0 ≤ p - -p),
    smul_eq_mul, show p - -p = 2 * p by ring] at hm
  exact hm

variable {C₀ C₁ c₀ c₁ : ℝ}

theorem strip_of_sum [DecidableEq ι] [DecidableEq κ] {d : ι → ℝ} {e : κ → ℝ}
    {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ} {K : Matrix ι κ ℂ}
    {F : Matrix ι μ ℂ} {G : Matrix κ ν ℂ}
    (hr : R.PosSemidef) (ht : S.PosSemidef) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hl : Transfer s a C₀ c₀ d R F) (hq : Transfer s (1-a) C₁ c₁ e S G)
    (hb : SumTests s a H d e R S K) : hs (Fᴴ * K * G) ≤ H := by
  refine remove_overhead (C := C₀ * C₁ * (2*c₀) * (2*c₁)) hH ?_
  intro m hm
  let P := tensor (F * Fᴴ) m
  let Q := tensor (G * Gᴴ) m
  let X := tensor K m
  let U := resolvent s a (eigen d m) (tensor R m)
  let V := resolvent s (1-a) (eigen e m) (tensor S m)
  have hU : ∀ t, (U t).PosSemidef :=
    resolvent_psd (tensor_psd hr m) (eigen_nonneg hd m) _ _
  have hV : ∀ z, (V z).PosSemidef :=
    resolvent_psd (tensor_psd ht m) (eigen_nonneg he m) _ _
  have hQ : Q.PosSemidef := tensor_psd (posSemidef_self_mul_conjTranspose G) m
  have inner (t : ℝ) : pair X (U t) Q ≤ C₁ * ((2 * (c₁ * m)) * H^m) := by
    rw [pair_right]
    refine (hq m hm _ ((hU t).conjTranspose_mul_mul_same X)).trans
      (mul_le_mul_of_nonneg_left (interval_upper (by positivity) ?_) hC₁)
    intro z
    rw [← pair_right]
    exact ⟨pair_positive X (hU t) (hV z), hb m hm t z⟩
  have outer : pair X P Q ≤ C₀ * ((2 * (c₀ * m)) * (C₁ * ((2 * (c₁ * m)) * H^m))) := by
    rw [pair_left]
    refine (hl m hm _ (hQ.mul_mul_conjTranspose_same X)).trans
      (mul_le_mul_of_nonneg_left (interval_upper (by positivity) ?_) hC₀)
    intro t
    rw [← pair_left]
    exact ⟨pair_positive X (hU t) hQ, inner t⟩
  have hpow : hs (Fᴴ * K * G) ^ m = pair X P Q := by
    unfold X P Q
    rw [← tensor_hs, ← tensor_mul F, ← tensor_mul G, ← tensor_adjoint, ← tensor_adjoint,
      pair_grams, tensor_adjoint, tensor_mul, tensor_mul]
  rw [hpow]
  refine outer.trans_eq ?_
  ring

section
variable [DecidableEq ι] [DecidableEq κ] {d : ι → ℝ} {e : κ → ℝ}
    {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ} {K : Matrix ι κ ℂ}

/-- The marked estimate implies all the repeated sum tests. In particular
the application to an arbitrary tensor power needs no new hypothesis. -/
theorem AllMarks.sum_tests (h : AllMarks s δ a H d e R S K)
    (ha : 0 < a) (ha1 : a < 1) (hs0 : 0 < s) (hs1 : s < 1) (hδ : 0 < δ)
    (hr : R.PosSemidef) (ht : S.PosSemidef) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hH : 0 ≤ H) : SumTests s a H d e R S K := by
  intro m hm t z
  have hd' := eigen_nonneg hd m
  have he' := eigen_nonneg he m
  have hr' := tensor_psd hr m
  have ht' := tensor_psd ht m
  have hb := finite_whitened ha ha1 hs0 hs1 hδ (pow_nonneg hH m)
    (sumCost_majorizes s (exp_pos t) hd' hr') (sumCost_majorizes s (exp_pos z) he' ht')
    (h.regroup m hm)
  rw [whiten_hermitian, ← Real.exp_mul, ← Real.exp_mul, mul_comm t a, mul_comm z (1-a)] at hb
  unfold resolvent
  rw [pair_scale, pair_inverse _ (sumCost_pos s (exp_pos t) hd' hr')
    (sumCost_pos s (exp_pos z) he' ht')]
  exact hb

theorem strip_of_marks {F : Matrix ι μ ℂ} {G : Matrix κ ν ℂ}
    (ha : 0 < a) (ha1 : a < 1) (hs0 : 0 < s) (hs1 : s < 1) (hδ : 0 < δ)
    (hr : R.PosSemidef) (ht : S.PosSemidef) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hl : Transfer s a C₀ c₀ d R F) (hq : Transfer s (1-a) C₁ c₁ e S G)
    (hb : AllMarks s δ a H d e R S K) : hs (Fᴴ * K * G) ≤ H :=
  strip_of_sum hr ht hd he hH hC₀ hC₁ hc₀ hc₁ hl hq
    (hb.sum_tests ha ha1 hs0 hs1 hδ hr ht hd he hH)
end

/-! ## Fourier energy and resolvent duality

Logarithmic coordinates absorb the change of variables. The Fourier-side
hypothesis below records inversion at the evaluated line and the weighted
energy estimate from the three boundary lines. Matrices of columns let us
take any positive trace test without introducing a dimension-dependent loss.
-/

theorem cost_scale (A : Matrix ι ι ℂ) (X : Matrix ι μ ℂ) (r : ℝ) :
    cost (r • A) X = r * cost A X := by
  unfold cost
  rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]

theorem cost_mono {A B : Matrix ι ι ℂ} (h : A ⪯ B) (X : Matrix ι μ ℂ) :
    cost A X ≤ cost B X := by
  have ht := psd_trace ((show (B - A).PosSemidef from h).conjTranspose_mul_mul_same X)
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.nonneg_iff, Complex.sub_re,
    sub_nonneg] at ht
  exact ht.1

theorem real_adjoint_trace (X Y : Matrix ι μ ℂ) :
    (trace (Xᴴ * Y)).re = (trace (Yᴴ * X)).re := by
  have h := trace_conjTranspose (Xᴴ * Y)
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
  rw [h, Complex.star_def, Complex.conj_re]

theorem cost_sub {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (X Y : Matrix ι μ ℂ) :
    cost A (X - Y) = cost A X + cost A Y - 2 * (trace (Yᴴ * A * X)).re := by
  have h := real_adjoint_trace (A * Y) X
  rw [conjTranspose_mul, hA.eq, ← Matrix.mul_assoc Xᴴ] at h
  unfold cost
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    trace_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
  linarith only [h]

/-- Completion of the square, with an arbitrary real multiplier. -/
theorem resolvent_square [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosDef)
    (X Y : Matrix ι μ ℂ) (q : ℝ) :
    2 * q * (trace (Xᴴ * Y)).re ≤ cost A Y + q^2 * cost A⁻¹ X := by
  have hi := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hz := cost_nonneg hA.posSemidef (Y - q • (A⁻¹ * X))
  rw [cost_sub hA.isHermitian] at hz
  have h1 : (q • (A⁻¹ * X))ᴴ * A = q • Xᴴ := by
    rw [conjTranspose_smul, star_trivial, conjTranspose_mul, hA.inv.isHermitian.eq,
      Matrix.smul_mul, Matrix.mul_assoc, hi, Matrix.mul_one]
  unfold cost at *
  rw [h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_smul,
    trace_smul, Complex.smul_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, ← Matrix.mul_assoc Xᴴ A⁻¹ X] at hz
  linarith only [hz]

def amplitude (r t : ℝ) (X Y : Matrix ι μ ℂ) :=
  exp (r * t / 2) * (trace (Xᴴ * Y)).re

/-- Normalized transform data for the m-th tensor power. The constant
absorbs the Fourier normalization, Gaussian line bounds and Jacobian. -/
def FourierData [DecidableEq ι] (s r C : ℝ) (d : ι → ℝ) (R : Matrix ι ι ℂ)
    (F : Matrix ι μ ℂ) :=
  ∀ m : ℕ, 0 < m → ∀ Y : Matrix (Word μ m) (Word ι m) ℂ,
    ∃ g : ℝ → Matrix (Word ι m) (Word ι m) ℂ,
      Integrable (fun t => cost (sumCost s (exp t) (eigen d m) (tensor R m)) (g t)) ∧
      (∫ t, cost (sumCost s (exp t) (eigen d m) (tensor R m)) (g t)) ≤ C * hs Y ∧
      ∀ X : Matrix (Word ι m) (Word ι m) ℂ, Integrable (fun t => amplitude r t X (g t)) ∧
        (∫ t, amplitude r t X (g t)) = (trace (Xᴴ * (tensor F m * Y))).re

variable {r : ℝ}

/-- Duality step before cutting off the tails of the integral. -/
theorem FourierData.duality [DecidableEq ι] {R : Matrix ι ι ℂ}
    {d : ι → ℝ} {F : Matrix ι μ ℂ} (h : FourierData s r C₀ d R F)
    (hC : 0 < C₀) (hd : ∀ i, 0 ≤ d i) (hr : R.PosSemidef)
    (m : ℕ) (hm : 0 < m) (X : Matrix (Word ι m) (Word ι m) ℂ)
    (hint : Integrable (fun t => cost (resolvent s r (eigen d m) (tensor R m) t) X)) :
    cost (tensor (F * Fᴴ) m) X ≤
      C₀ * ∫ t, cost (resolvent s r (eigen d m) (tensor R m) t) X := by
  let Y := (tensor F m)ᴴ * X
  obtain ⟨g, hg, hg', hi⟩ := h m hm Y
  obtain ⟨hamp, hinv⟩ := hi X
  have hx : (trace (Xᴴ * (tensor F m * Y))).re = hs Y := by
    unfold hs
    congr 2
    rw [show Yᴴ = Xᴴ * tensor F m by unfold Y; rw [conjTranspose_mul, conjTranspose_conjTranspose],
      Matrix.mul_assoc]
  have hsimp : cost (tensor (F * Fᴴ) m) X = hs Y := by
    rw [← hx, ← tensor_mul F, ← tensor_adjoint]
    simp only [cost, Y, Matrix.mul_assoc]
  let A := fun t => sumCost s (exp t) (eigen d m) (tensor R m)
  have hle (t : ℝ) : 2 * C₀ * amplitude r t X (g t) ≤
      cost (A t) (g t) + C₀ ^ 2 * cost (resolvent s r (eigen d m) (tensor R m) t) X := by
    have hp : (A t).PosDef :=
      sumCost_pos s (exp_pos t) (eigen_nonneg hd m) (tensor_psd hr m)
    have he := resolvent_square hp X (g t) (C₀ * exp (r * t / 2))
    have heq : exp (r * t / 2)^2 = exp (r * t) := by
      rw [sq, ← exp_add, add_halves]
    rw [mul_pow, heq] at he
    rw [resolvent, cost_scale, amplitude]
    change _ ≤ _ + C₀^2 * (exp (r * t) * cost (A t)⁻¹ X)
    linarith only [he]
  have hi' := integral_mono (hamp.const_mul (2*C₀)) (hg.add (hint.const_mul (C₀^2))) hle
  simp only [Pi.add_apply] at hi'
  rw [integral_const_mul, hinv, hx, integral_add hg (hint.const_mul (C₀^2)),
    integral_const_mul] at hi'
  rw [hsimp]
  apply le_of_mul_le_mul_left _ hC
  linarith only [hi', hg']

/-! ## Spectral bounds for the tails -/

section
variable [DecidableEq ι]

theorem scalar_pos {b : ℝ} (hb : 0 < b) : (b • (1 : Matrix ι ι ℂ)).PosDef := by
  rw [← rd_const]
  apply posDef_diagonal_iff.mpr
  intro i
  exact lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨hb.le, rfl⟩)
    (by exact ne_of_apply_ne Complex.re hb.ne)

theorem scalar_inv {b : ℝ} (hb : 0 < b) :
    (b • (1 : Matrix ι ι ℂ))⁻¹ = b⁻¹ • (1 : Matrix ι ι ℂ) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]

theorem scalar_mono {b c : ℝ} (h : b ≤ c) :
    b • (1 : Matrix ι ι ℂ) ⪯ c • (1 : Matrix ι ι ℂ) := by
  rw [← rd_const, ← rd_const]
  exact rd_mono fun _ => h

theorem cost_one (X : Matrix ι μ ℂ) : cost (1 : Matrix ι ι ℂ) X = hs X := by
  unfold cost hs
  rw [Matrix.mul_one]

/-- Reversing order by inversion, tested against arbitrary columns.
This uses the same square completion as the Fourier inequality. -/
theorem cost_inv_antitone {A B : Matrix ι ι ℂ} (ha : A.PosDef) (hb : B.PosDef)
    (h : A ⪯ B) (X : Matrix ι μ ℂ) : cost B⁻¹ X ≤ cost A⁻¹ X := by
  have hi := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit)
  have he : cost B (B⁻¹ * X) = cost B⁻¹ X := by
    unfold cost
    rw [conjTranspose_mul, hb.inv.isHermitian.eq, Matrix.mul_assoc Xᴴ B⁻¹ B, hi,
      Matrix.mul_one, Matrix.mul_assoc]
  have hx := cost_mono h (B⁻¹ * X)
  rw [he] at hx
  have ht := resolvent_square ha X (B⁻¹ * X) 1
  rw [← Matrix.mul_assoc Xᴴ] at ht
  change 2 * 1 * cost B⁻¹ X ≤ _ at ht
  linarith only [ht, hx]

structure SpectralBounds (p : ℝ) (d : ι → ℝ) (R : Matrix ι ι ℂ) : Prop where
  nonneg : 0 ≤ p
  lower : exp (-p) • (1 : Matrix ι ι ℂ) ⪯ R
  upper : R ⪯ exp p • (1 : Matrix ι ι ℂ)
  bound : ∀ i, d i ≤ exp p

variable {d : ι → ℝ} {R : Matrix ι ι ℂ} {p : ℝ}

theorem spectral_bounds (hR : R.PosDef) (hd : ∀ i, 0 ≤ d i) :
    ∃ p : ℝ, SpectralBounds p d R := by
  let vals := hR.isHermitian.eigenvalues
  let U : Matrix ι ι ℂ := hR.isHermitian.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := hR.isHermitian.eigenvectorUnitary.property.2
  have hspec : U * rd vals * Uᴴ = R := hR.isHermitian.spectral_theorem.symm
  let p : ℝ := ∑ i, (|log (vals i)| + d i)
  have hp : 0 ≤ p := Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (hd i)
  have hi (i : ι) : |log (vals i)| + d i ≤ p :=
    Finset.single_le_sum (f := fun j => |log (vals j)| + d j)
      (fun j _ => add_nonneg (abs_nonneg _) (hd j)) (Finset.mem_univ i)
  have hlog (i : ι) : |log (vals i)| ≤ p :=
    (le_add_of_nonneg_right (hd i)).trans (hi i)
  have h1 : exp (-p) • (1 : Matrix ι ι ℂ) ⪯ rd vals := by
    rw [← rd_const]
    apply rd_mono
    intro i
    rw [← log_le_log_iff (exp_pos _) (show 0 < vals i from hR.eigenvalues_pos i), log_exp]
    exact (abs_le.mp (hlog i)).1
  have h2 : rd vals ⪯ exp p • (1 : Matrix ι ι ℂ) := by
    rw [← rd_const]
    apply rd_mono
    intro i
    rw [← log_le_iff_le_exp (show 0 < vals i from hR.eigenvalues_pos i)]
    exact (abs_le.mp (hlog i)).2
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · simpa only [conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hu, hspec] using h1.compress Uᴴ
  · simpa only [conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hu, hspec] using h2.compress Uᴴ
  · intro i
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans (hi i)).trans
      (by linarith only [add_one_le_exp p])

theorem SpectralBounds.power (h : SpectralBounds p d R) (hr : R.PosSemidef)
    (hd : ∀ i, 0 ≤ d i) (m : ℕ) :
    SpectralBounds (p * m) (eigen d m) (tensor R m) := by
  have hp := h.nonneg
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have ht := h.lower.tensor_mono (scalar_pos (exp_pos _)).posSemidef hr m
    rw [tensor_floor, ← exp_nat_mul, mul_neg, mul_comm (m:ℝ) p] at ht
    exact ht
  · have ht := h.upper.tensor_mono hr (scalar_pos (exp_pos _)).posSemidef m
    rw [tensor_floor, ← exp_nat_mul, mul_comm (m:ℝ) p] at ht
    exact ht
  · intro i
    rw [mul_comm p, exp_nat_mul]
    exact eigen_le_pow hd (exp_pos _).le h.bound m i

theorem SpectralBounds.center (h : SpectralBounds p d R) (hd : ∀ i, 0 ≤ d i)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ} (ht1 : t ≤ 1) :
    sumCost s (exp t) d R ⪯ exp (p + 3) • (1 : Matrix ι ι ℂ) := by
  have hp := h.nonneg
  have hlin : (1 - s) * t ≤ 1 := (mul_le_of_le_one_right
    (sub_nonneg.mpr hs1) ht1).trans (sub_le_self _ hs0)
  have hu : R ⪯ exp (p + 1) • (1 : Matrix ι ι ℂ) :=
    h.upper.trans (scalar_mono (exp_le_exp.mpr (by linarith)))
  have hv : rd (fun i => middle s (exp t) (d i)) ⪯
      exp (p + 1) • (1 : Matrix ι ι ℂ) := by
    rw [← rd_const]
    apply rd_mono
    intro i
    have hdy : (d i) ^ s ≤ exp p := by
      refine (rpow_le_rpow (hd i) (h.bound i) hs0).trans ?_
      rw [← Real.exp_mul]
      exact exp_le_exp.mpr (mul_le_of_le_one_right hp hs1)
    rw [middle, ← Real.exp_mul, add_comm p, exp_add]
    exact mul_le_mul (exp_le_exp.mpr (by linarith only [hlin])) hdy
      (rpow_nonneg (hd i) _) (exp_pos _).le
  have hw : exp t • (1 : Matrix ι ι ℂ) ⪯ exp (p + 1) • (1 : Matrix ι ι ℂ) :=
    scalar_mono (exp_le_exp.mpr (by linarith))
  refine ((hu.add hv).add hw).trans ?_
  rw [← add_smul, ← add_smul]
  apply scalar_mono
  rw [show p + 3 = (p + 1) + 2 by ring, exp_add (p + 1) 2]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos (p+1)).le]

end

/-! ## Removing the tails in logarithmic coordinates -/

theorem exp_integrable {f : ℝ → ℝ} {b c : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hl : ∀ t, f t ≤ b * exp (r*t)) (hu : ∀ t, f t ≤ c * exp ((r-1)*t)) :
    Integrable f := by
  have hL : IntegrableOn f (Set.Iic 0) := by
    apply ((integrableOn_exp_mul_Iic hr 0).integrable.const_mul b).mono'
      hf.aestronglyMeasurable
    exact Eventually.of_forall fun t => (Real.norm_of_nonneg (hn t)).trans_le (hl t)
  have hU : IntegrableOn f (Set.Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (sub_neg.mpr hr1) 0).integrable.const_mul c).mono'
      hf.aestronglyMeasurable
    exact Eventually.of_forall fun t => (Real.norm_of_nonneg (hn t)).trans_le (hu t)
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hL.union hU

theorem truncate_integral {f : ℝ → ℝ} {T p b N : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hn : 0 ≤ N) (ht : 1 ≤ T)
    (h1 : p + b ≤ r * T) (h2 : b ≤ (1 - r) * T)
    (hf : Integrable f) (h0 : ∀ t, 0 ≤ f t)
    (hl : ∀ t, f t ≤ N * exp p * exp (r*t)) (hu : ∀ t, f t ≤ N * exp ((r-1)*t))
    (hc : ∀ t ∈ Set.Ioc (0:ℝ) 1, N * exp (-b) ≤ f t) :
    (∫ t, f t) ≤ (1 + 1/r + 1/(1-r)) * ∫ t in Set.Ioc (-T) T, f t := by
  let I := ∫ t in Set.Ioc (-T) T, f t
  have ht0 : -T ≤ 0 := by linarith
  have hrr := sub_pos.mpr hr1
  have hmid : N * exp (-b) ≤ I := by
    have h := setIntegral_mono_on (μ := volume)
      (integrable_const (N * exp (-b))) hf.integrableOn measurableSet_Ioc hc
    rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one,
      smul_eq_mul, one_mul] at h
    refine h.trans (setIntegral_mono_set hf.integrableOn (Eventually.of_forall h0) ?_)
    exact Eventually.of_forall fun _ hx => ⟨ht0.trans_lt hx.1, hx.2.trans ht⟩
  have hleft : (∫ t in Set.Iic (-T), f t) ≤ 1/r * I := by
    have hh := integral_mono (hf.integrableOn (s := Set.Iic (-T)))
      ((integrableOn_exp_mul_Iic hr (-T)).integrable.const_mul (N * exp p)) hl
    rw [integral_const_mul, integral_exp_mul_Iic hr] at hh
    refine hh.trans ?_
    rw [← mul_div_assoc, mul_assoc N, ← exp_add, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [h1] : p + r * -T ≤ -b)) hn).trans hmid) hr.le
  have hright : (∫ t in Set.Ioi T, f t) ≤ 1/(1-r) * I := by
    have hh := integral_mono (hf.integrableOn (s := Set.Ioi T))
      ((integrableOn_exp_mul_Ioi (sub_neg.mpr hr1) T).integrable.const_mul N) hu
    rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr hr1)] at hh
    refine hh.trans ?_
    rw [show r-1 = -(1-r) by ring, neg_div_neg_eq, ← mul_div_assoc, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [h2] : -(1-r) * T ≤ -b)) hn).trans hmid) hrr.le
  have hj := intervalIntegral.integral_Iic_add_Ioi (hf.integrableOn (s := Set.Iic T))
    hf.integrableOn
  have hm := intervalIntegral.integral_Iic_sub_Iic (hf.integrableOn (s := Set.Iic (-T)))
    (hf.integrableOn (s := Set.Iic T))
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at hm
  unfold I at hleft hright
  linarith only [hj, hm, hleft, hright]

section
variable [DecidableEq ι] {d : ι → ℝ} {R : Matrix ι ι ℂ} {p : ℝ}

theorem continuous_cost_resolvent (s r : ℝ) (hd : ∀ i, 0 ≤ d i) (hr : R.PosSemidef)
    (X : Matrix ι μ ℂ) : Continuous (fun t => cost (resolvent s r d R t) X) := by
  have hy : Continuous (fun t : ℝ => sumCost s (exp t) d R) := by
    unfold sumCost rd middle
    refine (continuous_const.add (Continuous.matrix_diagonal ?_)).add
      (Real.continuous_exp.smul continuous_const)
    apply continuous_pi
    intro i
    exact Complex.continuous_ofReal.comp
      ((Real.continuous_exp.rpow_const (fun x => Or.inl (exp_pos x).ne')).mul continuous_const)
  have hi : Continuous (fun t : ℝ => (sumCost s (exp t) d R)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    refine (continuousAt_matrix_inv _ ?_).comp hy.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp
      (sumCost_pos s (exp_pos t) hd hr).isUnit).ne_zero
  have hres : Continuous (resolvent s r d R) :=
    ((continuous_const.mul continuous_id).rexp).smul hi
  exact Complex.continuous_re.comp
    ((continuous_const.matrix_mul hres).matrix_mul continuous_const).matrix_trace

theorem SpectralBounds.resolvent_envelopes (h : SpectralBounds p d R)
    (hd : ∀ i, 0 ≤ d i) (hR : R.PosSemidef) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hr : 0 < r) (X : Matrix ι μ ℂ) (t : ℝ) :
    cost (resolvent s r d R t) X ≤ hs X * exp p * exp (r*t) ∧
    cost (resolvent s r d R t) X ≤ hs X * exp ((r - 1) * t) ∧
    (t ∈ Set.Ioc (0:ℝ) 1 → hs X * exp (-(p+3)) ≤ cost (resolvent s r d R t) X) := by
  let A := sumCost s (exp t) d R
  have hA : A.PosDef := sumCost_pos s (exp_pos t) hd hR
  have hmaj := sumCost_majorizes s (exp_pos t) hd hR
  have hL := cost_inv_antitone (scalar_pos (exp_pos (-p))) hA
    (h.lower.trans hmaj.joint_le) X
  have hU := cost_inv_antitone (scalar_pos (exp_pos t)) hA hmaj.floor_le X
  rw [scalar_inv (exp_pos _), cost_scale, cost_one, ← Real.exp_neg, neg_neg] at hL
  rw [scalar_inv (exp_pos _), cost_scale, cost_one, ← Real.exp_neg] at hU
  rw [resolvent, cost_scale]
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hL (exp_pos _).le).trans_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left hU (exp_pos _).le).trans_eq ?_
    rw [show (r-1)*t = r*t + -t by ring, exp_add]
    ring
  · intro ht
    have hC := cost_inv_antitone hA (scalar_pos (exp_pos _)) (h.center hd hs0 hs1 ht.2) X
    rw [scalar_inv (exp_pos _), cost_scale, cost_one, ← Real.exp_neg, mul_comm] at hC
    exact hC.trans (le_mul_of_one_le_left (cost_nonneg hA.inv.posSemidef X)
      (one_le_exp_iff.mpr (mul_nonneg hr.le ht.1.le)))

end

/-- Fourier inversion and a uniform three-line energy bound imply the
resolvent transfer estimate. The integration window grows only linearly
in the number of copies. -/
theorem FourierData.transfer [DecidableEq ι] {R : Matrix ι ι ℂ}
    {d : ι → ℝ} {F : Matrix ι μ ℂ} (h : FourierData s r C₀ d R F)
    (hC : 0 < C₀) (hd : ∀ i, 0 ≤ d i) (hR : R.PosDef)
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) (hr1 : r < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Transfer s r C c d R F := by
  obtain ⟨p, hp⟩ := spectral_bounds hR hd
  have hp0 := hp.nonneg
  have hrr := sub_pos.mpr hr1
  let c := max 1 (max ((2*p + 3)/r) ((p + 3)/(1-r)))
  have hc : 1 ≤ c := le_max_left _ _
  have hc1 : 2*p + 3 ≤ r*c := by
    rw [mul_comm r, ← div_le_iff₀ hr]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hc2 : p + 3 ≤ (1-r)*c := by
    rw [mul_comm (1-r), ← div_le_iff₀ hrr]
    exact (le_max_right _ _).trans (le_max_right _ _)
  let C := 1 + 1/r + 1/(1-r)
  have hC' : 0 < C := by unfold C; positivity
  refine ⟨C₀ * C, c, mul_pos hC hC', zero_lt_one.trans_le hc, ?_⟩
  intro m hm B hB
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm1
  let X := hB.sqrt
  have hX : X * Xᴴ = B := by
    unfold X
    rw [hB.posSemidef_sqrt.isHermitian.eq, hB.sqrt_mul_self]
  have trace_eq (A : Matrix (Word ι m) (Word ι m) ℂ) : (trace (A * B)).re = cost A X := by
    rw [cost_trace, Matrix.mul_assoc, hX]
  let f := fun t => cost (resolvent s r (eigen d m) (tensor R m) t) X
  have h0 : ∀ t, 0 ≤ f t := fun _ => cost_nonneg (resolvent_psd
    (tensor_psd hR.posSemidef m) (eigen_nonneg hd m) _ _ _) X
  have hsp := hp.power hR.posSemidef hd m
  have hh := hsp.resolvent_envelopes (eigen_nonneg hd m) (tensor_psd hR.posSemidef m)
    hs0.le hs1.le hr X
  have hi : Integrable f := exp_integrable hr hr1 (continuous_cost_resolvent _ _
    (eigen_nonneg hd m) (tensor_psd hR.posSemidef m) X) h0
    (fun t => (hh t).1) (fun t => (hh t).2.1)
  have htr : (∫ t, f t) ≤ C * ∫ t in Set.Ioc (-(c*m)) (c*m), f t := by
    refine truncate_integral (p := p * m) (b := p * m + 3) hr hr1 (hs_nonneg X)
      (one_le_mul_of_one_le_of_one_le hc hm1) ?_ ?_ hi h0
      (fun t => (hh t).1) (fun t => (hh t).2.1) (fun t => (hh t).2.2)
    · linarith only [mul_le_mul_of_nonneg_right hc1 hm0.le, hm1]
    · linarith only [mul_le_mul_of_nonneg_right hc2 hm0.le, hm1]
  simp only [trace_eq, mul_assoc C₀ C]
  exact (h.duality hC hd hR.posSemidef m hm X hi).trans (mul_le_mul_of_nonneg_left htr hC.le)

/-- The interpolated matrix bound with the marking and Fourier inputs
separated. Singular D is allowed. R and S are strictly positive here. -/
theorem strip_of_fourier [DecidableEq ι] [DecidableEq κ] {d : ι → ℝ} {e : κ → ℝ}
    {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ} {K : Matrix ι κ ℂ}
    {F : Matrix ι μ ℂ} {G : Matrix κ ν ℂ}
    (ha : 0 < a) (ha1 : a < 1) (hs0 : 0 < s) (hs1 : s < 1) (hδ : 0 < δ)
    (hr : R.PosDef) (ht : S.PosDef) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hH : 0 ≤ H) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hl : FourierData s a C₀ d R F) (hq : FourierData s (1-a) C₁ e S G)
    (hb : AllMarks s δ a H d e R S K) : hs (Fᴴ * K * G) ≤ H := by
  obtain ⟨_, _, hL, hc, htl⟩ := hl.transfer hC₀ hd hr hs0 hs1 ha ha1
  obtain ⟨_, _, hR, hc', htr⟩ := hq.transfer hC₁ he ht hs0 hs1 (sub_pos.mpr ha1)
    (sub_lt_self 1 ha)
  exact strip_of_marks ha ha1 hs0 hs1 hδ hr.posSemidef ht.posSemidef hd he hH
    hL.le hR.le hc.le hc'.le htl htr hb

/-! ## Three boundary tests

The profile `ρ` bounds the three Gaussian weights, including normalization
constants. `LineTransforms` isolates the contour shift, Plancherel and
Fourier inversion. It does not assume any of the three norm bounds. -/

omit [Fintype ι] [Fintype κ] in
theorem tensor_scale (b : ℝ) (X : Matrix ι κ ℂ) (m : ℕ) :
    tensor (b • X) m = (b^m) • tensor X m := by
  induction m with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    change tensor (b • X) n ⊗ₖ (b • X) = (b^(n+1)) • (tensor X n ⊗ₖ X)
    rw [ih, smul_kronecker, kronecker_smul, smul_smul, pow_succ]

theorem hs_scale (b : ℝ) (F : Matrix ι μ ℂ) : hs (b • F) = b^2 * hs F := by
  unfold hs
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    trace_smul, Complex.smul_re, smul_eq_mul, sq]

theorem tensor_contraction [DecidableEq μ] {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    {X : Matrix ι μ ℂ} (hx : Xᴴ * A * X ⪯ (1 : Matrix μ μ ℂ)) (m : ℕ)
    (Y : Matrix (Word μ m) κ ℂ) :
    cost (tensor A m) (tensor X m * Y) ≤ hs Y := by
  have h := hx.tensor_mono (hA.conjTranspose_mul_mul_same X) PosSemidef.one m
  rw [tensor_one] at h
  have h' := cost_mono h Y
  rw [cost_one, ← tensor_mul, ← tensor_mul, ← tensor_adjoint] at h'
  simpa only [cost, Matrix.mul_assoc, conjTranspose_mul] using h'

/-- An upper Parseval estimate on one shifted line, uniform in the
matrix used to weight that line. -/
def LineEstimate (m : ℕ) (β : ℝ) (ρ : ℝ → ℝ) (f : ℝ → Matrix ι μ ℂ)
    (Y : Matrix (Word μ m) (Word ι m) ℂ) (g : ℝ → Matrix (Word ι m) (Word ι m) ℂ) :=
  ∀ A : Matrix ι ι ℂ, A.PosSemidef →
    Integrable (fun t => cost (exp (β*t) • tensor A m) (g t)) ∧
    (∫ t, cost (exp (β*t) • tensor A m) (g t)) ≤
      ∫ v, ρ v * cost (tensor A m) (tensor (f v) m * Y)

/-- Common transformed columns, three vertical-line estimates and the
inversion formula at one interior point. The three frequency exponents
are 0, 1-s and 1 after using the log-resolvent variable. -/
def LineTransforms (s r : ℝ) (F : Matrix ι μ ℂ) (f₀ f₁ fV : ℝ → Matrix ι μ ℂ) :=
  ∃ ρ : ℝ → ℝ, (∀ t, 0 ≤ ρ t) ∧ Integrable ρ ∧
  ∀ m : ℕ, 0 < m → ∀ Y : Matrix (Word μ m) (Word ι m) ℂ,
    ∃ g : ℝ → Matrix (Word ι m) (Word ι m) ℂ,
      LineEstimate m 0 ρ f₀ Y g ∧ LineEstimate m (1-s) ρ f₁ Y g ∧
      LineEstimate m 1 ρ fV Y g ∧
      ∀ X : Matrix (Word ι m) (Word ι m) ℂ, Integrable (fun t => amplitude r t X (g t)) ∧
        (∫ t, amplitude r t X (g t)) = (trace (Xᴴ * (tensor F m * Y))).re

theorem LineEstimate.scaled_bound [DecidableEq μ] {m : ℕ} {β b : ℝ}
    {ρ : ℝ → ℝ} {f : ℝ → Matrix ι μ ℂ} {Y : Matrix (Word μ m) (Word ι m) ℂ}
    {g : ℝ → Matrix (Word ι m) (Word ι m) ℂ} {A : Matrix ι ι ℂ}
    (h : LineEstimate m β ρ f ((b^m) • Y) g) (hn : ∀ t, 0 ≤ ρ t)
    (hi : Integrable ρ) (hp : A.PosSemidef)
    (hf : ∀ v, (b • f v)ᴴ * A * (b • f v) ⪯ (1 : Matrix μ μ ℂ)) :
    Integrable (fun t => cost (exp (β*t) • tensor A m) (g t)) ∧
    (∫ t, cost (exp (β*t) • tensor A m) (g t)) ≤ (∫ t, ρ t) * hs Y := by
  obtain ⟨hi', hb⟩ := h A hp
  refine ⟨hi', hb.trans ?_⟩
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg ?_ (hi.mul_const (hs Y)) ?_
  · exact Eventually.of_forall fun v =>
      mul_nonneg (hn v) (cost_nonneg (tensor_psd hp m) _)
  · refine Eventually.of_forall fun v => mul_le_mul_of_nonneg_left ?_ (hn v)
    have hcost := tensor_contraction hp (hf v) m Y
    rw [tensor_scale, Matrix.smul_mul] at hcost
    rw [Matrix.mul_smul]
    exact hcost

theorem cost_add (A B : Matrix ι ι ℂ) (X : Matrix ι μ ℂ) :
    cost (A + B) X = cost A X + cost B X := by
  unfold cost
  rw [Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]

omit [Fintype ι] in
theorem sumCost_lines [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (s t : ℝ) (R : Matrix ι ι ℂ) (m : ℕ) :
    sumCost s (exp t) (eigen d m) (tensor R m) =
      exp (0 * t) • tensor R m +
      exp ((1-s) * t) • tensor (rd (fun i => d i ^ s)) m +
      exp (1 * t) • tensor (1 : Matrix ι ι ℂ) m := by
  have h := tensor_middle s (w := 1) zero_lt_one hd m
  simp only [middle, one_rpow, one_pow, one_mul] at h
  unfold sumCost middle
  rw [zero_mul, exp_zero, one_smul, one_mul, tensor_one, h,
    mul_comm (1-s) t, Real.exp_mul, rd_scale]

/-- The three norm tests control a single energy integral with a constant
independent of dimension and repetition count. -/
theorem LineTransforms.energy [DecidableEq ι] [DecidableEq μ]
    {F : Matrix ι μ ℂ} {f₀ f₁ fV : ℝ → Matrix ι μ ℂ} {R : Matrix ι ι ℂ}
    {d : ι → ℝ} {b : ℝ}
    (h : LineTransforms s r F f₀ f₁ fV) (hr : R.PosSemidef) (hd : ∀ i, 0 ≤ d i)
    (h₀ : ∀ v, (b • f₀ v)ᴴ * R * (b • f₀ v) ⪯ (1 : Matrix μ μ ℂ))
    (h₁ : ∀ v, (b • f₁ v)ᴴ * rd (fun i => d i^s) * (b • f₁ v) ⪯ (1 : Matrix μ μ ℂ))
    (hV : ∀ v, (b • fV v)ᴴ * (b • fV v) ⪯ (1 : Matrix μ μ ℂ)) :
    ∃ C : ℝ, 0 < C ∧ FourierData s r C d R (b • F) := by
  obtain ⟨ρ, hn, hi, h⟩ := h
  have hpos : 0 ≤ ∫ t, ρ t := integral_nonneg hn
  refine ⟨3 * (∫ t, ρ t) + 1, by positivity, ?_⟩
  intro m hm Y
  obtain ⟨g, h0, h1, h2, hg⟩ := h m hm ((b^m) • Y)
  have hmarg : (rd fun i => d i ^ s).PosSemidef :=
    rd_nonneg fun i => rpow_nonneg (hd i) _
  obtain ⟨hi0, he0⟩ := h0.scaled_bound hn hi hr h₀
  obtain ⟨hi1, he1⟩ := h1.scaled_bound hn hi hmarg h₁
  obtain ⟨hi2, he2⟩ := h2.scaled_bound hn hi (PosSemidef.one (n := ι))
    (fun v => by rw [Matrix.mul_one]; exact hV v)
  refine ⟨g, ?_, ?_, ?_⟩
  · simp only [sumCost_lines hd, cost_add]
    exact (hi0.add hi1).add hi2
  · simp only [sumCost_lines hd, cost_add]
    have hi' := integral_add (hi0.add hi1) hi2
    simp only [Pi.add_apply] at hi'
    rw [hi', integral_add hi0 hi1]
    linarith only [he0, he1, he2, hs_nonneg Y]
  · intro X
    rw [tensor_scale, Matrix.smul_mul, ← Matrix.mul_smul]
    exact hg X

/-- A positive trace test against an inverse decreases when its cost grows. -/
theorem trace_inverse_antitone [DecidableEq ι] {A B C : Matrix ι ι ℂ}
    (ha : A.PosDef) (hb : B.PosDef) (h : A ⪯ B) (hc : C.PosSemidef) :
    (trace (B⁻¹ * C)).re ≤ (trace (A⁻¹ * C)).re := by
  have hx := cost_inv_antitone ha hb h hc.sqrt
  rwa [cost_trace, cost_trace, Matrix.mul_assoc B⁻¹, Matrix.mul_assoc A⁻¹,
    hc.posSemidef_sqrt.isHermitian.eq, hc.sqrt_mul_self] at hx

theorem trace_resolvent_antitone [DecidableEq ι] {d : ι → ℝ} {A B C : Matrix ι ι ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hd : ∀ i, 0 ≤ d i)
    (h : A ⪯ B) (hc : C.PosSemidef) (s r t : ℝ) :
    (trace (resolvent s r d B t * C)).re ≤ (trace (resolvent s r d A t * C)).re := by
  have h' : sumCost s (exp t) d A ⪯ sumCost s (exp t) d B := by
    unfold Below sumCost
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    exact h
  have hx := trace_inverse_antitone (sumCost_pos s (exp_pos t) hd ha)
    (sumCost_pos s (exp_pos t) hd hb) h' hc
  simp only [resolvent, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hx (exp_pos _).le

theorem SumTests.mono [DecidableEq ι] [DecidableEq κ] {d : ι → ℝ} {e : κ → ℝ}
    {R R' : Matrix ι ι ℂ} {S S' : Matrix κ κ ℂ} {K : Matrix ι κ ℂ}
    (h : SumTests s a H d e R S K)
    (hr : R.PosSemidef) (ht : S.PosSemidef) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hr' : R'.PosSemidef) (ht' : S'.PosSemidef) (hl : R ⪯ R') (hq : S ⪯ S') :
    SumTests s a H d e R' S' K := by
  intro m hm t z
  let X := tensor K m
  have hu := resolvent_psd (tensor_psd hr m) (eigen_nonneg hd m) s a t
  have hv := resolvent_psd (tensor_psd ht' m) (eigen_nonneg he m) s (1-a) z
  refine le_trans ?_ (h m hm t z)
  refine le_trans (b := pair X (resolvent s a (eigen d m) (tensor R m) t)
    (resolvent s (1-a) (eigen e m) (tensor S' m) z)) ?_ ?_
  · rw [pair_left, pair_left]
    exact trace_resolvent_antitone (tensor_psd hr m) (tensor_psd hr' m)
      (eigen_nonneg hd m) (hl.tensor_mono hr hr' m) (hv.mul_mul_conjTranspose_same X) _ _ _
  · rw [pair_right, pair_right]
    exact trace_resolvent_antitone (tensor_psd ht m) (tensor_psd ht' m)
      (eigen_nonneg he m) (hq.tensor_mono ht ht' m) (hu.conjTranspose_mul_mul_same X) _ _ _

/-! ## Singular joint costs -/

variable {b : ℝ}

omit [Fintype μ] in
theorem scaled_gram (b : ℝ) (F : Matrix ι μ ℂ) (A : Matrix ι ι ℂ) :
    (b • F)ᴴ * A * (b • F) = b^2 • (Fᴴ * A * F) := by
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, sq]

theorem scale_contraction [DecidableEq μ] {F : Matrix ι μ ℂ} {A : Matrix ι ι ℂ}
    (hf : Fᴴ * A * F ⪯ (1 : Matrix μ μ ℂ)) (hb : 0 < b) (hb1 : b < 1) :
    (b • F)ᴴ * A * (b • F) ⪯ (1 : Matrix μ μ ℂ) := by
  rw [scaled_gram]
  have h := (hf.scale (sq_nonneg b)).trans (scalar_mono (pow_le_one₀ hb.le hb1.le))
  rwa [one_smul] at h

/-- Three norm bounds written as matrix orders, together with a uniform
bound on the left line. No invertibility of either cost is required. -/
structure Boundaries [DecidableEq ι] [DecidableEq μ] (s : ℝ)
    (d : ι → ℝ) (R : Matrix ι ι ℂ) (f₀ f₁ fV : ℝ → Matrix ι μ ℂ) : Prop where
  row : ∀ v, (f₀ v)ᴴ * R * f₀ v ⪯ (1 : Matrix μ μ ℂ)
  middle : ∀ v, (f₁ v)ᴴ * rd (fun i => d i^s) * f₁ v ⪯ (1 : Matrix μ μ ℂ)
  outer : ∀ v, (fV v)ᴴ * fV v ⪯ (1 : Matrix μ μ ℂ)
  bounded : ∃ M : ℝ, 0 < M ∧ ∀ v, (f₀ v)ᴴ * f₀ v ⪯ M • (1 : Matrix μ μ ℂ)

theorem Boundaries.regularize [DecidableEq ι] [DecidableEq μ]
    {F : Matrix ι μ ℂ} {f₀ f₁ fV : ℝ → Matrix ι μ ℂ} {R : Matrix ι ι ℂ}
    {d : ι → ℝ} (h : Boundaries s d R f₀ f₁ fV)
    (ht : LineTransforms s r F f₀ f₁ fV) (hr : R.PosSemidef) (hd : ∀ i, 0 ≤ d i)
    (hb : 0 < b) (hb1 : b < 1) :
    ∃ A : Matrix ι ι ℂ, R ⪯ A ∧ A.PosDef ∧ ∃ C : ℝ, 0 < C ∧
      FourierData s r C d A (b • F) := by
  obtain ⟨M, hM, hm⟩ := h.bounded
  let ε := (1-b^2)/M
  have hε : 0 < ε := div_pos (by nlinarith only [hb, hb1]) hM
  let A := R + ε • (1 : Matrix ι ι ℂ)
  have hA : A.PosDef := PosDef.posSemidef_add hr (scalar_pos hε)
  have hle : R ⪯ A := by
    rw [Below, show A = R + ε • 1 from rfl, add_sub_cancel_left]
    exact psd_scale PosSemidef.one hε.le
  refine ⟨A, hle, hA, ht.energy hA.posSemidef hd ?_ ?_ ?_⟩
  · intro v
    have h' := (h.row v).add ((hm v).scale hε.le)
    rw [smul_smul, show 1 + (ε*M) • (1 : Matrix μ μ ℂ) = (1 + ε*M) • (1 : Matrix μ μ ℂ)
      by rw [add_smul, one_smul]] at h'
    have hx := h'.scale (sq_nonneg b)
    rw [smul_smul] at hx
    have he : b^2 * (1 + ε * M) ≤ 1 := by
      unfold ε
      rw [div_mul_cancel₀ _ hM.ne']
      nlinarith only [sq_nonneg (1-b^2)]
    rw [scaled_gram, show A = R + ε • 1 from rfl, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    simpa only [one_smul] using hx.trans (scalar_mono he)
  · exact fun v => scale_contraction (h.middle v) hb hb1
  · intro v
    have hz : (fV v)ᴴ * (1 : Matrix ι ι ℂ) * fV v ⪯ (1 : Matrix μ μ ℂ) := by
      rw [Matrix.mul_one]
      exact h.outer v
    simpa only [Matrix.mul_one] using scale_contraction hz hb hb1

theorem unscale {q H : ℝ} (h : ∀ b : ℝ, 0 < b → b < 1 → b^4 * q ≤ H) : q ≤ H := by
  have hf : Continuous (fun b : ℝ => b^4 * q) := (continuous_id.pow 4).mul continuous_const
  have ht : Tendsto (fun b : ℝ => b^4 * q) (𝓝[<] 1) (𝓝 (1^4 * q)) :=
    hf.continuousAt.continuousWithinAt
  rw [one_pow, one_mul] at ht
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)] with b hb1 hb
  exact h b hb hb1

/-- Three norm tests imply the interpolated bound, assuming the shifted
Fourier identities and the repeated finite sum tests.
The joint and marginal costs can all be singular. -/
theorem three_lines_of_sum [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
    {d : ι → ℝ} {e : κ → ℝ} {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ} {K : Matrix ι κ ℂ}
    {F : Matrix ι μ ℂ} {G : Matrix κ ν ℂ}
    {f₀ f₁ fV : ℝ → Matrix ι μ ℂ} {g₀ g₁ gV : ℝ → Matrix κ ν ℂ}
    (ha : 0 < a) (ha1 : a < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hr : R.PosSemidef) (ht : S.PosSemidef) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hH : 0 ≤ H) (hl : Boundaries s d R f₀ f₁ fV) (hq : Boundaries s e S g₀ g₁ gV)
    (hf : LineTransforms s a F f₀ f₁ fV) (hg : LineTransforms s (1-a) G g₀ g₁ gV)
    (hb : SumTests s a H d e R S K) : hs (Fᴴ * K * G) ≤ H := by
  apply unscale
  intro b hb0 hb1
  obtain ⟨A, hA, hAp, _, hC, hF⟩ := hl.regularize hf hr hd hb0 hb1
  obtain ⟨B, hB, hBp, _, hC', hG⟩ := hq.regularize hg ht he hb0 hb1
  have ht' := hb.mono hr ht hd he hAp.posSemidef hBp.posSemidef hA hB
  obtain ⟨_, _, hL, hc, htl⟩ := hF.transfer hC hd hAp hs0 hs1 ha ha1
  obtain ⟨_, _, hR, hc', htr⟩ := hG.transfer hC' he hBp hs0 hs1 (sub_pos.mpr ha1)
    (sub_lt_self 1 ha)
  have h := strip_of_sum hAp.posSemidef hBp.posSemidef hd he hH
    hL.le hR.le hc.le hc'.le htl htr ht'
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, hs_scale, show (b*b)^2 = b^4 by ring] at h
  exact h

/-- Three norm tests imply the interpolated bound, assuming the shifted
Fourier identities and the weighted inequality from coherent marking.
The joint and marginal costs can all be singular. -/
theorem three_lines [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
    {d : ι → ℝ} {e : κ → ℝ} {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ} {K : Matrix ι κ ℂ}
    {F : Matrix ι μ ℂ} {G : Matrix κ ν ℂ}
    {f₀ f₁ fV : ℝ → Matrix ι μ ℂ} {g₀ g₁ gV : ℝ → Matrix κ ν ℂ}
    (ha : 0 < a) (ha1 : a < 1) (hs0 : 0 < s) (hs1 : s < 1) (hδ : 0 < δ)
    (hr : R.PosSemidef) (ht : S.PosSemidef) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hH : 0 ≤ H) (hl : Boundaries s d R f₀ f₁ fV) (hq : Boundaries s e S g₀ g₁ gV)
    (hf : LineTransforms s a F f₀ f₁ fV) (hg : LineTransforms s (1-a) G g₀ g₁ gV)
    (hb : AllMarks s δ a H d e R S K) : hs (Fᴴ * K * G) ≤ H :=
  three_lines_of_sum ha ha1 hs0 hs1 hr ht hd he hH hl hq hf hg
    (hb.sum_tests ha ha1 hs0 hs1 hδ hr ht hd he hH)

/-! ## Exponential families realize the finite tests -/

def width (s : ℝ) := (1 - s)⁻¹

def factor (s u : ℝ) (z : ℂ) := Complex.exp (((log u * (1-s) / 2 : ℝ) : ℂ) * z)

def line (s u : ℝ) (W : Matrix ι κ ℂ) (x v : ℝ) := factor s u ⟨x,v⟩ • W

omit [Fintype ι] [Fintype κ] in
theorem entire_column (s u : ℝ) (W : Matrix ι κ ℂ) (i : ι) (j : κ) :
    Differentiable ℂ (fun z : ℂ => (factor s u z • W) i j) := by
  simp only [factor, Matrix.smul_apply, smul_eq_mul]
  exact ((differentiable_const _).mul differentiable_id).cexp.mul (differentiable_const _)

theorem factor_norm (hu : 0 < u) (s x v : ℝ) :
    ‖factor s u ⟨x,v⟩‖^2 = u^((1-s)*x) := by
  unfold factor
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq, ← Real.exp_add, Real.rpow_def_of_pos hu]
  congr 1
  change log u * (1-s) / 2 * x + log u * (1-s) / 2 * x = _
  ring

theorem factor_width (hu : 0 < u) (hs1 : s < 1) (x v : ℝ) :
    ‖factor s u ⟨x * width s,v⟩‖^2 = u^x := by
  rw [factor_norm hu, width, show (1-s) * (x * (1-s)⁻¹) = x by
    rw [mul_comm x, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hs1).ne', one_mul]]

theorem factor_bound (hu : 0 < u) (hs1 : s < 1) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ width s) (v : ℝ) : ‖factor s u ⟨x,v⟩‖^2 ≤ max 1 u := by
  have h1 := sub_pos.mpr hs1
  have h0 : 0 ≤ (1-s)*x := mul_nonneg h1.le hx
  have h2 : (1-s)*x ≤ 1 := by
    rw [width] at hx'
    exact (mul_le_mul_of_nonneg_left hx' h1.le).trans_eq (mul_inv_cancel₀ h1.ne')
  rw [factor_norm hu]
  rcases le_total u 1 with hl|hl
  · exact (Real.rpow_le_one hu.le hl h0).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le hl h2).trans
      ((Real.rpow_one _).trans_le (le_max_right _ _))

omit [Fintype ι] [Fintype κ] in
private theorem scalar_tower (r : ℝ) (M : Matrix ι κ ℂ) : (r:ℂ) • M = r • M := by
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

omit [Fintype κ] in
theorem complex_gram (z : ℂ) (W : Matrix ι κ ℂ) (A : Matrix ι ι ℂ) :
    (z • W)ᴴ * A * (z • W) = (‖z‖^2 : ℝ) • (Wᴴ * A * W) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, scalar_tower]

omit [Fintype ι] in
theorem complex_row (z : ℂ) (W : Matrix ι κ ℂ) :
    (z • W) * (z • W)ᴴ = (‖z‖^2 : ℝ) • (W * Wᴴ) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.mul_conj, ← Complex.sq_norm, scalar_tower]

theorem Majorizes.boundaries [DecidableEq ι] {d : ι → ℝ} {R P W : Matrix ι ι ℂ}
    (M : Majorizes s u d R P W) (hs1 : s < 1) :
    Boundaries s d R (line s u W 0) (line s u W 1) (line s u W (width s)) := by
  have hu := M.pos
  have hf : u • (Wᴴ * W) ⪯ (1 : Matrix ι ι ℂ) := by
    have h := M.floor_le.compress W
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, M.white] at h
  have he (v : ℝ) (x : ℝ) :
      (line s u W x v)ᴴ * line s u W x v = u ^ ((1-s) * x) • (Wᴴ * W) := by
    have h := complex_gram (factor s u ⟨x,v⟩) W 1
    rw [Matrix.mul_one, Matrix.mul_one, factor_norm hu] at h
    exact h
  constructor
  · intro v
    rw [line, complex_gram, factor_norm hu, mul_zero, rpow_zero, one_smul]
    have h := M.joint_le.compress W
    rwa [M.white] at h
  · intro v
    rw [line, complex_gram, factor_norm hu, mul_one]
    have h := M.middle_le.compress W
    unfold middle at h
    rwa [rd_scale, Matrix.mul_smul, Matrix.smul_mul, M.white] at h
  · intro v
    rw [he, width, mul_inv_cancel₀ (sub_pos.mpr hs1).ne', Real.rpow_one]
    exact hf
  · refine ⟨u⁻¹, inv_pos.mpr hu, fun v => ?_⟩
    rw [he, mul_zero, rpow_zero, one_smul]
    have h := hf.scale (inv_pos.mpr hu).le
    rwa [smul_smul, inv_mul_cancel₀ hu.ne', one_smul] at h

/-- At the complementary interior points the unweighted evaluation
is exactly the weighted finite test. -/
theorem exponential_identity (hu : 0 < u) (hv : 0 < v) (hs1 : s < 1) (a : ℝ)
    (W : Matrix ι μ ℂ) (V : Matrix κ ν ℂ) (K : Matrix ι κ ℂ) :
    hs ((line s u W (a * width s) 0)ᴴ * K * line s v V ((1-a) * width s) 0) =
      u^a * v^(1-a) * hs (Wᴴ * K * V) := by
  rw [← pair_grams, line, line, complex_row, complex_row, pair_scale,
    factor_width hu hs1, factor_width hv hs1, pair_grams]

/-! ## The one-test specialization on positive Schmidt supports -/

theorem pair_mono {A B : Matrix ι ι ℂ} {P Q : Matrix κ κ ℂ}
    (K : Matrix ι κ ℂ) (ha : A ⪯ B) (hp : P ⪯ Q)
    (hb : B.PosSemidef) (hq : P.PosSemidef) : pair K A P ≤ pair K B Q := by
  refine le_trans (b := pair K B P) ?_ ?_
  · rw [pair_left, pair_left]
    exact trace_product_mono ha (hq.mul_mul_conjTranspose_same K)
  · rw [pair_right, pair_right]
    exact trace_product_mono hp (hb.conjTranspose_mul_mul_same K)

theorem tensor_pair [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ} (K : Matrix ι κ ℂ)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (m : ℕ) :
    pair (tensor K m) (tensor P m) (tensor Q m) = pair K P Q ^ m := by
  have hx : hp.sqrt * hp.sqrtᴴ = P := by
    rw [hp.posSemidef_sqrt.isHermitian.eq, hp.sqrt_mul_self]
  have hy : hq.sqrt * hq.sqrtᴴ = Q := by
    rw [hq.posSemidef_sqrt.isHermitian.eq, hq.sqrt_mul_self]
  have hu := pair_grams (tensor K m) (tensor hp.sqrt m) (tensor hq.sqrt m)
  have hv := pair_grams K hp.sqrt hq.sqrt
  rw [hx, hy] at hv
  rw [tensor_adjoint, tensor_adjoint, tensor_mul, tensor_mul, hx, hy, tensor_mul,
    tensor_mul, tensor_hs, ← hv] at hu
  exact hu

omit [Fintype ι] in
theorem eigen_pos {d : ι → ℝ} (hd : ∀ i, 0 < d i) (m : ℕ) (x : Word ι m) :
    0 < eigen d m x := by
  induction m with
  | zero => exact zero_lt_one
  | succ m ih => exact mul_pos (ih x.1) (hd x.2)

omit [Fintype ι] in
theorem tensor_fraction [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (r : ℝ) (m : ℕ) :
    tensor (rd (fun i => d i ^ r)) m = rd (fun i => eigen d m i ^ r) := by
  have h := tensor_middle r (w := 1) zero_lt_one (fun i => (hd i).le) m
  simpa only [middle, one_rpow, one_pow, one_mul] using h

theorem diagonal_inverse [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (rd d)⁻¹ = rd (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  unfold rd
  rw [diagonal_mul_diagonal]
  have h : (fun i => (((d i)⁻¹:ℝ):ℂ) * (d i:ℂ)) = fun _ : ι => (1:ℂ) := by
    funext i
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hd i).ne', Complex.ofReal_one]
  rw [h, diagonal_one]

theorem diagonal_resolvent [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hr : 0 < r) (hr1 : r < 1) (s t : ℝ) :
    resolvent s r d (rd d) t ⪯ rd (fun i => (d i) ^ (r-1)) := by
  have hden (i : ι) : 0 < d i + middle s (exp t) (d i) + exp t := by
    have h := hd i
    unfold middle
    positivity
  unfold resolvent sumCost
  rw [← rd_const, ← rd_add, ← rd_add, diagonal_inverse hden, ← rd_scale]
  apply rd_mono
  intro i
  rw [mul_comm r t, Real.exp_mul, ← div_eq_mul_inv]
  exact trivial_register hr hr1 (exp_pos t) (hd i) s

/-- For trivial extra registers, a single Schmidt-overlap comparison
implies every sum test on all tensor powers, with no mark hypothesis. -/
theorem sum_of_overlap [DecidableEq ι] [DecidableEq κ] {d : ι → ℝ} {e : κ → ℝ}
    {K : Matrix ι κ ℂ} (ha : 0 < a) (ha1 : a < 1)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (h : pair K (rd (fun i => d i ^ (a-1))) (rd (fun j => e j ^ (-a))) ≤ H) (s : ℝ) :
    SumTests s a H d e (rd d) (rd e) K := by
  intro m _ t z
  have hp := rd_nonneg fun i => rpow_nonneg (hd i).le (a-1)
  have hq := rd_nonneg fun j => rpow_nonneg (he j).le (-a)
  have ht := tensor_pair K hp hq m
  rw [tensor_fraction hd, tensor_fraction he] at ht
  rw [tensor_rd, tensor_rd]
  refine le_trans ?_ (ht.trans_le (pow_le_pow_left₀ (pair_positive K hp hq) h m))
  have hv := diagonal_resolvent (eigen_pos he m) (sub_pos.mpr ha1)
    (sub_lt_self 1 ha) s z
  rw [show (1-a)-1 = -a by ring] at hv
  have hd' := fun i => (eigen_pos hd m i).le
  have he' := fun i => (eigen_pos he m i).le
  exact pair_mono _ (diagonal_resolvent (eigen_pos hd m) ha ha1 s t) hv
    (rd_nonneg fun i => rpow_nonneg (hd' i) _) (resolvent_psd (rd_nonneg he') he' _ _ _)

/-! ## The coherent-mark limit

The weights below retain both ordered mark costs. The two elementary
estimates explain the spacing and the factor (L+1)^2 in (strip-weight).
-/

def rateWeight (s δ x : ℝ) (j : ℕ) := exp (-(s * δ) * j) * x^j

theorem rateWeight_le {x t : ℝ} (hx : 0 ≤ x) (h : x ≤ exp t)
    (s δ : ℝ) (j : ℕ) : rateWeight s δ x j ≤ exp ((t - s * δ) * j) := by
  unfold rateWeight
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h j) (exp_pos _).le).trans_eq ?_
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  ring

theorem rateWeight_nonneg {x : ℝ} (hx : 0 ≤ x) (s δ : ℝ) (j : ℕ) :
    0 ≤ rateWeight s δ x j := mul_nonneg (exp_pos _).le (pow_nonneg hx _)

def markRight (ι : Type) [DecidableEq ι] (s δ x : ℝ) (L : ℕ) :
    Matrix (Marked ι L) (Marked ι L) ℂ :=
  rd fun p => rateWeight s δ x p.2.val

def markLeft [DecidableEq ι] (s δ y : ℝ) (L : ℕ) (d : ι → ℝ) (R : Matrix ι ι ℂ) :
    Matrix (Marked ι L) (Marked ι L) ℂ :=
  ((L:ℝ)+1) • (attach ι s δ L * R * (attach ι s δ L)ᴴ) +
  ((L:ℝ)+1)^2 • rd (fun p => d p.1 * rateWeight s δ y p.2.val)

theorem markRight_bounds [DecidableEq ι] {x : ℝ} (hx : 0 ≤ x)
    (hp : x ≤ exp (s*δ)) (L : ℕ) :
    (markRight ι s δ x L).PosSemidef ∧ markRight ι s δ x L ⪯ 1 := by
  refine ⟨rd_nonneg (fun p => rateWeight_nonneg hx s δ p.2.val), ?_⟩
  have hdiag : rd (fun _ : Marked ι L => (1:ℝ)) = 1 := by rw [rd_const, one_smul]
  rw [← hdiag]
  apply rd_mono
  intro p
  simpa only [sub_self, zero_mul, exp_zero] using rateWeight_le hx hp s δ p.2.val

theorem markLeft_bounds [DecidableEq ι] {d : ι → ℝ} {R : Matrix ι ι ℂ}
    (hR : R.PosSemidef) (hd : ∀ i, 0 ≤ d i) (hy : 0 ≤ y)
    (hq : y ≤ exp (-(1-s)*δ)) (L : ℕ) :
    (markLeft s δ y L d R).PosSemidef ∧
    markLeft s δ y L d R ⪯ ((L:ℝ)+1)^2 • markedCost R d s δ L := by
  have hj := hR.mul_mul_conjTranspose_same (attach ι s δ L)
  constructor
  · unfold markLeft
    apply PosSemidef.add
    · exact psd_scale hj (show 0 ≤ (L:ℝ)+1 by positivity)
    · apply psd_scale _ (sq_nonneg ((L:ℝ)+1))
      apply rd_nonneg
      intro p
      exact mul_nonneg (hd p.1) (rateWeight_nonneg hy s δ p.2.val)
  · rw [markLeft, markedCost, smul_add]
    apply Below.add
    · rw [Below, ← sub_smul]
      exact psd_scale hj (by nlinarith only [Nat.cast_nonneg (α := ℝ) L])
    · apply Below.scale _ (sq_nonneg ((L:ℝ)+1))
      apply rd_mono
      intro p
      apply mul_le_mul_of_nonneg_left _ (hd p.1)
      have h := rateWeight_le hy hq s δ p.2.val
      rwa [show -(1-s)*δ - s*δ = -δ by ring] at h

theorem marked_row [DecidableEq ι] [DecidableEq κ] {x : ℝ} {d : ι → ℝ} {R : Matrix ι ι ℂ}
    (hR : R.PosSemidef) (hd : ∀ i, 0 ≤ d i)
    (hx : 0 ≤ x) (hp : x ≤ exp (s*δ)) (hy : 0 ≤ y) (hq : y ≤ exp (-(1-s)*δ))
    (Z : Matrix (Marked ι L) (Marked κ L) ℂ) :
    0 ≤ pair Z (markLeft s δ y L d R) (markRight κ s δ x L) ∧
    pair Z (markLeft s δ y L d R) (markRight κ s δ x L) ≤
      ((L:ℝ)+1)^2 * cost (markedCost R d s δ L) Z := by
  obtain ⟨hA, hB⟩ := markLeft_bounds hR hd hy hq L
  obtain ⟨hC, hD⟩ := markRight_bounds (ι := κ) hx hp L
  refine ⟨pair_positive _ hA hC, ?_⟩
  rw [pair_right]
  have ht := trace_product_mono hD (hA.conjTranspose_mul_mul_same Z)
  rw [Matrix.one_mul] at ht
  have hu := cost_mono hB Z
  rw [cost_scale] at hu
  exact ht.trans hu

/-- At fixed repetition count and cutoff, the compatible group
experiments have finite row and column Gram matrices. Their limits and
the basic trace bound before taking the number of groups to infinity
are the inputs. x and y are the ratios P/G and R/G. -/
def GroupEstimates [DecidableEq ι] [DecidableEq κ]
    (s δ a x y H : ℝ) (L : ℕ) (d : ι → ℝ) (e : κ → ℝ)
    (R : Matrix ι ι ℂ) (S : Matrix κ κ ℂ) (K : Matrix ι κ ℂ) :=
  ∃ A : ℕ → Matrix (Marked ι L) (Marked ι L) ℂ,
  ∃ B : ℕ → Matrix (Marked κ L) (Marked κ L) ℂ,
    Tendsto A atTop (𝓝 (markLeft s δ y L d R)) ∧
    Tendsto B atTop (𝓝 (markLeft s δ y L e S)) ∧
    ∀ n : ℕ, 0 < n → ∀ Z : Matrix (Marked ι L) (Marked κ L) ℂ,
      ‖trace ((attach ι s δ L * K * (attach κ s δ L)ᴴ)ᴴ * Z)‖ ^ 2 ≤
      H * pair Z (A n) (markRight κ s δ x L) ^ (1-a) *
        pair Zᴴ (B n) (markRight ι s δ x L) ^ a

theorem pair_continuous (X : Matrix ι κ ℂ) (B : Matrix κ κ ℂ) :
    Continuous (fun A => pair X A B) :=
  Complex.continuous_re.comp (((continuous_const.matrix_mul continuous_id).matrix_mul
    continuous_const).matrix_mul continuous_const).matrix_trace

theorem GroupEstimates.marked [DecidableEq ι] [DecidableEq κ] {x : ℝ}
    {d : ι → ℝ} {e : κ → ℝ} {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ} {K : Matrix ι κ ℂ}
    (h : GroupEstimates s δ a x y H L d e R S K)
    (ha : 0 < a) (ha1 : a < 1) (hH : 0 ≤ H)
    (hR : R.PosSemidef) (hS : S.PosSemidef) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hx : 0 ≤ x) (hp : x ≤ exp (s*δ)) (hy : 0 ≤ y) (hq : y ≤ exp (-(1-s)*δ)) :
    MarkedBound s δ a H L d e R S K := by
  obtain ⟨A, B, hA, hB, hw⟩ := h
  intro Z
  have hl := (pair_continuous Z (markRight κ s δ x L)).continuousAt.tendsto.comp hA
  have hr := (pair_continuous Zᴴ (markRight ι s δ x L)).continuousAt.tendsto.comp hB
  have hlim := ((hl.rpow_const (Or.inr (sub_nonneg.mpr ha1.le))).const_mul H).mul
    (hr.rpow_const (Or.inr ha.le))
  have h₀ := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono (fun n hn => hw n hn Z))
  obtain ⟨hx₀,hx₁⟩ := marked_row hR hd hx hp hy hq Z
  obtain ⟨hy₀,hy₁⟩ := marked_row hS he hx hp hy hq Zᴴ
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hx₀ hx₁ (sub_nonneg.mpr ha1.le)) hH) (rpow_le_rpow hy₀ hy₁ ha.le)
    (rpow_nonneg hy₀ _) (mul_nonneg hH (rpow_nonneg (hx₀.trans hx₁) _))
  refine (h₀.trans h₁).trans_eq ?_
  have hu := cost_nonneg (markedCost_psd hR hd s δ L) Z
  have hv := cost_nonneg (markedCost_psd hS he s δ L) Zᴴ
  have hz : 0 < ((L:ℝ)+1)^2 := by positivity
  have hi : (((L:ℝ)+1)^2) ^ (1-a) * (((L:ℝ)+1)^2) ^ a = ((L:ℝ)+1)^2 := by
    rw [← rpow_add hz, sub_add_cancel, rpow_one]
  rw [mul_rpow hz.le hu, mul_rpow hz.le hv]
  conv_rhs => rw [← hi]
  ring

/-- Finite group experiments on all repetitions yield exactly the family
of inequalities needed as input to the three-majorants proof. The scalar
spacing is obtained from the mark itself, including the case R/G = 0. -/
theorem all_marks_of_groups [DecidableEq ι] [DecidableEq κ]
    {d : ι → ℝ} {e : κ → ℝ} {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ} {K : Matrix ι κ ℂ}
    {P Q G : ℝ} (ha : 0 < a) (ha1 : a < 1) (hs0 : 0 < s) (hH : 0 ≤ H)
    (hR : R.PosSemidef) (hS : S.PosSemidef) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hG : 0 < G) (hP : G ≤ P) (hQ : 0 ≤ Q) (mark : P^(1-s) * Q^s < G)
    (experiments : ∀ δ : ℝ, 0 < δ → P / G ≤ exp (s*δ) → Q / G ≤ exp (-(1-s)*δ) →
      ∀ m : ℕ, 0 < m → ∀ L : ℕ, 0 < L →
        GroupEstimates s δ a (P/G) (Q/G) (H^m) L (eigen d m) (eigen e m)
          (tensor R m) (tensor S m) (tensor K m)) :
    ∃ δ : ℝ, 0 < δ ∧ AllMarks s δ a H d e R S K := by
  obtain ⟨δ, hδ, hp, hq⟩ := mark_spacing hs0 hG hP hQ mark
  refine ⟨δ, hδ, ?_⟩
  intro m hm L hL
  exact (experiments δ hδ hp hq m hm L hL).marked ha ha1 (pow_nonneg hH m)
    (tensor_psd hR m) (tensor_psd hS m) (eigen_nonneg hd m) (eigen_nonneg he m)
    (div_nonneg (hG.le.trans hP) hG.le) hp (div_nonneg hQ hG.le) hq

end QubitCapacity.Majorants
