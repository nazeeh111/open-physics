import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
An ordinary-polynomial version of the top row of Ito et al., Eqs. (6)–(8).
A signal of index j increases c by e_j. The represented Laurent row is
a^(-c) (p(a²), q(a²)). No minimality of the counts is assumed.
-/

noncomputable section

namespace MQSP

open MvPolynomial ComplexConjugate
open scoped Classical

abbrev Count (m : ℕ) := Fin m →₀ ℕ
abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℂ
variable {m : ℕ}

def unitPhase (z : ℂ) : Prop := z * conj z = 1

theorem unitPhase.ne_zero {z : ℂ} (h : unitPhase z) : z ≠ 0 := by
  intro e
  simp [unitPhase, e] at h

theorem unitPhase.mul {u v : ℂ} (hu : unitPhase u) (hv : unitPhase v) :
    unitPhase (u*v) := by
  unfold unitPhase at *
  rw [map_mul, mul_mul_mul_comm, hu, hv, one_mul]

theorem unitPhase.bar {u : ℂ} (hu : unitPhase u) : unitPhase (conj u) := by
  unfold unitPhase
  rw [starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]
  exact hu

theorem unitPhase.root {u : ℂ} (hu : unitPhase u) :
    ∃ t, unitPhase t ∧ t*t = u := by
  let t := Complex.exp (Complex.log u / 2)
  have ht : t*t = u := by
    unfold t
    rw [← Complex.exp_add, add_halves, Complex.exp_log hu.ne_zero]
  refine ⟨t, ?_, ht⟩
  have hn : Complex.normSq u = 1 := by
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj, Complex.ofReal_one]
    exact hu
  rw [← ht, map_mul] at hn
  have : Complex.normSq t = 1 := by nlinarith [Complex.normSq_nonneg t]
  unfold unitPhase
  rw [Complex.mul_conj, this, Complex.ofReal_one]

def cc : Poly m →+* Poly m := MvPolynomial.map (starRingEnd ℂ)

@[simp] theorem cc_C (a : ℂ) : cc (C a : Poly m) = C (conj a) :=
  MvPolynomial.map_C _ _

@[simp] theorem cc_X (j : Fin m) : cc (X j : Poly m) = X j :=
  MvPolynomial.map_X _ _

def stepCount (j : Fin m) : Count m := Finsupp.single j 1
def weight (c : Count m) : Poly m := monomial c 1

def evenPart (j : Fin m) : Poly m := C (1/2 : ℂ) * (X j + 1)
def oddPart (j : Fin m) : Poly m := C (1/2 : ℂ) * (X j - 1)

@[simp] theorem cc_even (j : Fin m) : cc (evenPart j) = evenPart j := by
  simp [evenPart, map_ofNat]

@[simp] theorem cc_odd (j : Fin m) : cc (oddPart j) = oddPart j := by
  simp [oddPart, map_ofNat]

theorem signal_det (j : Fin m) :
    evenPart j * evenPart j - oddPart j * oddPart j = X j := by
  have h : (C (1/2 : ℂ) : Poly m) + C (1/2 : ℂ) = 1 := by
    rw [← map_add, add_halves, map_one]
  unfold evenPart oddPart
  calc
    _ = (C (1/2 : ℂ) + C (1/2 : ℂ))^2 * (X j : Poly m) := by ring
    _ = X j := by rw [h, one_pow, one_mul]

def left (j : Fin m) (u : ℂ) (p q : Poly m) :=
  C u * (p * evenPart j + q * oddPart j)

def right (j : Fin m) (u : ℂ) (p q : Poly m) :=
  C (conj u) * (p * oddPart j + q * evenPart j)

/-- Generate a row by appending one signal and its following phase. -/
inductive Built : ℕ → Count m → Poly m → Poly m → Prop
  | start (u : ℂ) (hu : unitPhase u) : Built 0 0 (C u) 0
  | append {n : ℕ} {c : Count m} {p q : Poly m} (h : Built n c p q)
      (j : Fin m) (u : ℂ) (hu : unitPhase u) :
      Built (n+1) (c + stepCount j) (left j u p q) (right j u p q)

theorem step_det (j : Fin m) (u : ℂ) (hu : unitPhase u) (p q : Poly m) :
    left j u p q * cc (left j u p q) - right j u p q * cc (right j u p q) =
      (p * cc p - q * cc q) * X j := by
  simp only [left, right, map_mul, map_add, cc_C, cc_even, cc_odd, starRingEnd_apply, star_star]
  calc
    _ = C (u * conj u) * (p * cc p - q * cc q) *
        (evenPart j * evenPart j - oddPart j * oddPart j) := by
          rw [map_mul, starRingEnd_apply]
          ring
    _ = _ := by rw [show u * conj u = 1 from hu, map_one, one_mul, signal_det]

variable {n : ℕ} {c : Count m} {p q : Poly m}

theorem Built.det (h : Built n c p q) : p * cc p - q * cc q = weight c := by
  induction h with
  | start u hu =>
    rw [cc_C, zero_mul, sub_zero, ← map_mul, show u * conj u = 1 from hu]
    rfl
  | append _ j u hu ih =>
    rw [step_det j u hu, ih]
    unfold weight stepCount X
    rw [monomial_mul, one_mul]

def counts (m : ℕ) : ℕ → Finset (Count m)
  | 0 => {0}
  | n+1 => Finset.univ.biUnion fun j : Fin m =>
      (counts m n).image fun c => c + stepCount j

theorem Built.count_mem (h : Built n c p q) : c ∈ counts m n := by
  induction h with
  | start => simp [counts]
  | append _ j _ _ ih =>
    rw [counts]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨_, ih, rfl⟩⟩

theorem Built.initial (h : Built n c p q) (t : ℂ) (ht : unitPhase t) :
    Built n c (C t * p) (C t * q) := by
  induction h with
  | start u hu =>
    rw [mul_zero, ← map_mul]
    exact Built.start _ (ht.mul hu)
  | append _ j u hu ih =>
    convert ih.append j u hu using 1 <;> simp only [left, right] <;> ring

theorem Built.terminal (h : Built n c p q) (t : ℂ) (ht : unitPhase t) :
    Built n c (C t * p) (C (conj t) * q) := by
  cases h with
  | start u hu =>
    rw [mul_zero, ← map_mul]
    exact Built.start _ (ht.mul hu)
  | append h j u hu =>
    convert h.append j (t*u) (ht.mul hu) using 1 <;>
      simp only [left, right, map_mul, mul_assoc]

/-- Conjugation by a diagonal phase fixes p and moves q around its whole orbit. -/
theorem Built.rotate (h : Built n c p q) (u : ℂ) (hu : unitPhase u) :
    Built n c p (C u * q) := by
  obtain ⟨t, ht, rfl⟩ := hu.root
  have z := (h.initial t ht).terminal (conj t) ht.bar
  rw [← mul_assoc, ← map_mul, mul_comm (conj t), show t * conj t = 1 from ht,
    map_one, one_mul, starRingEnd_apply, starRingEnd_apply, star_star, ← mul_assoc, ← map_mul] at z
  exact z

end MQSP
