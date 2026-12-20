import MQSP.Word

/-!
Top rows in the actual group ring, with the Laurent signal (a ± a⁻¹)/2.
The maps to and from ordinary polynomials do not assume a support bound.
-/

noncomputable section

namespace MQSP

open MvPolynomial ComplexConjugate
open scoped Classical

abbrev Lattice (m : ℕ) := Fin m → ℤ
abbrev Laurent (m : ℕ) := AddMonoidAlgebra ℂ (Lattice m)
variable {m : ℕ}

def expandExp (c e : Count m) : Lattice m := fun j => 2*(e j : ℤ) - c j
def compressExp (c : Count m) (v : Lattice m) : Count m :=
  Finsupp.equivFunOnFinite.symm fun j => (v j + c j).toNat / 2

def render (c : Count m) (p : Poly m) : Laurent m :=
  Finsupp.mapDomain (expandExp c) p

def encode (c : Count m) (p : Laurent m) : Poly m :=
  Finsupp.mapDomain (compressExp c) p

theorem encode_render (c : Count m) (p : Poly m) : encode c (render c p) = p := by
  have h : compressExp c ∘ expandExp c = id := by
    funext e
    ext j
    change (2*(e j : ℤ) - c j + c j).toNat / 2 = e j
    omega
  unfold encode render
  rw [← Finsupp.mapDomain_comp, h, Finsupp.mapDomain_id]

theorem render_add (c : Count m) (p q : Poly m) :
    render c (p+q) = render c p + render c q := Finsupp.mapDomain_add

theorem render_sub (c : Count m) (p q : Poly m) :
    render c (p-q) = render c p - render c q := by
  apply eq_sub_iff_add_eq.mpr
  rw [← render_add, sub_add_cancel]

@[simp] theorem render_zero (c : Count m) : render c 0 = 0 :=
  Finsupp.mapDomain_zero

theorem render_mono (c e : Count m) (a : ℂ) :
    render c (monomial e a) = AddMonoidAlgebra.single (expandExp c e) a :=
  Finsupp.mapDomain_single

theorem render_mul (b c : Count m) (p q : Poly m) :
    render (b+c) (p*q) = render b p * render c q := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [add_mul, render_add, hp, hr, render_add, add_mul]
  | monomial e a =>
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr => rw [mul_add, render_add, hq, hr, render_add, mul_add]
    | monomial f d =>
      have h : expandExp (b+c) (e+f) = expandExp b e + expandExp c f := by
        funext j
        simp only [expandExp, Finsupp.add_apply, Nat.cast_add, Pi.add_apply]
        ring
      rw [monomial_mul, render_mono, render_mono, render_mono,
        AddMonoidAlgebra.single_mul_single, h]

def scalar (a : ℂ) : Laurent m := AddMonoidAlgebra.single 0 a

theorem render_C (a : ℂ) : render 0 (C a : Poly m) = scalar a := by
  have h : expandExp (0 : Count m) 0 = 0 := by
    funext i
    simp [expandExp]
  change render 0 (monomial (0 : Count m) a) = _
  rw [render_mono, h]
  rfl

theorem render_scale (c : Count m) (a : ℂ) (p : Poly m) :
    render c (C a * p) = scalar a * render c p := by
  have h := render_mul 0 c (C a) p
  rwa [zero_add, render_C] at h

def axis (j : Fin m) : Lattice m := fun i => if j = i then 1 else 0
def pos (j : Fin m) : Laurent m := AddMonoidAlgebra.single (axis j) 1
def neg (j : Fin m) : Laurent m := AddMonoidAlgebra.single (-axis j) 1
def diag (j : Fin m) := scalar (1/2) * (pos j + neg j)
def off (j : Fin m) := scalar (1/2) * (pos j - neg j)

theorem render_X (j : Fin m) : render (stepCount j) (X j) = pos j := by
  have h : expandExp (stepCount j) (stepCount j) = axis j := by
    funext i
    by_cases he : j = i <;> simp [expandExp, stepCount, axis, Finsupp.single_apply, he]
  change render (stepCount j) (monomial (stepCount j) 1) = _
  rw [render_mono, h]
  rfl

theorem render_one (j : Fin m) : render (stepCount j) 1 = neg j := by
  have h : expandExp (stepCount j) 0 = -axis j := by
    funext i
    by_cases he : j = i <;> simp [expandExp, stepCount, axis, Finsupp.single_apply, he]
  change render (stepCount j) (monomial 0 1) = _
  rw [render_mono, h]
  rfl

theorem render_even (j : Fin m) : render (stepCount j) (evenPart j) = diag j := by
  rw [evenPart, render_scale, render_add, render_X, render_one]
  rfl

theorem render_odd (j : Fin m) : render (stepCount j) (oddPart j) = off j := by
  rw [oddPart, render_scale, render_sub, render_X, render_one]
  rfl

def lstep (j : Fin m) (u : ℂ) (P Q : Laurent m) :=
  scalar u * (P * diag j + Q * off j)

def rstep (j : Fin m) (u : ℂ) (P Q : Laurent m) :=
  scalar (conj u) * (P * off j + Q * diag j)

theorem render_left (c : Count m) (p q : Poly m) (j : Fin m) (u : ℂ) :
    render (c+stepCount j) (left j u p q) = lstep j u (render c p) (render c q) := by
  rw [left, render_scale, render_add, render_mul, render_mul, render_even, render_odd]
  rfl

theorem render_right (c : Count m) (p q : Poly m) (j : Fin m) (u : ℂ) :
    render (c+stepCount j) (right j u p q) = rstep j u (render c p) (render c q) := by
  rw [right, render_scale, render_add, render_mul, render_mul, render_even, render_odd]
  rfl

/-- The first row of D(u₀) ∏ A(aⱼ)D(u). -/
inductive Word : ℕ → Laurent m → Laurent m → Prop
  | start (u : ℂ) (hu : unitPhase u) : Word 0 (scalar u) 0
  | append {n : ℕ} {P Q : Laurent m} (h : Word n P Q)
      (j : Fin m) (u : ℂ) (hu : unitPhase u) :
      Word (n+1) (lstep j u P Q) (rstep j u P Q)

variable {n : ℕ} {c : Count m} {p q : Poly m} {P Q : Laurent m}

theorem Built.word (h : Built n c p q) : Word n (render c p) (render c q) := by
  induction h with
  | start u hu =>
    rw [render_C, render_zero]
    exact Word.start u hu
  | append _ j u hu ih =>
    rw [render_left, render_right]
    exact ih.append j u hu

theorem Word.lift (h : Word n P Q) :
    ∃ (c : Count m) (p q : Poly m), Built n c p q ∧ render c p = P ∧ render c q = Q := by
  induction h with
  | start u hu => exact ⟨0, C u, 0, Built.start _ hu, render_C u, render_zero _⟩
  | append _ j u hu ih =>
    obtain ⟨c, p, q, hp, rfl, rfl⟩ := ih
    exact ⟨_, _, _, hp.append j u hu, render_left c p q j u, render_right c p q j u⟩

theorem Word.rotate (h : Word n P Q) (u : ℂ) (hu : unitPhase u) :
    Word n P (scalar u * Q) := by
  obtain ⟨c, p, q, b, rfl, rfl⟩ := h.lift
  rw [← render_scale]
  exact (b.rotate u hu).word

end MQSP
