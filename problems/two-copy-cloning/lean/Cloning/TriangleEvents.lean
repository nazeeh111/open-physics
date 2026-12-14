import Cloning.Triangle

/-! # Single-test relations at each endpoint -/

namespace Cloning.Game.Triangle
open Matrix
noncomputable section

lemma reverse_wire : wire 1 * wire 0 * wire 1 = (1/4 : ℝ) • wire 1 := by
  let e := changeSite 1
  have h : (wire 0).submatrix e e = wire 1 := by
    ext ⟨⟨r,a⟩,b⟩ ⟨⟨s,c⟩,d⟩
    simp [wire,test,e,changeSite,side]
  have k : (wire 1).submatrix e e = wire 0 := by
    ext ⟨⟨r,a⟩,b⟩ ⟨⟨s,c⟩,d⟩
    simp [wire,test,e,changeSite,side]
  have g := congrArg (fun L : Mat Site => L.submatrix e e) wire_product
  change (wire 0 * wire 1 * wire 0).submatrix e e = _ at g
  rw [← submatrix_mul_equiv _ _ _ e,← submatrix_mul_equiv _ _ _ e,h,k] at g
  rw [g,← h]
  rfl

lemma alternate_wire (b c : Game.Q) (h : b ≠ c) :
    wire b * wire c * wire b = (1/4 : ℝ) • wire b := by
  have casesQ : ∀ x : Game.Q, x = 0 ∨ x = 1 := by decide
  rcases casesQ b with rfl|rfl <;> rcases casesQ c with rfl|rfl
  · exact (h rfl).elim
  · exact wire_product
  · exact reverse_wire
  · exact (h rfl).elim

variable {n m : ℕ}
variable {A : X → Mat (Player n)} {B : X → Mat (Player m)}

def part (A : X → Mat (Player n)) (B : X → Mat (Player m))
    (x : X) (b : Game.Q) (i : Bool) : Mat (World n m) :=
  pullback (both (A x) (B x)) (portion b i (!i))

lemma part_proj (ha : ∀ x, reversible (A x)) (hb : ∀ x, reversible (B x))
    (x : X) (b : Game.Q) (i : Bool) : projection (part A B x b i) :=
  pull_proj (joint_unitary (ha x) (hb x)) (portion_proj _ _ _)

lemma contains (ha : ∀ x, reversible (A x)) (hb : ∀ x, reversible (B x))
    (x : X) (b : Game.Q) (i : Bool) (h : (if i then x.1 else x.2) = b) :
    event A B x * part A B x b i = event A B x := by
  rw [event,part,pull_mul (joint_unitary (ha x) (hb x))]
  rw [absorb (u:=i) (v:= !i) (x:=x) (b:=b)
    (by cases i <;> simp_all) (by cases i <;> simp_all)]

lemma together (ha : ∀ x, reversible (A x)) (hb : ∀ x, reversible (B x))
    (x y : X) (b c : Game.Q) (h : b ≠ c) (i j : Bool) :
    ∃ W : Mat (World n m), reversible W ∧
      part A B x b i = pullback W (portion b i (!i)) ∧
      part A B y c j = pullback W (portion c j (!j)) := by
  have casesQ : ∀ x : Game.Q, x = 0 ∨ x = 1 := by decide
  rcases casesQ b with rfl|rfl <;> rcases casesQ c with rfl|rfl
  · exact (h rfl).elim
  · refine ⟨both (A x) (B y),joint_unitary (ha x) (hb y),?_,?_⟩
    · exact (disregard_b (hb x) _ _).trans (disregard_b (hb y) _ _).symm
    · exact (disregard_a (ha y) _ _).trans (disregard_a (ha x) _ _).symm
  · refine ⟨both (A y) (B x),joint_unitary (ha y) (hb x),?_,?_⟩
    · exact (disregard_a (ha x) _ _).trans (disregard_a (ha y) _ _).symm
    · exact (disregard_b (hb y) _ _).trans (disregard_b (hb x) _ _).symm
  · exact (h rfl).elim

lemma compress (ha : ∀ x, reversible (A x)) (hb : ∀ x, reversible (B x))
    (x y : X) (b c : Game.Q) (h : b ≠ c) (i : Bool) :
    part A B x b i * part A B y c i * part A B x b i =
      (1/4 : ℝ) • part A B x b i := by
  obtain ⟨W,hw,f,g⟩ := together ha hb x y b c h i i
  rw [f,g,pull_mul hw,pull_mul hw]
  have k : (portion b i (!i) * portion c i (!i) * portion b i (!i) : Mat (World n m)) =
      (1/4 : ℝ) • portion b i (!i) := by
    cases i <;> simp only [portion,takeSite,Bool.not_true,Bool.not_false,
      if_true,Bool.false_eq_true,if_false,place_mul,Matrix.one_mul,alternate_wire b c h,
      place_smul_left,place_smul_right]
  rw [k,pullback,pullback,Matrix.mul_smul,Matrix.smul_mul]

lemma separate (ha : ∀ x, reversible (A x)) (hb : ∀ x, reversible (B x))
    (x y : X) (b c : Game.Q) (h : b ≠ c) (i : Bool) :
    part A B x b i * part A B y c (!i) = part A B y c (!i) * part A B x b i := by
  obtain ⟨W,hw,f,g⟩ := together ha hb x y b c h i (!i)
  rw [f,g,pull_mul hw,pull_mul hw]
  cases i <;> simp [portion,takeSite,place_mul]

section Matrices
variable {I : Type*} [Fintype I]
variable {E L P Q : Mat I}

private lemma cover (hL : projection L) (hE : projection E)
    (el : E * L = E) (lpl : L * P * L = (1/4 : ℝ) • L) :
    E * P * E = (1/4 : ℝ) • E := by
  have lE : L * E = E := by
    simpa only [conjTranspose_mul,hL.1,hE.1] using congrArg Matrix.conjTranspose el
  calc
    _ = E * (L * P * L) * E := by
      rw [← Matrix.mul_assoc E, ← Matrix.mul_assoc E,el, Matrix.mul_assoc _ L, lE]
    _ = _ := by rw [lpl,Matrix.mul_smul,Matrix.smul_mul,el,hE.2]

private lemma triple (hL : projection L) (hE : projection E) (hQ : projection Q)
    (el : E * L = E) (lpl : L * P * L = (1/4 : ℝ) • L)
    (lq : L * Q = Q * L) (eqe : E * Q * E = (1/4 : ℝ) • E) :
    E * P * Q * E = (1/16 : ℝ) • E ∧
    E * Q * P * Q * E = (1/16 : ℝ) • E := by
  have lE : L * E = E := by
    simpa only [conjTranspose_mul,hL.1,hE.1] using congrArg Matrix.conjTranspose el
  have hl : L * Q * E = Q * E := by rw [lq,Matrix.mul_assoc,lE]
  have hr : E * Q * L = E * Q := by rw [Matrix.mul_assoc,← lq,← Matrix.mul_assoc,el]
  constructor
  · calc
      _ = E * (L * P * L) * Q * E := by
        rw [← Matrix.mul_assoc E,← Matrix.mul_assoc E,el,Matrix.mul_assoc _ L,
          Matrix.mul_assoc _ (L*Q),hl,← Matrix.mul_assoc]
      _ = _ := by
        rw [lpl,Matrix.mul_smul,el,Matrix.smul_mul,Matrix.smul_mul,eqe,smul_smul]
        norm_num
  · calc
      _ = E * Q * (L * P * L) * Q * E := by
        rw [← Matrix.mul_assoc (E*Q),← Matrix.mul_assoc (E*Q),hr,Matrix.mul_assoc _ L,
          Matrix.mul_assoc _ (L*Q),hl,← Matrix.mul_assoc]
      _ = _ := by
        rw [lpl,Matrix.mul_smul,hr,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc E Q Q,
          hQ.2,eqe,smul_smul]
        norm_num
end Matrices

/-- The endpoint player b receives both wires. The other player c
receives the first wire in one mixed challenge and the second in the other. -/
theorem endpoint (ha : ∀ x, reversible (A x)) (hb : ∀ x, reversible (B x))
    (b c : Game.Q) (h : b ≠ c) :
    Data (event A B (b,b)) (event A B (c,b)) (event A B (b,c))
      (part A B (c,b) c true) (part A B (b,c) c false) := by
  have p := part_proj ha hb
  have f := event_projection ha hb
  have c₁ := contains ha hb (b,b) b true rfl
  have c₂ := contains ha hb (b,b) b false rfl
  have d₁ := compress ha hb (b,b) (c,b) b c h true
  have d₂ := compress ha hb (b,b) (b,c) b c h false
  have e₁ := cover (p _ _ _) (f _) c₁ d₁
  have e₂ := cover (p _ _ _) (f _) c₂ d₂
  have u := triple (p _ _ _) (f _) (p _ _ _) c₁ d₁
    (separate ha hb (b,b) (b,c) b c h true) e₂
  have v := triple (p _ _ _) (f _) (p _ _ _) c₂ d₂
    (separate ha hb (b,b) (c,b) b c h false) e₁
  refine ⟨f _,f _,f _,p _ _ _,p _ _ _,contains ha hb _ _ _ rfl,
    contains ha hb _ _ _ rfl,?_,?_,e₁,e₂,u.1,u.2,v.2⟩
  · exact cover (p _ _ _) (f _) (contains ha hb (b,c) b true rfl)
      (compress ha hb (b,c) (c,b) b c h true)
  · exact cover (p _ _ _) (f _) (contains ha hb (c,b) b false rfl)
      (compress ha hb (c,b) (b,c) b c h false)

end
end Cloning.Game.Triangle
