import CQC.TileModel

/-! Exact trial parameters of the two systems with an unbounded
first score. Indices follow the zero-based arrays in matrices.hpp.
The parameter x is the smaller absolute qubit mean. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.MomentBlock

def tailWeight (x z θ β ξ : ℝ) :=
  (θ*traceLimit x + 3/2*β*((1+x)*(1+z))^2 + x^2*ξ)*3/2

def freeCredit (x z h θ β : ℝ) :=
  (2*h/3-θ*traceLimit x-3/2*β*((1+x)*(1+z))^2)/x^2

theorem tail_budget (x z θ β ξ : ℝ) : Budget x z (tailWeight x z θ β ξ) θ β ξ := by
  rw [Budget,tailWeight]
  exact le_of_eq (by ring)

theorem free_budget {x : ℝ} (hx : 0 < x) (z h θ β : ℝ) :
    Budget x z h θ β (freeCredit x z h θ β) := by
  rw [Budget,freeCredit,mul_div_cancel₀ _ (sq_pos_of_pos hx).ne']
  exact le_of_eq (by ring)

def reverseVector (u : Plan) (x z : ℝ) :=
  x⁻¹ • u.trialRow (Layout.flip coord) 1 x z x

def tailCase (p : Params) (x z : ℝ) (m : Atom) : TailPlan :=
  let u := tailTrial p x z
  let w := tailWeight x z m.θ (p 2) (p 1)
  { u := u
    w := w
    β := p 2
    ξ := p 1
    τ := p 3
    A := (x^2)⁻¹ • (u.initialForm (Layout.flip coord) 1 x x -
      (w*(107/500)*x^2) • squareForm (coord 0))
    H := reverseVector u x z
    atom := m }

def firstMoment (p : Params) (m : Atom) : Data ℝ :=
  columns p (p 0) 8 (sym3 (p 20) (p 21) (m.D 1 5/Vertical.c - p 10/3) (p 22) 0 0)

def secondMoment (p : Params) : Data ℝ :=
  columns p (2-p 0) 23 (sym3 (p 35) (p 36) (p 37) (p 38) 0 0)

def firstScores (p : Params) (x z : ℝ) (m : Atom) : Scores :=
  let q := (p 20 + 2*p 8/3)*Vertical.c/2 - m.D 1 2
  let a := q+p 0*z*Vertical.W (x^2) (z^2)
  ⟨x*a,q,p 41,Vertical.c*p 38,0,x^2*p 39,x^2*p 40⟩

def firstTrial (p : Params) (x z : ℝ) (m : Atom) :=
  create (firstMoment p m) x (firstScores p x z m)

def secondTrial (p : Params) (x z : ℝ) :=
  create (secondMoment p) x (reverseScores x z (2-p 0) (p 43) (p 42)
    (Vertical.c*p 38/2) (p 44) (p 45) (p 46))

def firstVector (t : Plan) (x z : ℝ) :=
  (x^2)⁻¹ • (t.trialRow coord x 1 x z - t.h • coord 1)

def freeCase (p : Params) (x z : ℝ) (m : Atom) : FreePlan :=
  let t := firstTrial p x z m
  let u := secondTrial p x z
  { t := t
    u := u
    a := m.D 1 2
    f := p 2
    g := m.D 1 5
    κ := p 4
    β := p 6
    ξ := freeCredit x z (p 0) m.θ (p 6)
    τ := p 7
    pivot := p 3
    A := (x^2)⁻¹ • (t.initialForm coord x 1 z +
      u.initialForm (Layout.flip coord) 1 x x - t.h • squareForm (coord 1))
    L := firstVector t x z - upperRow (m.D 1 2) (p 2) (m.D 1 5)
    H := reverseVector u x z
    atom := m }

theorem unscale {E : Type} [AddCommGroup E] [Module ℝ E] {x : ℝ} (hx : x ≠ 0)
    (v : E) : v = x • (x⁻¹ • v) := by
  rw [smul_smul,mul_inv_cancel₀ hx,one_smul]

theorem unscale_offset {E : Type} [AddCommGroup E] [Module ℝ E]
    {x : ℝ} (hx : x ≠ 0) (v w : E) : v = w+x • (x⁻¹ • (v-w)) := by
  rw [← unscale hx,add_sub_cancel]

theorem reverse_read {x : ℝ} (hx : 0 < x) (u : Plan) (z : ℝ) :
    u.trialRow (Layout.flip coord) 1 x z x = x • reverseVector u x z :=
  unscale hx.ne' _

theorem first_read {x : ℝ} (hx : 0 < x) (p : Params) (z : ℝ) (m : Atom) :
    let t := firstTrial p x z m
    t.trialRow coord x 1 x z = t.h • coord 1 + x^2 • (freeCase p x z m).G := by
  dsimp only [FreePlan.G,freeCase]
  rw [add_sub_cancel]
  exact unscale_offset (sq_pos_of_pos hx).ne' _ _

end CQC.Cover.Boxes.Recorded
