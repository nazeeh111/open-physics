import CQC.JetBlock
import CQC.AssembleUnrestricted

/-! The unnormalized moment blocks and scalar parameters used in
the three rectangle systems. A common scaling of the three matrix
directions is absorbed into the moment data. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.MomentBlock CQC.Rotation Finset

abbrev Params := ℕ → ℝ

def sym3 (a b c d e f : ℝ) : Sym3 :=
  ![![a,b,c],![b,d,e],![c,e,f]]

def columns (p : Params) (h : ℝ) (offset : ℕ) (odd : Sym3) : Data ℝ where
  h := h
  j := ![p offset,p (offset+1),p (offset+2)]
  l := ![p (offset+3),p (offset+4),p (offset+5)]
  U := sym3 (p (offset+6)) (p (offset+7)) (p (offset+8)) (p (offset+9))
    (p (offset+10)) (p (offset+11))
  V := odd

structure Scores where
  p₁ : ℝ
  p₂ : ℝ
  P₂ : ℝ
  P₃ : ℝ
  P₄ : ℝ
  μ : ℝ
  ν : ℝ

def create (m : Data ℝ) (r : ℝ) (f : Scores) : Plan where
  h := m.h
  p₁ := f.p₁
  p₂ := f.p₂
  P₂ := f.P₂
  P₃ := f.P₃
  P₄ := f.P₄
  μ := f.μ
  ν := f.ν
  j i := r*(m.j i/m.h)
  l i := r*(m.l i/m.h)
  W₀ i j := r^2*(m.U i j/m.h)
  W₁ i j := r^2*(m.V i j/m.h)

theorem q_scale (A : Sym3) (v : Vec3) (r : ℝ) :
    quadratic (fun i j => r^2*A i j) v = quadratic A (fun i => r*v i) := by
  unfold quadratic
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem row_scale (a v : Vec3) (r : ℝ) :
    row (fun i => r*a i) v = row a (fun i => r*v i) := by
  unfold row
  exact sum_congr rfl fun i _ => by ring

theorem scaled_moments {m : Data ℝ} (hm : m.Moments) (r : ℝ) (f : Scores) :
    let t := create m r f
    Price.Moments t.W₀ t.W₁ t.j t.l := by
  intro t s hs v a b
  dsimp only [t,create]
  rw [q_scale (fun i k => m.U i k/m.h),q_scale (fun i k => m.V i k/m.h),
    row_scale (fun i => m.j i/m.h),row_scale (fun i => m.l i/m.h)]
  exact hm s hs (fun i => r*v i) a b

def Disk (t : Plan) (x z : ℝ) :=
  ∀ u y : ℝ, u^2+z^2*y^2 < 1 → 0 ≤ (t.model x z).E u y

theorem valid_plan {m : Data ℝ} {r x z : ℝ} {f : Scores}
    (hp : 0 < m.h) (hm : m.Moments) (hz : m.V 2 2 = 0)
    (hd : Disk (create m r f) x z) : (create m r f).Valid x z := by
  exact ⟨hp,scaled_moments hm r f,by simp only [create,hz,zero_div,mul_zero],hd⟩

def boundedMoment (p : Params) (h : ℝ) (i : ℕ) :=
  columns p h i (sym3 (p (i+12)) (p (i+13)) (p (i+14)) (p (i+15)) (p (i+16)) 0)

def boundedScores (p : Params) (i : ℕ) : Scores :=
  ⟨p (i+17),p (i+18),p (i+21),p (i+22),p (i+23),p (i+19),p (i+20)⟩

def boundedPlan (p : Params) (h : ℝ) (i : ℕ) :=
  create (boundedMoment p h i) 1 (boundedScores p i)

def boundedCase (p : Params) (m : Atom) : Bounded where
  t := boundedPlan p (p 0) 6
  u := boundedPlan p (2-p 0) 30
  a := p 2
  f := p 3
  d := p 4
  e := p 5
  N := m.N
  D := m.D

theorem bounded_valid (p : Params) (m : Atom) (x z : ℝ)
    (ht : (boundedCase p m).t.Valid x z)
    (hu : (boundedCase p m).u.Valid z x)
    (ha : 0 ≤ p 2) (hf : 0 ≤ p 3) (hd : 0 ≤ p 4) (he : 0 ≤ p 5)
    (hb : ((boundedCase p m).system x z).Valid) :
    (boundedCase p m).Valid x z := by
  refine ⟨ht,hu,?_,ha,hf,hd,he,hb⟩
  change p 0+(2-p 0) = 2
  ring

def reverseScores (x z k a m n p q r : ℝ) : Scores :=
  ⟨x*(z*(a+k*Vertical.W (z^2) (x^2))),x*a,x^2*p,x^2*q,x^2*r,m,n⟩

def tailMoment (p : Params) :=
  columns p 1 4 (sym3 (p 16) (p 17) (p 18) 0 0 0)

def tailTrial (p : Params) (x z : ℝ) :=
  create (tailMoment p) x (reverseScores x z 1 (p 20) (p 19) 0 (p 21) (p 22) (p 23))

end CQC.Cover.Boxes.Recorded
