import CQC.AssembleCertificate

/-! A sparse row in a coefficient matrix must vanish in both
orientations. These rules keep exact zero information separate
from the interval checks on retained rows. -/
noncomputable section
namespace CQC.Cover.Boxes

def Silent (A : Coeff) (i : Fin 7) : Prop := ∀ j, A i j = 0 ∧ A j i = 0

namespace Silent

variable {A B : Coeff} {i : Fin 7} {v w : Row}

theorem add (h : Silent A i) (g : Silent B i) : Silent (A+B) i := by
  intro j
  simp only [Pi.add_apply,(h j).1,(h j).2,(g j).1,(g j).2,add_zero,and_self]

theorem sub (h : Silent A i) (g : Silent B i) : Silent (A-B) i := by
  intro j
  simp only [Pi.sub_apply,(h j).1,(h j).2,(g j).1,(g j).2,sub_zero,and_self]

theorem smul (a : ℝ) (h : Silent A i) : Silent (a • A) i := by
  intro j
  simp only [Pi.smul_apply,(h j).1,(h j).2,smul_zero,and_self]

theorem nil (i : Fin 7) : Silent 0 i := fun _ => ⟨rfl,rfl⟩

theorem sum {ι : Type} [Fintype ι] {f : ι → Coeff}
    (h : ∀ a, Silent (f a) i) : Silent (∑ a, f a) i := by
  intro j
  simp only [Finset.sum_apply]
  exact ⟨Finset.sum_eq_zero fun a _ => (h a j).1, Finset.sum_eq_zero fun a _ => (h a j).2⟩

theorem sq (h : v i = 0) : Silent (squareForm v) i := by
  intro j
  simp only [squareForm,dyad,h,zero_mul,mul_zero,and_self]

theorem cross (h : v i = 0) (g : w i = 0) : Silent (crossForm v w) i := by
  intro j
  simp only [crossForm,dyad,Pi.add_apply,Pi.smul_apply,h,g,zero_mul,mul_zero,add_zero,smul_zero,and_self]

theorem scaled (h : Silent A i) (a b : ℝ) : Silent (rescale A a b) i := by
  intro j
  simp only [rescale,(h j).1,(h j).2,zero_mul,and_self]

theorem weighted (h : Silent A i) (a b d : ℝ) : Silent (weights A a b d) i := by
  intro j
  simp [weights,slice,(h j).1,(h j).2]

theorem combineN {ι : Type} [Fintype ι] (v : ι → Atom) (w : ι → ℝ)
    (h : ∀ k, Silent (v k).N i) : Silent (Atom.combine v w).N i := by
  intro j
  exact ⟨Finset.sum_eq_zero fun k _ => by rw [(h k j).1,mul_zero],
    Finset.sum_eq_zero fun k _ => by rw [(h k j).2,mul_zero]⟩

theorem band {L : Layout} (z : ℝ) (h : L 0 i = 0) (k : L 2 i = 0) :
    Silent (Layout.bandCost L z) i :=
  ((smul _ (sq h)).sub (smul _ (cross h k))).sub (sq k)

theorem spent {L : Layout} (x z : ℝ) (h : L 0 i = 0) (k : L 4 i = 0) :
    Silent (Layout.spentForm L x z) i :=
  (sq k).add (smul _ (sq h))

theorem reserve (h : coord 0 i = 0) (k : coord 1 i = 0) :
    Silent reserveForm i := (sq h).add (sq k)

end Silent

namespace Layout

structure Absent (L : Layout) (i : Fin 7) : Prop where
  first : L 0 i = 0
  second : L 1 i = 0
  mixed : L 4 i = 0

variable {L : Layout} {i : Fin 7}

theorem Absent.flip (h : Absent L i) : Absent (Layout.flip L) i :=
  ⟨h.second,h.first,h.mixed⟩

theorem Absent.pick (h : Absent L i) (j : Fin 3) : L (Layout.pick j) i = 0 := by
  fin_cases j
  · exact h.first
  · exact h.second
  exact h.mixed

theorem Absent.row (h : Absent L i) (j : Vec3) : liftRow L j i = 0 := by
  rw [liftRow,Finset.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by simp [h.pick k]

theorem Absent.lift (h : Absent L i) (W : Sym3) : Silent (liftForm L W) i :=
  Silent.sum fun k => Silent.sum fun j => Silent.smul _ (Silent.cross (h.pick k) (h.pick j))

theorem Absent.odd (h : Absent L i) (W : Sym3) (j : Vec3) (a : ℝ) :
    Silent (oddForm L W j a) i :=
  (h.lift W).add (Silent.smul _ (Silent.cross h.first (h.row j)))

theorem Absent.scale (h : Absent L i) (a b : ℝ) : Absent (Layout.scale L a b) i :=
  ⟨by simp [Layout.scale,h.first],by simp [Layout.scale,h.second],
   by simp [Layout.scale,h.mixed]⟩

theorem Absent.expense (h : Absent L i) (h₃ : L 3 i = 0) (z β ξ τ : ℝ) :
    Silent (expenseForm L z β ξ τ) i :=
  ((Silent.smul _ (Silent.sq h.second)).sub (Silent.smul _ (Silent.sq h.mixed))).sub
    (Silent.smul _ (Silent.band (L := Layout.flip L) z h.second h₃))

theorem Absent.refund (h : Absent L i) (h₆ : L 6 i = 0) (z β ξ : ℝ) :
    Silent (refundForm L z β ξ) i :=
  (Silent.smul _ (Silent.sq (by simp [h.mixed,h₆]))).sub (Silent.smul _ (Silent.sq h.second))

end Layout
end CQC.Cover.Boxes
