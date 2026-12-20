import CQC.TailProfile
import CQC.TailChord

/-! From a scored pair of binary tables to the entropy estimate. The
Hamiltonian is given by its spectral resolution. The scalar comparison,
choice of chords and spectral bounds are inputs. -/

noncomputable section
namespace CQC.Tail
open Finset CQC.Entropy CQC.Hidden CQC.Hidden.Spectral
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {J : Type*} [Fintype J]

def entry (m c : J → ℝ) (i : J × Fin 2) :=
  c i.1 + (if i.2 = 0 then m i.1 else -(m i.1))

theorem sum_entry (p u m c : J → ℝ) :
    ∑ i, massPair p u i * entry m c i = score p u m c := by
  rw [Fintype.sum_prod_type,score]
  apply sum_congr rfl
  intro i _
  simp [massPair,CQC.Hidden.Spectral.binary,pair,entry,Fin.sum_univ_two]
  ring

def expect (W : OrthonormalBasis J ℂ E) (v : J → ℝ) (f : E) :=
  ∑ i, v i * ‖⟪W i,f⟫_ℂ‖^2

theorem weighted (W : OrthonormalBasis J ℂ E) (U : OrthonormalBasis (Fin 6) ℂ E)
    (p : Fin 6 → ℝ) (v : J → ℝ) :
    ∑ k, p k * expect W v (U k) = ∑ i, born W U p i * v i := by
  simp only [expect,born,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {x y z : ℝ}
variable {p : Fin 6 → ℝ} {U : OrthonormalBasis (Fin 6) ℂ E}
variable {Q : ClosedLaw J z x y} {R : ClosedLaw J x z y}

structure Model (U : OrthonormalBasis (Fin 6) ℂ E) (p : Fin 6 → ℝ)
    (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y) where
  q : OrthonormalBasis (J × Fin 2) ℂ E
  r : OrthonormalBasis (J × Fin 2) ℂ E
  q_table : born q U p = massPair Q.p Q.u
  r_table : born r U p = massPair R.p R.u
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  sorted : Antitone p

structure Certificate (M : Model U p Q R) where
  m : J → ℝ
  c : J → ℝ
  n : J → ℝ
  d : J → ℝ
  q_bound : ∀ i, loss (Q.u i) ≤ m i*Q.u i + c i
  r_bound : ∀ i, loss (R.u i) ≤ n i*R.u i + d i
  V : OrthonormalBasis (Fin 6) ℂ E
  t : Fin 6 → ℝ
  tilt : E → ℝ
  field : ∀ f, expect V t f =
    expect M.q (entry m c) f + expect M.r (entry n d) f + tilt f
  sorted : Antitone t
  A : ℝ
  ends : Endpoints (pressure first t) (pressure firstᶜ t) A
  box : correction z x y + A - (∑ i, p i * tilt (U i)) < 237/100

theorem field_mean {M : Model U p Q R} (W : Certificate M) :
    ∑ j, born W.V U p j * W.t j =
      score Q.p Q.u W.m W.c + score R.p R.u W.n W.d + ∑ i, p i * W.tilt (U i) := by
  rw [← weighted]
  simp only [W.field,mul_add,sum_add_distrib]
  rw [weighted,weighted,M.q_table,M.r_table,sum_entry,sum_entry]

theorem model_profile (M : Model U p Q R) (W : Certificate M)
    (he : mass p ≤ 7/100) :
    bits p + measured Q R - bits (marginalA z x y) <
      137/100 + Tail.binary (mass p) - charge (mass p) := by
  apply spectral_profile U W.V (d:=correction z x y-1-∑ i, p i * W.tilt (U i))
    M.pos M.total M.sorted W.sorted he W.ends
  · rw [field_mean W]
    linarith only [paired_bound Q R W.q_bound W.r_bound]
  · linarith only [W.box]

theorem tail_gap (M : Model U p Q R) (W : Certificate M)
    (he : mass p ≤ 7/100) (tau : Fin 3 → ℝ) :
    bits tau - (137/100 + Tail.binary (mass p) - charge (mass p)) <
      bits (marginalA z x y) + bits tau - bits p - measured Q R := by
  linarith only [model_profile M W he]

end CQC.Tail
