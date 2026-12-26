import CQC.ScaleTransfer
import CQC.BoxBudget

/-! Finite combinations of comparisons, including the exchange
of the two measured score operators in a bounded comparison. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing
open scoped Matrix ComplexOrder

structure Atom where
  N : Coeff
  D : Coeff
  θ : ℝ

namespace Atom

def value (A : Atom) (C U V : Mat B) := augmented C U V A.N A.D A.θ

def combine {ι : Type} [Fintype ι] (atoms : ι → Atom) (w : ι → ℝ) : Atom where
  N i j := ∑ k, w k*(atoms k).N i j
  D i j := ∑ k, w k*(atoms k).D i j
  θ := ∑ k, w k*(atoms k).θ

theorem sum_pair {ι : Type} [Fintype ι] (F : Mat B → Mat B → ℝ) (Z : Fin 7 → Mat B)
    (A : ι → Coeff) (w : ι → ℝ) :
    Price.pairSum F Z (fun i j => ∑ k, w k * A k i j) =
      ∑ k, w k * Price.pairSum F Z (A k) := by
  simp only [Price.pairSum,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (f := fun k i => ∑ j, w k * (A k i j * F (Z i) (Z j)))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem total {ι : Type} [Fintype ι] (atoms : ι → Atom) (w : ι → ℝ) (C U V : Mat B) :
    (combine atoms w).value C U V = ∑ k, w k * (atoms k).value C U V := by
  simp only [value,combine,augmented,core,Price.arithmetic,Price.priced]
  rw [sum_pair _ _ (fun k => (atoms k).N) w, sum_pair _ _ (fun k => (atoms k).D) w]
  simp only [sum_mul,mul_sub,mul_add,mul_assoc,sum_sub_distrib,sum_add_distrib]

theorem nonnegative {ι : Type} [Fintype ι] (atoms : ι → Atom) (w : ι → ℝ)
    {C U V : Mat B} (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ (atoms i).value C U V) :
    0 ≤ (combine atoms w).value C U V := by
  rw [total]
  exact sum_nonneg (fun i _ => mul_nonneg (hw i) (ha i))

theorem certificate {ι : Type} [Fintype ι] (atoms : ι → Atom) (w : ι → ℝ)
    {C U V : Mat B} (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ (atoms i).value C U V)
    {r : ℕ} (b : Certificate r) (hn : b.N = (combine atoms w).N)
    (hd : b.D = (combine atoms w).D) :
    b.test C (features U V) (skewTerm C U V (combine atoms w).θ) := by
  rw [Certificate.test,hn,hd]
  exact nonnegative atoms w hw ha

end Atom

def oriented (N D : Coeff) (a b : ℝ) (forward : Bool) : Atom where
  N := if forward then rescale N a b else transposeScores (rescale N a b)
  D := if forward then rescale D a b else transposeScores (rescale D a b)
  θ := 0

theorem orientation {C : Mat B} {X Y : Readout} {x z : ℝ}
    (h : Legal C X Y x z) (hx : 0 ≤ x) (hx' : x < 1) (hz : 0 ≤ z) (hz' : z < 1)
    {N D : Coeff} {d f e : ℝ} (p : Pivot d e) (q : Pivot f e)
    (ha : Comparison N D 0 (Band d e) (Band f e)) (forward : Bool) :
    let a := p.factor (if forward then x else z)
    let b := q.factor (if forward then z else x)
    0 ≤ (oriented N D a b forward).value C X.op Y.op := by
  cases forward
  · have ht := bounded_transfer h.swap hz hz' hx hx' p q ha
    rw [exchange_core] at ht
    simpa only [oriented,Atom.value,augmented,Bool.false_eq_true,if_false,zero_mul,add_zero]
      using ht
  simpa only [oriented,Atom.value,augmented,if_true,zero_mul,add_zero] using
    bounded_transfer h hx hx' hz hz' p q ha

end CQC.Cover.Boxes
