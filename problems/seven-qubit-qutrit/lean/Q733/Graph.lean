import Q733.Bound
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

/-! The exact compression rule for binary graph-basis encoders. -/
namespace Q733.Binary.Graph
noncomputable section

open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

abbrev Edges := List (Site × Site)

def phase : Edges → Ket → Bit
  | [], _ => 0
  | (i,j)::t, x => x i*x j + phase t x

def nbr : Edges → Ket → Ket
  | [], _ => 0
  | (i,j)::t, x => Pi.single i (x j) + Pi.single j (x i) + nbr t x

def shift (g : Edges) (p : Label) : Ket := p.2 + nbr g p.1

lemma zero_shift (g : Edges) : shift g 0 = 0 := by
  have e : nbr g 0 = 0 := by
    induction g with
    | nil => rfl
    | cons ij t ih =>
      rcases ij with ⟨i,j⟩
      simp [nbr,ih]
  exact (zero_add (nbr g 0)).trans e

lemma shift_add (g : Edges) (p q : Label) :
    shift g (p+q) = shift g p + shift g q := by
  have e : nbr g (p.1+q.1) = nbr g p.1 + nbr g q.1 := by
    induction g with
    | nil => simp [nbr]
    | cons ij t ih =>
      rcases ij with ⟨i,j⟩
      funext v
      simp only [nbr,ih, Pi.add_apply,Pi.single_apply]
      split <;> split <;> ring
  simp only [shift,Prod.fst_add,Prod.snd_add,e]
  ac_rfl

lemma polar (g : Edges) (x y : Ket) :
    sign (phase g (x+y)) = sign (phase g x)*sign (phase g y)*char (nbr g y) x := by
  induction g with
  | nil => simp [phase,nbr]
  | cons ij t ih =>
    rcases ij with ⟨i,j⟩
    have h : (x i+y i)*(x j+y j)=x i*x j+y i*y j+(y j*x i+y i*x j) := by ring
    simp only [phase,nbr,Pi.add_apply, h, sign_sum,ih,char_add,char_single]
    ring

lemma sign_sq (x : Bit) : sign x*sign x = 1 := by
  rw [← sign_sum,twice_bit,sign_zero]

lemma sign_star (x : Bit) : star (sign x) = sign x := by
  unfold sign
  split <;> simp

-- Common phase exp(i pi/4) keeps the normalization in Q(i).
def scale : ℂ := (1 + Complex.I)/16

lemma scale_sq : star scale * scale * 128 = 1 := by
  have h : star scale = (1-Complex.I)/16 := by
    simp [scale,Complex.star_def,sub_eq_add_neg]
  rw [h,scale]
  calc
    _ = (1-Complex.I*Complex.I)/2 := by ring
    _ = 1 := by rw [Complex.I_mul_I]; norm_num

variable {k : ℕ}
def frame (g : Edges) (t : Fin k → Ket) : Frame k :=
  Matrix.of fun x i => scale * sign (phase g x) * char (t i) x

lemma action (g : Edges) (t : Fin k → Ket) (p : Label) (i j : Fin k) (y : Ket) :
    star (frame g t (y+p.1) i) * char p.2 y * frame g t y j =
    (star scale * scale * sign (phase g p.1) * char (t i) p.1) *
      char y (shift g p + (t i + t j)) := by
  rw [char_swap y,shift,char_add,char_add,char_add]
  simp only [frame,Matrix.of_apply,StarMul.star_mul,sign_star,char_star,polar,char_add']
  linear_combination
    star scale * scale * sign (phase g p.1) * char (t i) p.1 *
      char (nbr g p.1) y * char p.2 y * char (t i) y * char (t j) y * sign_sq (phase g y)

lemma compress (g : Edges) (t : Fin k → Ket) (p : Label) (i j : Fin k) :
    cut (frame g t) (W p) i j =
      if shift g p + (t i + t j) = 0 then sign (phase g p.1) * char (t i) p.1 else 0 := by
  have h : cut (frame g t) (W p) i j =
      ∑ y, star (frame g t (y+p.1) i) * char p.2 y * frame g t y j := by
    simp only [cut,Matrix.mul_apply,Matrix.conjTranspose_apply,entry,mul_ite,mul_zero,
      Finset.sum_ite_eq',mem_univ,if_true]
  rw [h]
  simp only [action, ← Finset.mul_sum, char_sum]
  split
  · have hs := scale_sq
    linear_combination sign (phase g p.1) * char (t i) p.1 * hs
  · exact mul_zero _

lemma vanish {g : Edges} {t : Fin k → Ket} {p : Label}
    (h : ∀ i j, shift g p ≠ t i+t j) : detected (frame g t) p := by
  refine ⟨0, ?_⟩
  rw [zero_smul]
  ext i j
  rw [compress,if_neg]
  · rfl
  · intro e
    have q := congrArg (fun x => x + (t i+t j)) e
    dsimp only at q
    rw [add_assoc,twice,add_zero,zero_add] at q
    exact h i j q

lemma diagonal {g : Edges} {t : Fin k → Ket} {p : Label}
    (ht : Function.Injective t) (hp : shift g p = 0)
    (hz : ∀ i, char (t i) p.1 = 1) :
    cut (frame g t) (W p) = sign (phase g p.1) • (1 : Square k) := by
  have hh (i j : Fin k) : t i + t j = 0 ↔ i=j := by
    constructor
    · intro h
      apply ht
      simpa only [add_assoc,twice,add_zero,zero_add] using congrArg (fun x => x+t j) h
    · rintro rfl
      exact twice _
  ext i j
  simp only [compress,hp,zero_add,hz,mul_one,hh,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,mul_ite,mul_zero]

theorem isometry (g : Edges) {t : Fin k → Ket} (ht : Function.Injective t) :
    (frame g t)ᴴ * frame g t = 1 := by
  have h0 : phase g 0 = 0 := by
    induction g with
    | nil => rfl
    | cons ij g ih =>
      rcases ij with ⟨i,j⟩
      simp [phase,ih]
  have h := diagonal ht (zero_shift g) (fun i => char_right (t i))
  simpa only [cut,W_zero,Matrix.mul_one,Prod.fst_zero,h0,sign_zero,one_smul] using h

end
end Q733.Binary.Graph
