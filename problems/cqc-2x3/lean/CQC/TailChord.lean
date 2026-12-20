import CQC.SpectralTable
import CQC.TailGibbs

/-! Affine majorants of the binary entropy deficit and their use on
the two joint tables. Zero mass columns are allowed. -/

noncomputable section
namespace CQC.Tail
open Finset CQC.Entropy CQC.Hidden CQC.Hidden.Weights
open CQC.Hidden.Spectral

def loss (v : ℝ) := MomentLift.g v / Real.log 2

theorem spread {a b t : ℝ} (ha : a^2 ≤ 1) (hb : b^2 ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    loss ((1-t)*a+t*b) ≤ (1-t)*loss a+t*loss b := by
  have he := single_nonneg (p:=![1-t,t]) (u:=![a,b]) (t:=(1-t)*a+t*b)
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_two])
    (by simp [Fin.sum_univ_two])
    (by intro i; fin_cases i <;> simp [ha,hb])
  simp only [single,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  unfold loss
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,
    div_le_div_iff_of_pos_right log2pos]
  linarith only [he]

theorem chord {a b v m c : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hv : a ≤ |v|) (hv' : |v| ≤ b)
    (left : loss a ≤ m*a+c) (right : loss b ≤ m*b+c) :
    loss v ≤ m*|v|+c := by
  have he : loss |v| = loss v := by rw [loss,loss,g_abs]
  rw [← he]
  rcases (hv.trans hv').eq_or_lt with h|h
  · rw [le_antisymm hv' (h ▸ hv : b ≤ |v|)]
    exact right
  let t := (|v|-a)/(b-a)
  have hb' := sub_pos.mpr h
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hv) hb'.le
  have ht' : t ≤ 1 := (div_le_one hb').mpr (by linarith only [hv'])
  have eq : (1-t)*a+t*b = |v| := by
    unfold t
    field_simp
    ring
  have hs := spread (a:=a) (b:=b) (by nlinarith) (by nlinarith) ht ht'
  rw [eq] at hs
  refine hs.trans ?_
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left right ht,congrArg (fun z => m*z) eq]

variable {J : Type*} [Fintype J] {x y z : ℝ}

def score (p u m c : J → ℝ) := ∑ i, p i*(m i*u i+c i)

theorem table_bound {p u m c : J → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hm : ∑ i, p i = 1) (hx : ∑ i, p i*u i = x)
    (h : ∀ i, loss (u i) ≤ m i*u i+c i) :
    mutualBits (CQC.Hidden.Spectral.binary p u) + loss x ≤ score p u m c := by
  rw [mutualBits,table_information hm hx,single,loss,← add_div,sub_add_cancel]
  rw [sum_div]
  refine sum_le_sum (fun i _ => ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (hp i)

theorem marginal_bits (z x y : ℝ) :
    bits (marginalA z x y) = 1 - loss (Real.sqrt (z^2+x^2+y^2)) := by
  rw [bits,marginalA,binary_entropy,Real.log_one,one_mul,mul_zero,
    sub_zero,sub_div,div_self log2pos.ne']
  rfl

def correction (z x y : ℝ) :=
  loss (Real.sqrt (z^2+x^2+y^2)) - loss z - loss x

def measured (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y) :=
  mutualBits (CQC.Hidden.Spectral.binary Q.p Q.u) + mutualBits (CQC.Hidden.Spectral.binary R.p R.u)

theorem paired_bound (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y)
    {m c n d : J → ℝ} (hQ : ∀ i, loss (Q.u i) ≤ m i*Q.u i+c i)
    (hR : ∀ i, loss (R.u i) ≤ n i*R.u i+d i) :
    measured Q R - bits (marginalA z x y) ≤
      correction z x y - 1 + (score Q.p Q.u m c + score R.p R.u n d) := by
  rw [marginal_bits,correction,measured]
  linarith only [table_bound Q.pos Q.mass Q.first hQ,table_bound R.pos R.mass R.first hR]

end CQC.Tail
