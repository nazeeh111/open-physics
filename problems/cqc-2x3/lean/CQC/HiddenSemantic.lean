import CQC.HiddenCertData
import CQC.HiddenRoot

/-! Interpretation of the exact integer operations in the reals. -/

noncomputable section
namespace CQC.Hidden.Cert

def val (a : F) : ℝ := ((a.p : ℝ)-a.m)/(a.d : ℝ)

theorem pos (a : F) : 0 < (a.d : ℝ) := by exact_mod_cast a.pos

theorem nval (n : Nat) : val (OfNat.ofNat n : F) = (n : ℝ) := by
  change ((n : ℝ)-(0:ℕ))/(1:ℕ) = _
  simp

theorem fr_val (i n : Nat) : val (fr i n) = (i : ℝ)/(n+1 : ℝ) := by simp [val,fr]

theorem add_val (a b : F) : val (a+b) = val a + val b := by
  have ha := pos a
  have hb := pos b
  change val ⟨a.p*b.d+b.p*a.d,a.m*b.d+b.m*a.d,a.d*b.d,Nat.mul_pos a.pos b.pos⟩ = _
  unfold val
  push_cast
  field_simp
  ring

theorem sub_val (a b : F) : val (a-b) = val a - val b := by
  have ha := pos a
  have hb := pos b
  change val ⟨a.p*b.d+b.m*a.d,a.m*b.d+b.p*a.d,a.d*b.d,Nat.mul_pos a.pos b.pos⟩ = _
  unfold val
  push_cast
  field_simp
  ring

theorem mul_val (a b : F) : val (a*b) = val a * val b := by
  change val ⟨a.p*b.p+a.m*b.m,a.m*b.p+a.p*b.m,a.d*b.d,Nat.mul_pos a.pos b.pos⟩ = _
  unfold val
  push_cast
  rw [div_mul_div_comm]
  ring

theorem inv_val (a : F) : val (inverse a) = (val a)⁻¹ := by
  unfold inverse
  split
  · rename_i h
    simp only [val,Nat.cast_sub h.le,Nat.cast_zero,sub_zero,inv_div]
  split
  · rename_i h
    simp only [val,Nat.cast_sub h.le,Nat.cast_zero,zero_sub,inv_div]
    rw [neg_div,← div_neg,neg_sub]
  · rename_i h h'
    have he : a.p = a.m := by omega
    rw [nval]
    simp [val,he]

theorem div_val (a b : F) : val (a/b) = val a / val b := by
  change val (a*inverse b) = _
  rw [mul_val,inv_val,div_eq_mul_inv]

theorem sq_val (a : F) : val (sq a) = (val a)^2 := by rw [sq,mul_val,pow_two]

theorem ble_val (a b : F) : ble a b = true ↔ val a ≤ val b := by
  rw [ble,Nat.ble_eq,val,val,div_le_div_iff₀ (pos a) (pos b)]
  have he : a.p*b.d+b.m*a.d ≤ b.p*a.d+a.m*b.d ↔
      (a.p:ℝ)*b.d+b.m*a.d ≤ (b.p:ℝ)*a.d+a.m*b.d := by norm_cast
  rw [he]
  constructor <;> intro h <;> linarith only [h]

theorem low_val (a b : F) : val (low a b) = min (val a) (val b) := by
  unfold low
  simp only [ble_val]
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

theorem high_val (a b : F) : val (high a b) = max (val a) (val b) := by
  unfold high
  simp only [ble_val]
  split
  · exact (max_eq_right ‹_›).symm
  · exact (max_eq_left (le_of_not_ge ‹_›)).symm

theorem pol_val (a b c d e y : F) :
    val (pol a b c d e y) = Hidden.pol (val a) (val b) (val c) (val d) (val e) (val y) := by
  simp only [pol,Hidden.pol,add_val,mul_val,sq_val]
  ring

theorem fl_val (s : F) : val (fl s) = fL (val s) := by
  simp only [fl,fL,pl,ql,div_val,pol_val,sub_val]
  rw [nval 1,nval 114064,nval 1202984,nval 1922874,nval 572519,nval 16384,nval 40320,nval 725760,nval 1905120,nval 1058400,nval 99225]
  norm_num

theorem fu_val (s : F) : val (fu s) = fU (val s) := by
  simp only [fu,fU,pu,qu,div_val,pol_val,sub_val]
  rw [nval 1,nval 560,nval 42472,nval 125634,nval 54511,nval 2048,nval 0,nval 20160,nval 105840,nval 88200,nval 11025]
  norm_num

theorem dl_val (s : F) : val (dl s) = dL (val s) := by
  simp only [dl,dL,dlo,quo,div_val,mul_val,pol_val,sub_val]
  rw [nval 1,nval 19600,nval 82968,nval 45534,nval 2048,nval 0,nval 2,nval 20160,nval 105840,nval 88200,nval 11025]
  norm_num

theorem du_val (s : F) : val (du s) = dU (val s) := by
  simp only [du,dU,dup,ql,div_val,mul_val,pol_val,sub_val]
  rw [nval 1,nval 40320,nval 652016,nval 1354152,nval 489678,nval 16384,nval 2,nval 725760,nval 1905120,nval 1058400,nval 99225]
  norm_num

theorem el_val (s : F) : val (el s) = eL (val s) := by
  simp only [el,eL,elo,ql,div_val,mul_val,pol_val,sub_val]
  rw [nval 1,nval 80640,nval 1411200,nval 3265392,nval 1319736,nval 49152,nval 4,nval 40320,nval 725760,nval 1905120,nval 1058400,nval 99225]
  norm_num

theorem eu_val (s : F) : val (eu s) = eU (val s) := by
  simp only [eu,eU,eup,quo,div_val,mul_val,pol_val,sub_val]
  rw [nval 1,nval 40320,nval 193200,nval 120696,nval 6144,nval 0,nval 4,nval 20160,nval 105840,nval 88200,nval 11025]
  norm_num

theorem ca_val : val ca = Hidden.ca := by
  rw [ca,div_val,nval 790674,nval 1000000]
  norm_num [Hidden.ca]

theorem cb_val : val cb = Hidden.cb := by
  rw [cb,div_val,nval 790681,nval 1000000]
  norm_num [Hidden.cb]

end CQC.Hidden.Cert
