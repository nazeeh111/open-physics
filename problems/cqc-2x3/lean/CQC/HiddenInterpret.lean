import CQC.HiddenSemantic
import CQC.HiddenCell

/-! Transport the integer tests to the real estimates, without
assuming that any rectangle has passed. -/

noncomputable section
namespace CQC.Hidden.Cert

theorem val0 : val 0 = 0 := by rw [nval 0]; norm_num
theorem val1 : val 1 = 1 := by rw [nval 1]; norm_num
theorem val2 : val 2 = 2 := by rw [nval 2]; norm_num
theorem val3 : val 3 = 3 := by rw [nval 3]; norm_num
theorem val4 : val 4 = 4 := by rw [nval 4]; norm_num
theorem val8 : val 8 = 8 := by rw [nval 8]; norm_num

theorem not_ble_val (a b : F) : (!ble a b) = true ↔ val b < val a := by
  have h : (!ble a b) = true ↔ ¬ble a b = true := by cases ble a b <;> simp
  rw [h,ble_val,not_le]

theorem radius_val (p b : F) : val (radius p b) = rad2 (val p) (val b) := by
  simp only [radius,add_val,sub_val,mul_val,val1,rad2]

theorem avg_val (p d e : F) : val (avg p d e) = av (val p) (val d) (val e) := by
  simp only [avg,add_val,sub_val,mul_val,val1,val2,av]

theorem center_val (s : F) : val (center s) = Rect.center (val s) := by
  simp only [center,sub_val,fl_val,cb_val,div_val,avg_val,sq_val,mul_val,val4,du_val,el_val,
    Rect.center,xx]
  rw [mul_div_assoc]

theorem floor_val (p b : F) : val (mFloor p b) = Hidden.mFloor (val p) (val b) := by
  simp only [mFloor,high_val,sub_val,add_val,fl_val,fu_val,mul_val,cb_val,val1,radius_val,
    Hidden.mFloor]

def rect (p P b B : F) : Rect := ⟨val p,val P,val b,val B⟩

theorem near_val (p P b B : F) :
    val (near p P b B (dl (radius p b)) (du (radius P B))) = (rect p P b B).near := by
  unfold near
  simp only [high_val,apply_ite val,ble_val,center_val,radius_val,dl_val,du_val,
    div_val,val0,val3,val8,Rect.near,Rect.d,Rect.D1,Rect.s,Rect.t,rect]

set_option maxHeartbeats 800000 in
theorem patch_val (p P b B : F) : patch p P b B = true ↔ (rect p P b B).good := by
  unfold patch
  simp only [Bool.and_eq_true,Bool.or_eq_true,not_ble_val,ble_val,near_val,floor_val,high_val,
    low_val,sq_val,mul_val,div_val,sub_val,add_val,avg_val,radius_val,dl_val,du_val,el_val,eu_val,
    fu_val,ca_val,cb_val,val0,val1,val2,val4]
  rfl

def box (i j n : Nat) := rect (fr i n) (fr (i+1) n) (fr j n) (fr (j+1) n)

theorem ok_val (i j n : Nat) : ok i j n = true ↔ (box i j n).good :=
  patch_val _ _ _ _

end CQC.Hidden.Cert
