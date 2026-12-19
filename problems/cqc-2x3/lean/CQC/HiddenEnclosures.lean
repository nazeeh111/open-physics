import CQC.HiddenPade

/-! Derivative enclosures, extended continuously at the endpoints
as explicit rational functions. D and E themselves are only used
on the open interval. -/

open Set
noncomputable section
namespace CQC.Hidden

def quo := pol 20160 105840 88200 11025 0
def dlo := pol 19600 82968 45534 2048 0
def dup := pol 40320 652016 1354152 489678 16384
def elo := pol 80640 1411200 3265392 1319736 49152
def eup := pol 40320 193200 120696 6144 0

def fL (s : ℝ) := pl (1-s)/ql (1-s)
def fU (s : ℝ) := pu (1-s)/qu (1-s)
def dL (s : ℝ) := dlo (1-s)/(2*quo (1-s))
def dU (s : ℝ) := dup (1-s)/(2*ql (1-s))
def eL (s : ℝ) := elo (1-s)/(4*ql (1-s))
def eU (s : ℝ) := eup (1-s)/(4*quo (1-s))

theorem quo_pos {y : ℝ} (hy : 0 ≤ y) : 0 < quo y := by
  unfold quo pol
  positivity

theorem dL_pos {s : ℝ} (h : s ≤ 1) : 0 < dL s := by
  have hq := sub_nonneg.mpr h
  exact div_pos (by unfold dlo pol; positivity) (mul_pos (by norm_num) (quo_pos hq))

theorem eL_pos {s : ℝ} (h : s ≤ 1) : 0 < eL s := by
  have hq := sub_nonneg.mpr h
  exact div_pos (by unfold elo pol; positivity) (mul_pos (by norm_num) (ql_pos hq))

theorem dL_id {s : ℝ} (ht : s < 1) :
    2*s*dL s = 1-(1-s)*fU s := by
  have h := sub_pos.mpr ht
  have hq := quo_pos h.le
  have he (t : ℝ) : qu t = t*quo t := by unfold qu quo pol; ring
  unfold dL fU
  rw [he]
  field_simp
  unfold dlo quo pu pol
  ring

theorem dU_id {s : ℝ} (ht : s ≤ 1) :
    2*s*dU s = 1-(1-s)*fL s := by
  have h := ql_pos (sub_nonneg.mpr ht)
  unfold dU fL
  field_simp
  unfold dup ql pl pol
  ring

theorem eL_id {s : ℝ} (ht : s ≤ 1) :
    2*s*eL s = 1-3*(1-s)*dU s := by
  have h := ql_pos (sub_nonneg.mpr ht)
  unfold eL dU
  field_simp
  unfold dup elo ql pol
  ring

theorem eU_id {s : ℝ} (ht : s ≤ 1) :
    2*s*eU s = 1-3*(1-s)*dL s := by
  have h := quo_pos (sub_nonneg.mpr ht)
  unfold eU dL
  field_simp
  unfold dlo eup quo pol
  ring

theorem d_bounds {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    dL s ≤ D s ∧ D s ≤ dU s := by
  have h := sub_pos.mpr ht
  have h₁ : fL s ≤ f s := (f_bounds hs.le ht).1
  have h₂ : f s ≤ fU s := (f_bounds hs.le ht).2
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
    rw [rel hs,dL_id ht]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left h₂ h.le) _
  · apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
    rw [rel hs,dU_id ht.le]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left h₁ h.le) _

theorem e_bounds {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    eL s ≤ E s ∧ E s ≤ eU s := by
  obtain ⟨hd,hD⟩ := d_bounds hs ht
  have h : 0 ≤ 3*(1-s) := by linarith
  have he : 2*s*E s = 1-3*(1-s)*D s := by unfold E; field_simp
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
    rw [he,eL_id ht.le]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hD h) _
  · apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
    rw [he,eU_id ht.le]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hd h) _

theorem d_interval {a s b : ℝ} (ha : 0 ≤ a) (hab : a ≤ s)
    (hbc : s ≤ b) (hb : b ≤ 1) (hs : 0 < s) (ht : s < 1) :
    dL a ≤ D s ∧ D s ≤ dU b := by
  constructor
  · rcases ha.eq_or_lt with he|hp
    · subst a
      have h₁ : dL 0 = 1/3 := by norm_num [dL,dlo,quo,pol]
      rw [h₁]
      linarith only [(strip hs ht).2.2.2,mul_pos hs (strip hs ht).1]
    · exact (d_bounds hp (hab.trans_lt ht)).1.trans
        (hab.eq_or_lt.elim (fun he => (congrArg D he).le) fun h => (D_strict hp h ht).le)
  · rcases hb.eq_or_lt with he|hp
    · subst b
      have h₁ : dU 1 = 1/2 := by norm_num [dU,dup,ql,pol]
      rw [h₁]
      exact (strip hs ht).2.1.le
    · exact le_trans (hbc.eq_or_lt.elim (fun he => (congrArg D he).le)
        fun h => (D_strict hs h hp).le) (d_bounds (hs.trans_le hbc) hp).2

theorem e_interval {a s b : ℝ} (ha : 0 ≤ a) (hab : a ≤ s)
    (hbc : s ≤ b) (hb : b ≤ 1) (hs : 0 < s) (ht : s < 1) :
    eL a ≤ E s ∧ E s ≤ eU b := by
  have he : 2*s*E s = 1-3*(1-s)*D s := by unfold E; field_simp
  constructor
  · rcases ha.eq_or_lt with h0|hp
    · subst a
      have h₁ : eL 0 = 2/5 := by norm_num [eL,elo,ql,pol]
      rw [h₁]
      refine le_trans ?_ (e_bounds hs ht).1
      have h := sub_pos.mpr ht
      have hid (t : ℝ) : 5*elo t-8*ql t =
          (1-t)*(80640+1330560*t+2416560*t^2+548040*t^3) := by
        unfold elo ql pol
        ring
      have hpos : 0 ≤ 5*elo (1-s)-8*ql (1-s) := by
        rw [hid,sub_sub_cancel]
        positivity
      unfold eL
      rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 5) (mul_pos (by norm_num) (ql_pos h.le))]
      linarith only [hpos]
    · exact (e_bounds hp (hab.trans_lt ht)).1.trans
        (hab.eq_or_lt.elim (fun he => (congrArg E he).le) fun h => (E_strict hp h ht).le)
  · rcases hb.eq_or_lt with h0|hp
    · subst b
      have h₁ : eU 1 = 1/2 := by norm_num [eU,eup,quo,pol]
      rw [h₁]
      apply le_of_mul_le_mul_left _ hs
      have hd := (d_interval (a := 0) le_rfl hs.le ht.le le_rfl hs ht).1
      rw [show dL 0 = 1/3 by norm_num [dL,dlo,quo,pol]] at hd
      linarith only [he,mul_nonneg (sub_pos.mpr ht).le (sub_nonneg.mpr hd)]
    · exact le_trans (hbc.eq_or_lt.elim (fun he => (congrArg E he).le)
        fun h => (E_strict hs h hp).le) (e_bounds (hs.trans_le hbc) hp).2

end CQC.Hidden
