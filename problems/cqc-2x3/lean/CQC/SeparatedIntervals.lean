import CQC.SeparatedEvaluation

/-! Combine adjacent intervals in the coefficient certificate. -/
noncomputable section
namespace CQC.Separated
set_option maxHeartbeats 800000

theorem smallZero {w e f t : ℝ} (wl : 2/5 ≤ w) (wh : w ≤ 21/50)
    (el : 0 ≤ e) (eh : e ≤ cap) (fl : 0 ≤ f) (fh : f ≤ cap)
    (tl : 0 ≤ t) (th : t ≤ 1) :
    0 ≤ bound w e f t (1/8) 0 0 := by
  by_cases h0 : 80*t ≤ 20
  · have a := on_box box1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
    norm_num at a
    exact a
  by_cases h1 : 80*t ≤ 25
  · have a := on_box box2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
    norm_num at a
    exact a
  by_cases h2 : 80*t ≤ 30
  · have a := on_box box3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
    norm_num at a
    exact a
  by_cases h3 : 80*t ≤ 40
  · have a := on_box box4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
    norm_num at a
    exact a
  have a := on_box box5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
  norm_num at a
  exact a

theorem smallTwo {w e f t : ℝ} (wl : 2/5 ≤ w) (wh : w ≤ 21/50)
    (el : 0 ≤ e) (eh : e ≤ cap) (fl : 0 ≤ f) (fh : f ≤ cap)
    (tl : 0 ≤ t) (th : t ≤ 1) :
    0 ≤ bound w e f t (1/8) 2 0 := by
  by_cases h5 : 80*t ≤ 20
  · have a := on_box box6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
    norm_num at a
    exact a
  by_cases h6 : 80*t ≤ 30
  · have a := on_box box7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
    norm_num at a
    exact a
  by_cases h7 : 80*t ≤ 40
  · have a := on_box box8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
    norm_num at a
    exact a
  have a := on_box box9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
  norm_num at a
  exact a

theorem smallEnd {w e f t : ℝ} (wl : 2/5 ≤ w) (wh : w ≤ 21/50)
    (el : 0 ≤ e) (eh : e ≤ cap) (fl : 0 ≤ f) (fh : f ≤ cap)
    (tl : 0 ≤ t) (th : t ≤ 1/5) :
    0 ≤ bound w e f t (1/8) 2 1 := by
  have a := on_box box10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
  norm_num at a
  exact a

theorem largeZero {w e f t : ℝ} (wl : 21/50 ≤ w) (wh : w ≤ 1)
    (el : 0 ≤ e) (eh : e ≤ cap) (fl : 0 ≤ f) (fh : f ≤ cap)
    (tl : 0 ≤ t) (th : t ≤ 1) :
    0 ≤ bound w e f t (0) 0 0 := by
  by_cases h10 : 80*t ≤ 20
  · have a := on_box box11 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
    norm_num at a
    exact a
  by_cases h11 : 80*t ≤ 30
  · have a := on_box box12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
    norm_num at a
    exact a
  by_cases h12 : 80*t ≤ 40
  · have a := on_box box13 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
    norm_num at a
    exact a
  have a := on_box box14 (by decide) (by decide) (by decide) (by decide)
      (by decide) (w:=w) (t:=t) (by push_cast; linarith) (by push_cast; linarith)
      el eh fl fh (by push_cast; linarith) (by push_cast; linarith)
  norm_num at a
  exact a

end CQC.Separated
