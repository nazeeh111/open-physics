import CQC.MatrixSeries
import CQC.VerticalRecurrence

/-! A computable enclosure of the coefficient W in the trial
scores. This is the ordinary branch of the table recurrence. The
truncation length is a parameter, including at a zero argument. -/
namespace CQC.Cover.Grid.Series
open CQC.Cover.Vertical Finset

structure Running where
  power : J
  base : J
  sum : J

def slope (n : ℕ) := I.rat (79*((n:ℤ)+1)) 100
def step (S T : J) (n : ℕ) (r : Running) : Running :=
  let power := r.power*T
  ⟨power,(S+T)*r.base+power,
    r.sum+(r.base-r.power*J.fromInterval (slope n))*J.fromInterval (I.rat 1 (2*(n:ℤ)+3))⟩

def run (S T : J) : ℕ → Running
  | 0 => ⟨J.integer 1,J.integer 1,J.integer 0⟩
  | n+1 => step S T n (run S T n)

def wJet (S T : J) (n : ℕ) := (run S T n).sum.attach (tail (S+T) n)

noncomputable section

variable {w : Point} {s t : ℝ} {S T : J}

theorem slope_ok (n : ℕ) : (slope n).Has (c*((n:ℝ)+1)) := by
  have he := I.exact_rat (79*((n:ℤ)+1)) (b := 100) (by decide)
  simp only [Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_ofNat,Int.cast_natCast] at he
  simpa only [slope,c,show 79*((n:ℝ)+1)/100 = 79/100*((n:ℝ)+1) by ring] using he

theorem term_ok (hw : w.Inside) (n : ℕ) (p q : J)
    (hp : p.Has w (t^n)) (hq : q.Has w (base t s n)) :
    ((q-p*J.fromInterval (slope n))*J.fromInterval (I.rat 1 (2*(n:ℤ)+3))).Has w
      (wTerm s t n) := by
  have h := I.exact_rat 1 (b := 2*(n:ℤ)+3) (by positivity)
  simp only [Int.cast_one,Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_ofNat] at h
  rw [w_base,mul_comm (c*((n:ℝ)+1)),div_eq_mul_one_div]
  exact (hq.sub (hp.mul hw (J.interval_ok w (slope_ok n)))).mul hw (J.interval_ok w h)

theorem run_ok (hw : w.Inside) (hs : S.Has w s) (ht : T.Has w t) (n : ℕ) :
    (run S T n).power.Has w (t^n) ∧ (run S T n).base.Has w (base t s n) ∧
    (run S T n).sum.Has w (partialW s t n) := by
  induction n with
  | zero =>
    have a : (J.integer 1).Has w 1 := by simpa using J.integer_ok w 1
    have b : (J.integer 0).Has w 0 := by simpa using J.integer_ok w 0
    simp only [run,base_zero,pow_zero,partialW,partialSum,range_zero,sum_empty]
    exact ⟨a,a,b⟩
  | succ n ih =>
    obtain ⟨hp,hq,ha⟩ := ih
    have he := hp.mul hw ht
    rw [← pow_succ] at he
    rw [run,base_next,add_comm t s]
    refine ⟨he,((hs.add ht).mul hw hq).add he,?_⟩
    rw [partialW,partialSum,sum_range_succ]
    exact ha.add (term_ok hw n _ _ hp hq)

theorem wJet_ok (hw : w.Inside) (hs : S.Has w s) (ht : T.Has w t)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hd : radius (S+T) < unit) (n : ℕ) :
    (wJet S T n).Has w (W s t) := by
  have h := hs.add ht
  have hr : s+t < 1 := by
    refine (h.range hw).2.trans_lt ?_
    rw [← val_unit]
    exact lt_of_not_ge (fun he => (not_le.mpr hd) (val_le.mp he))
  exact completed hw h (add_nonneg hs0 ht0) hd n (run_ok hw hs ht n).2.2
    (enclosures hs0 ht0 le_rfl hr n).2

end
end CQC.Cover.Grid.Series
