import CQC.JetInputs
import CQC.VerticalCurvature

/-! A Horner evaluation on quadratic enclosures with an exact,
one-sided geometric remainder. At zero radius no limiting or
division convention for the analytic functions is needed. -/
namespace CQC.Cover.Grid.Series
open CQC.Cover.Vertical Finset

def power (x : I) : ℕ → I
  | 0 => I.point unit
  | n+1 => power x n*x

def radius (t : J) := t.range.hi

def tail (t : J) (n : ℕ) : I :=
  let r := I.point (radius t)
  ⟨0,(power r n/(I.point unit-r)).hi⟩

def horner (x : J) (a : ℕ → I) : ℕ → ℕ → J
  | _,0 => J.integer 0
  | k,n+1 => horner x a (k+1) n*x + J.fromInterval (a k)

noncomputable section

variable {w : Point}

theorem power_ok {q : I} {y : ℝ} (h : q.Has y) (n : ℕ) : (power q n).Has (y^n) := by
  induction n with
  | zero => rw [power,pow_zero]; exact I.has_one
  | succ n ih => rw [power,pow_succ]; exact ih.mul h

theorem tail_ok {t : J} {y d : ℝ} (hw : w.Inside) (h : t.Has w y)
    (hy : 0 ≤ y) (ht : radius t < unit) {n : ℕ}
    (hd : 0 ≤ d) (he : d ≤ y^n/(1-y)) : (tail t n).Has d := by
  have hm : y ≤ val (radius t) := (h.range hw).2
  have hv : val (radius t) < 1 := by
    rw [← val_unit]
    exact lt_of_not_ge (fun e => (not_le.mpr ht) (val_le.mp e))
  have hs : 0 < (I.point unit-I.point (radius t)).lo := sub_pos.mpr ht
  have hq := (power_ok (I.exact_point (radius t)) n).div
    (I.has_one.sub (I.exact_point (radius t))) hs
  exact ⟨by simpa only [tail,val_zero] using hd,
    he.trans ((div_le_div₀ (pow_nonneg (hy.trans hm) n) (pow_le_pow_left₀ hy hm n)
      (sub_pos.mpr hv) (sub_le_sub_left hm 1)).trans hq.2)⟩

theorem horner_ok {t : J} {y : ℝ} (hw : w.Inside) (h : t.Has w y)
    {a : ℕ → I} {b : ℕ → ℝ} (ha : ∀ i, (a i).Has (b i)) (k n : ℕ) :
    (horner t a k n).Has w (∑ j ∈ range n, b (k+j)*y^j) := by
  induction n generalizing k with
  | zero =>
    simp only [horner,range_zero,sum_empty]
    simpa only [Int.cast_zero] using J.integer_ok w 0
  | succ n ih =>
    rw [horner,sum_range_succ']
    have hi := ((ih (k+1)).mul hw h).add (J.interval_ok w (ha k))
    convert hi using 1
    rw [sum_mul,pow_zero,mul_one,Nat.add_zero]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show k+(j+1) = k+1+j by omega,pow_succ,mul_assoc]

theorem completed {t out : J} {y f d : ℝ}
    (hw : w.Inside) (h : t.Has w y) (hy : 0 ≤ y) (ht : radius t < unit)
    (n : ℕ) (hq : out.Has w f) (hd : f ≤ d ∧ d ≤ f + y^n/(1-y)) :
    (out.attach (tail t n)).Has w d := by
  have he := tail_ok hw h hy ht (n := n) (sub_nonneg.mpr hd.1)
    (show d-f ≤ y^n/(1-y) by linarith only [hd.2])
  simpa only [add_sub_cancel] using hq.attach he

end
end CQC.Cover.Grid.Series
