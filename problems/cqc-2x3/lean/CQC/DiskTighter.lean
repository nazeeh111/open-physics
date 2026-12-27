import CQC.DiskSharp
import CQC.DiskSeed

/-! An optional contact table with one-sided, index-dependent tails.
Both branches have the same interface as the basic frame. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid

def halfI : I := ratio 1 2
def factorI (n : ℕ) : I := ratio 2 (2*n+3)

theorem halfI_has : halfI.Has (1/2) := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using interval.rat 1 2 (by decide)

theorem factorI_has (n : ℕ) : (factorI n).Has (2/(2*(n:ℝ)+3)) := by
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add]
    using interval.rat 2 (2*n+3) (by omega)

def refined (p q : J) (a : ℤ) (n : ℕ) : Table :=
  let u := eval p q n
  let e := tail a n
  let b := e * factorI n
  ⟨widen u.k b, widen u.d (e * halfI),
    widen u.w (if halfI.hi ≤ p.range.lo then b else e)⟩

variable {v : Point} {p q : J} {a : ℤ} {s t : ℝ}

theorem refined_ok (hv : v.Inside) (hp : p.Has v s) (hq : q.Has v t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : s+t ≤ val a) (ha : a < unit) (n : ℕ) :
    (refined p q a n).Has v s t := by
  have h := contains (quadratic hv) hp hq n
  have hd : val a < 1 := by
    rw [← val_unit]
    exact lt_of_not_ge (fun e => (not_le.mpr ha) (val_le.mp e))
  have h₀ := (add_nonneg hs ht).trans hr
  have he := tail_ok ha n
  have hb := he.mul (factorI_has n)
  obtain ⟨hk,hw⟩ := outer_series hs ht (hr.trans_lt hd)
  have hk' := Sharp.truncate hk (fun i => (outer_positive hs ht i).1)
    h₀ hd (fun _ hi => Sharp.k_bound hs ht hr (n := n) hi)
  have hd' := Sharp.truncate (series_D hs ht (hr.trans_lt hd))
    (fun i => div_nonneg (coefficient_pos hs ht i).1 (by positivity))
    h₀ hd (n := n) (fun i _ => Sharp.d_bound hs ht hr i)
  refine ⟨widen_ok h.k hb hk',widen_ok h.d (he.mul halfI_has) hd',?_⟩
  dsimp only [refined]
  split
  next hb' =>
    have hs' : 1/2 ≤ s := halfI_has.2.trans ((val_le.mpr hb').trans (hp.range hv).1)
    exact widen_ok h.w hb (Sharp.truncate hw (fun i => (outer_positive hs ht i).2)
      h₀ hd (fun _ hi => Sharp.w_bound hs' ht hr hd hi))
  exact widen_ok h.w he (enclosures hs ht hr hd n).2

namespace Seed

def tight (d : Seed) (n : ℕ) : Frame :=
  let t := refined (square d.X) (square d.Z) d.radius n
  let m := if d.forced then zeroJ else d.X*(d.h*t.w+d.q)-d.p
  ⟨d.X,d.Z,d.h,d.q,m,d.polynomial,t,d.forced⟩

theorem Has.tight_frame {d : Seed} {w : Point} {S : Shape}
    (h : d.Has w S) (hd : d.ready = true) (n : ℕ) :
    (d.tight n).Has w S := by
  have hw := h.inside
  have x := square_ok hw h.X
  have z := square_ok hw h.Z
  have c := refined_ok hw x z (sq_nonneg _) (sq_nonneg _)
    ((x.add z).range hw).2 (of_decide_eq_true hd) n
  refine ⟨hw,h.X,h.Z,h.h,h.q,?_,h.pi,c,h.forced⟩
  dsimp only [tight]
  split
  next hf => rw [h.forced hf]; exact zero_ok _
  next hf =>
    have he : d.forced = false := by
      cases z : d.forced
      · rfl
      exact (hf z).elim
    exact (h.X.mul hw ((h.h.mul hw c.w').add h.q)).sub (h.p he)

end Seed
end CQC.Cover.Vertical.Arithmetic
