import CQC.DiskFreeEntry
import CQC.DiskScale
import CQC.DiskSeed

/-! The first direction of the unrestricted system. Only the
coefficient of the mixed linear term needs the signed atom weights.
The two positive scalar factors are eliminated in exact arithmetic. -/
namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Grid CQC.Cover.Vertical CQC.Cover.Vertical.Arithmetic

def freeSeed (r : Entry) (X Y : J) (L : Leaf) : Seed :=
  let p := L.p
  let a := J.point unit-square L.z
  let b := (p 20+two*p 8*ratio 1 3)*ratio 79 100*ratio 1 2
  let q := a*b-entryValue r X Y L.z
  ⟨L.x,L.z,a*(square L.z*p 0),L.z*q,zeroJ,a*p 41,a*(ratio 79 100*p 38),zeroJ,true⟩

noncomputable def firstShape (r : Entry) (u v : ℝ) :=
  rescale (cleared (firstTrial (r.atParam u v) (r.x u) (r.z v) (r.freeAtom u v))
    (r.x u) (r.z v)) (factor (r.z v))

variable {r : Entry} {L : Leaf} {u v : ℝ} {w : Point} {X Y : J}

theorem factor_ok (hw : w.Inside) {z : ℝ} {p : J} (h : p.Has w z) :
    (J.point unit-square p).Has w (factor z) := by
  have o : (J.point unit).Has w 1 := by simpa only [val_unit] using J.exact_point unit w
  exact o.sub (square_ok hw h)

private theorem coeff (e : L.Contains r u v w) :
    ((L.p 20+two*L.p 8*ratio 1 3)*ratio 79 100*ratio 1 2).Has w
      ((r.atParam u v 20+2*r.atParam u v 8/3)*c/2) := by
  have hw := e.inside
  have g := quadratic hw
  have h : (ratio 79 100 : J).Has w c := by
    simpa only [c,Nat.cast_ofNat] using g.rat 79 100 (by decide)
  have e₁ := g.rat 1 3 (by decide)
  have e₂ := g.rat 1 2 (by decide)
  push_cast at e₁ e₂
  have q := (e.p 20).add (((two_ok _).mul hw (e.p 8)).mul hw e₁)
  simpa only [div_eq_mul_inv,one_mul] using (q.mul hw h).mul hw e₂

set_option maxHeartbeats 660000 in
theorem free_has (e : L.Contains r u v w) (hx : X.Has w u) (hy : Y.Has w v)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (htest : Fifth.twoRows r = true)
    (hz : 0 ≤ r.z v) (ht : r.z v < 1) :
    (freeSeed r X Y L).Has w (firstShape r u v) := by
  have hw := e.inside
  have a := factor_ok hw e.z
  have d := entry_value hw hx hy e.z htest hv hz ht
  have g : (ratio 79 100 : J).Has w c := by
    simpa only [c,Nat.cast_ofNat] using (quadratic hw).rat 79 100 (by decide)
  refine ⟨hw,e.x,e.z,a.mul hw ((square_ok hw e.z).mul hw (e.p 0)),?_,
    (by intro h; cases h),?_,?_⟩
  · have h := e.z.mul hw ((a.mul hw (coeff e)).sub d)
    rw [← mul_sub,mul_left_comm (r.z v)] at h
    exact h
  · intro b t hb
    have p := (a.mul hw (e.p 41)).add ((a.mul hw (g.mul hw (e.p 38))).mul hw hb)
    have q := p.add ((zero_ok w).mul hw (square_ok hw hb))
    dsimp only [firstShape,rescale,cleared,firstTrial,create,firstScores]
    rw [zero_mul,add_zero,mul_add,← mul_assoc]
    simpa only [zero_mul,add_zero] using q
  intro _
  rw [firstShape,delta_rescale,first_zero,mul_zero]

theorem free_transfer (hp : 0 < r.z v) (ht : r.z v < 1)
    (x y : ℝ) (h : 0 ≤ (firstShape r u v).E x y) :
    0 ≤ ((firstTrial (r.atParam u v) (r.x u) (r.z v) (r.freeAtom u v)).model
      (r.x u) (r.z v)).E x y := by
  rw [firstShape,energy_rescale] at h
  exact cleared_ok _ _ hp x y (nonneg_of_mul_nonneg_right h (factor_pos hp.le ht))

end CQC.Cover.Boxes.Recorded.Sweep
