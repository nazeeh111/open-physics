import CQC.DiskRimBound
import CQC.DiskSeed
import CQC.DiskNear

/-! A finite test for the large horizontal coordinate. No reciprocal
of a jet and no assumption about a strict upper bound on the probe
radius are required. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid

def atRim (r : I) := decide ((I.rat 49 50).hi ≤ r.lo)

def unitWeight (h : J) := decide (unit ≤ h.range.lo ∧ h.range.hi ≤ unit)

def edgeCheck (f : Frame) (u : J) :=
  let s := square f.X
  let k := f.costs.k
  let b := f.X*k
  let g := b+f.q*(u-f.X)
  let r := s*(square k*(two*f.q-f.pi (u-f.X))-k*square f.q)+
    (f.costs.d-k)*(square g+two*f.X*f.q*(g+b))
  let h := f.q*(g+b)-f.X*square k
  certified r && certified (r*square g-s*(f.costs.w-k)*square h)

def rimCheck (f : Frame) (i : I) :=
  f.forced && unitWeight f.h && atRim (square f.X).range && atRim (i*i) &&
    decide ((square f.X+square f.Z).range.hi < unit) && edgeCheck f (J.zVar i)

variable {w : Point} {f : Frame} {S : Shape} {x : ℝ} {u : J}

theorem atRim_ok {r : I} (h : r.Has x) (e : atRim r = true) : 49/50 ≤ x := by
  have p : (I.rat 49 50).Has ((49:ℝ)/50) := by
    simpa only [Int.cast_ofNat] using I.exact_rat 49 (b := 50) (by decide)
  exact (p.2.trans (val_le.mpr (of_decide_eq_true e))).trans h.1

theorem weight_ok (h : u.Has w x) (hw : w.Inside) (k : unitWeight u = true) :
    x = 1 := by
  rw [unitWeight,decide_eq_true_eq] at k
  have e := h.range hw
  exact le_antisymm (e.2.trans ((val_le.mpr k.2).trans_eq val_unit))
    (val_unit.symm.trans_le ((val_le.mpr k.1).trans e.1))

set_option maxHeartbeats 800000 in
theorem edgeCheck_ok (e : f.Has w S) (hu : u.Has w x) (h : edgeCheck f u = true) :
    Rim.Test S.X x (K (S.X^2) (S.Z^2)) (D (S.X^2) (S.Z^2))
      (W (S.X^2) (S.Z^2)) S.q (S.pi (x-S.X)) := by
  simp only [edgeCheck,Bool.and_eq_true] at h
  have hw := e.inside
  have k := e.costs.k
  have s := square_ok hw e.X
  have b := e.X.mul hw k
  have v := hu.sub e.X
  have g := b.add (e.q.mul hw v)
  have a := (square_ok hw k).mul hw (((two_ok _).mul hw e.q).sub (e.pi v))
  have d := s.mul hw (a.sub (k.mul hw (square_ok hw e.q)))
  have t := (((two_ok _).mul hw e.X).mul hw e.q).mul hw (g.add b)
  have l := d.add ((e.costs.d.sub k).mul hw ((square_ok hw g).add t))
  have c := (e.q.mul hw (g.add b)).sub (e.X.mul hw (square_ok hw k))
  have r := compare hw ((s.mul hw (e.costs.w'.sub k)).mul hw (square_ok hw c))
    (l.mul hw (square_ok hw g)) h.2
  refine ⟨nn hw l h.1,?_⟩
  unfold Rim.cross
  rw [neg_mul,neg_add_eq_sub]
  exact r

theorem rim_correct : Correct rimCheck := by
  intro f i h w S x y e hi hu hz hd
  simp only [rimCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hf,hw⟩,hs⟩,hx⟩,hl⟩,hk⟩ := h
  have xs := square_ok e.inside e.X
  have r := ((xs.add (square_ok e.inside e.Z)).range e.inside).2.trans_lt (radius_lt hl)
  have xx := hi.mul hi
  rw [← sq] at xx
  exact Rim.support_case (weight_ok e.h e.inside hw) (e.forced hf) hz
    ⟨atRim_ok (xs.range e.inside) hs,sq_nonneg _,r⟩
    ⟨atRim_ok xx hx,mul_nonneg (sq_nonneg _) (sq_nonneg _),hd⟩ (edgeCheck_ok e hu hk)

end CQC.Cover.Vertical.Arithmetic
