import CQC.MatrixMatch
import CQC.MatrixPlain
import CQC.MatrixWeights

/-! The two mixed columns in the second matrix disappear exactly.
Both the orientation and the normalization of the reverse row
matter for this cancellation. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open TestMatrix

theorem tail_large {r : Entry} (hr : inactive r = true) (u v : ℝ) (p : Params) (x z : ℝ) :
    Quiet (main ((tailCase p x z (r.freeAtom u v)).system z)) tl := by
  rintro (i | j) hi
  · have h := not_five i hi
    have he := tail_silent p x z (r.freeAtom u v) (zero_six h)
    have hn := Masks.free_atom r u v (zero_six h)
    have hd := (Masks.atom_leg r u v h).zero (tail_vanish hr u v h)
    rintro (k | k)
    · exact silent_sym (((he.sub hn).add (inner_refund z (p 2) (p 1) h)).add hd) k
    fin_cases k
    exact tail_inner p x z h
  cases hi

theorem tail_forms {r : Entry} (hr : inactive r = true) (u v : ℝ) (p : Params) (x z : ℝ)
    (hs : TestMatrix.positive (tSmall ((tailCase p x z (r.freeAtom u v)).system z)))
    (hl : TestMatrix.positive (tLarge ((tailCase p x z (r.freeAtom u v)).system z))) :
    ((tailCase p x z (r.freeAtom u v)).system z).Valid := by
  refine TestMatrix.tail ?_ one_pos rfl (tail_quiet r u v p x z) (tail_large hr u v p x z) hs hl
  intro i
  fin_cases i
  exact one_pos

theorem free_refund (r : Entry) (u v : ℝ) {p : Params} {x : ℝ} (z : ℝ)
    (hx : 0 < x) (hp : 0 < p 0) {i : Fin 7} (h : i = 2 ∨ i = 5) :
    let b := (freeCase p x z (r.freeAtom u v)).system x z
    Silent (b.F+b.D) i := by
  let m := r.freeAtom u v
  let t := freeCase p x z m
  let b := Layout.refundForm coord z t.β t.ξ
  let C := (2:ℝ) • crossForm (coord 1) t.G
  let E := (9/4*t.κ) • squareForm (coord 0)
  have hl := (Masks.atom_leg r u v h).cancel
    (by rcases h with rfl|rfl <;> decide) (match_g hx hp z m h)
  have hb : Silent b i := inner_refund _ _ _ h
  have he : Silent E i :=
    (Silent.sq (omit_feature (zero_six h)).1.first).smul _
  change Silent (b-C+E+m.D) i
  rw [show b-C+E+m.D = b+E+(m.D-C) by abel]
  exact (hb.add he).add hl

theorem free_large (r : Entry) (u v : ℝ) {p : Params} {x : ℝ} (z : ℝ)
    (hx : 0 < x) (hp : UBase p) :
    Quiet (mainP ((freeCase p x z (r.freeAtom u v)).system x z)) ul := by
  let m := r.freeAtom u v
  let b := (freeCase p x z m).system x z
  rintro ((i | j) | k) hi
  · have h := not_five i hi
    have he : Silent b.E i := free_silent p x z m (zero_six h)
    have hn : Silent b.N i := Masks.free_atom r u v (zero_six h)
    have hf : Silent (b.F+b.D) i := free_refund r u v z hx hp.weight h
    rintro ((j | j) | j)
    · change TestMatrix.sym (b.E-b.N+b.F+b.D) i j = 0
      rw [add_assoc]
      exact silent_sym ((he.sub hn).add hf) j
    · exact free_top _ _ _ (zero_six h)
    fin_cases j
    · change (x • (freeCase p x z m).L) i = 0
      rw [Pi.smul_apply,zero_left hx hp.weight z m h,smul_zero]
    change reverseVector (secondTrial p x z) x z i = 0
    rcases h with rfl|rfl
    · exact reverse_two hp.reverse.1 x z
    exact reverse_five p x z
  · cases hi
  cases hi

theorem free_forms (r : Entry) (u v : ℝ) {p : Params} {x : ℝ} (z : ℝ)
    (hx : 0 < x) (hp : UBase p) (hPivot : 0 < p 3 ∧ p 3 < p 0)
    (hs : TestMatrix.positive (uSmall ((freeCase p x z (r.freeAtom u v)).system x z) x))
    (hl : TestMatrix.positive (uLarge ((freeCase p x z (r.freeAtom u v)).system x z))) :
    ((freeCase p x z (r.freeAtom u v)).system x z).Valid := by
  refine TestMatrix.unrestricted hx ?_ hPivot.1 (free_quiet r u v p x z)
    (free_large r u v z hx hp) hs hl
  intro i
  fin_cases i
  · exact sub_pos.mpr hPivot.2
  exact hp.reverse.1

end CQC.Cover.Boxes.Recorded
