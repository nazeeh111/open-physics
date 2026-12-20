import CQC.SeparatedTerms
import CQC.SeparatedDigits
import Mathlib.Tactic.Positivity

/-! Transfer the kernel's digit test to a statement over the reals.
Terms with the same tag have identical exponents in each of the
eight variables on the specified homogeneous component. -/
namespace CQC.Packing
noncomputable section

def Point.Nonneg (x : Point) : Prop := 0 ≤ x.w ∧ 0 ≤ x.e ∧ 0 ≤ x.f ∧ 0 ≤ x.t

theorem tag_lt {x : Word} (hx : x.1.inc x.2 = dims) : x.2.tag < count := by
  simp only [Vec.inc,dims,Vec.mk.injEq] at hx
  unfold Vec.tag count
  omega

theorem tag_unique {x y : Word} (hx : x.1.inc x.2 = dims)
    (hy : y.1.inc y.2 = dims) (ht : x.2.tag = y.2.tag) : x = y := by
  rcases x with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  rcases y with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp only [Vec.inc,dims,Vec.mk.injEq,Vec.tag,Prod.mk.injEq] at hx hy ht ⊢
  omega

theorem code_zero (p : Words) : codeFrom 0 p = total slot p := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [codeFrom,total,slot,ih]

open Classical in
def decode (x y : Point) (i : ℕ) : ℝ :=
  if h : ∃ t : Word, t.1.inc t.2 = dims ∧ t.2.tag = i then
    values x y h.choose
  else 0

theorem decode_nn {x y : Point} (hx : x.Nonneg) (hy : y.Nonneg) :
    ∀ i, 0 ≤ decode x y i := by
  obtain ⟨a,b,c,d⟩ := hx
  obtain ⟨e,f,g,h⟩ := hy
  intro i
  unfold decode
  split
  · unfold values power
    positivity
  · exact le_rfl

theorem decode_word (x y : Point) (t : Word) (h : t.1.inc t.2 = dims) :
    decode x y t.2.tag = values x y t := by
  have hs : ∃ r : Word, r.1.inc r.2 = dims ∧ r.2.tag = t.2.tag :=
    ⟨t,h,rfl⟩
  rw [decode, dif_pos hs]
  rw [tag_unique hs.choose_spec.1 h hs.choose_spec.2]

theorem decode_list (x y : Point) {u : Words} (h : same dims u) :
    fromTag (decode x y) 0 u = total (values x y) u := by
  induction u with
  | nil => rfl
  | cons t ts ih =>
    simp only [same,List.forall_mem_cons] at h
    rw [fromTag,if_pos (Nat.zero_le _), decode_word _ _ _ h.1, ih h.2,total]

/-- Validity of the coefficient test on the full nonnegative orthant,
including zero coordinates. -/
theorem sign_of_pass {f : Formula} (h : f.pass = true) (x y : Point)
    (hx : x.Nonneg) (hy : y.Nonneg) : 0 ≤ f.eval x y := by
  simp only [Formula.pass,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ho,hd⟩,hw⟩,hp⟩ := h
  obtain ⟨hs,ht⟩ := terms_shape f ho
  rw [hd] at hs ht
  have hn := terms_length f
  obtain ⟨ha,hb⟩ := terms_run f
  rw [← ha,← hb,← code_zero,← code_zero] at hp
  have hl := comparison (decode x y) (decode_nn hx hy) count 0 f.terms.1 f.terms.2
    (by omega) (by omega) (fun z hz => tag_lt (hs z hz)) (fun z hz => tag_lt (ht z hz)) hp
  rw [decode_list x y ht, decode_list x y hs] at hl
  rw [terms_eval]
  exact sub_nonneg.mpr hl

end
end CQC.Packing
